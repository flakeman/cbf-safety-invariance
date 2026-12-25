import os
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT_DIR = os.path.dirname(os.path.abspath(__file__))

def simulate_cbf(x0, x_max, alpha, u_des=1.2, steps=30):
    xs = [x0]
    hs = [x_max - x0]
    for _ in range(steps):
        x = xs[-1]
        h = x_max - x
        u_safe = min(u_des, alpha * h)
        x_next = x + u_safe
        xs.append(x_next)
        hs.append(x_max - x_next)
    return np.array(xs), np.array(hs)

def main():
    x0 = 0.0
    x_max = 10.0
    steps = 30
    t = np.arange(steps + 1)

    scenarios = {
        "conservative_alpha_0.25": 0.25,
        "balanced_alpha_0.50": 0.50,
        "boundary_alpha_1.00": 1.00,
    }
    res = {}
    fig, ax = plt.subplots(figsize=(8.2, 4.6), dpi=150)
    colors = ["#2ca02c", "#1f77b4", "#ff7f0e"]
    for (name, alpha), col in zip(scenarios.items(), colors):
        xs, hs = simulate_cbf(x0, x_max, alpha, u_des=1.5, steps=steps)
        res[name] = {
            "alpha": alpha,
            "x_final": round(float(xs[-1]), 4),
            "h_min": round(float(hs.min()), 6),
            "safe": bool(np.all(hs >= -1e-12)),
        }
        ax.plot(t, xs, color=col, linewidth=2.2, label=f"α={alpha:.2f} (x_end={xs[-1]:.2f})")

    # Unsafe counterexample: alpha = 1.3 (breaks hα_le <= 1)
    xs_bad, hs_bad = simulate_cbf(x0, x_max, 1.3, u_des=1.5, steps=steps)
    res["unsafe_counterexample_alpha_1.30"] = {
        "alpha": 1.3,
        "x_final": round(float(xs_bad[-1]), 4),
        "h_min": round(float(hs_bad.min()), 6),
        "safe": bool(np.all(hs_bad >= -1e-12)),
    }
    ax.plot(t, xs_bad, color="#d62728", linestyle="--", linewidth=2.0,
            label=f"Контрпример α=1.30 (ПРОБИТИЕ: x={xs_bad[-1]:.2f})")
    ax.axhline(x_max, color="black", linestyle=":", linewidth=1.8, label=f"Граница безопасности x_max = {x_max}")
    ax.set_xlabel("Шаг времени t")
    ax.set_ylabel("Позиция робота x(t)")
    ax.set_title("Контроль барьерной функцией (CBF): безопасные режимы vs пробитие")
    ax.grid(True, linestyle=":", alpha=0.5)
    ax.legend(loc="lower right", fontsize=8.5)
    plt.tight_layout()
    plt.savefig(os.path.join(OUT_DIR, "cbf_scenarios.png"))
    plt.close(fig)

    # Monte Carlo: 10,000 random valid trajectories
    rng = np.random.default_rng(42)
    M = 10000
    violations = 0
    min_margin = float("inf")
    for _ in range(M):
        alpha = float(rng.uniform(0.01, 1.0))
        xm = float(rng.uniform(1.0, 20.0))
        x = float(rng.uniform(0.0, xm))
        u_des = float(rng.uniform(-5.0, 10.0))
        for _ in range(10):
            h = xm - x
            u = min(u_des, alpha * h)
            x = x + u
            h_next = xm - x
            if h_next < -1e-12:
                violations += 1
            min_margin = min(min_margin, h_next)

    # Safety margin plot for alpha = 0.25, 0.5, 1.0
    fig, ax = plt.subplots(figsize=(8.0, 4.3), dpi=150)
    for (name, alpha), col in zip(scenarios.items(), colors):
        _, hs = simulate_cbf(x0, x_max, alpha, u_des=1.5, steps=steps)
        ax.plot(t, hs, color=col, linewidth=2.2, label=f"α={alpha:.2f}: h(t) = x_max − x(t)")
    ax.axhline(0.0, color="#d62728", linestyle="--", linewidth=1.8, label="Порог безопасности h = 0")
    ax.set_xlabel("Шаг времени t")
    ax.set_ylabel("Запас безопасности h(t)")
    ax.set_title("Эволюция запаса безопасности h(t) ≥ 0")
    ax.grid(True, linestyle=":", alpha=0.5)
    ax.legend()
    plt.tight_layout()
    plt.savefig(os.path.join(OUT_DIR, "cbf_margin.png"))
    plt.close(fig)

    summary = {
        "scenarios": res,
        "monte_carlo": {
            "N": M,
            "steps_per_trajectory": 10,
            "violations": violations,
            "min_margin": min_margin,
        },
    }
    with open(os.path.join(OUT_DIR, "results.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, ensure_ascii=False, indent=2)
    print(json.dumps(summary, ensure_ascii=False, indent=2))

if __name__ == "__main__":
    main()
