#!/usr/bin/env python3
"""Reproducible numerical verification for Level-3 continuous-time CBFLibrary.lean.

Checks across 10,000 randomized trajectories on [0, T]:
1. cbf_continuous_exp_lower_bound: h(t) >= h(0) * exp(-alpha * t) when h'(t) >= -alpha * h(t).
2. cbf_continuous_forward_invariant: h(t) >= 0 on [0, T] when h(0) >= 0.
3. cbf_continuous_issf_bound: (h(0) + d/alpha) * exp(-alpha * t) - d/alpha <= h(t)
   when h'(t) >= -alpha * h(t) - d.
"""

import math
import random


def integrate_linear_barrier(alpha: float, h0: float, T: float, n_steps: int, slack_fn) -> list[tuple[float, float]]:
    """Integrate h'(t) = -alpha * h(t) + slack(t) with exact exponential Euler step."""
    dt = T / n_steps
    decay = math.exp(-alpha * dt)
    h = h0
    pts = [(0.0, h)]
    for i in range(n_steps):
        t_mid = (i + 0.5) * dt
        s = slack_fn(t_mid)
        # Exact solution of h' = -alpha * h + s on [0, dt] for constant s
        h = h * decay + (s / alpha) * (1.0 - decay)
        pts.append(((i + 1) * dt, h))
    return pts


def main() -> None:
    rng = random.Random(2026)
    n_trials = 10_000
    n_steps = 50
    tol = 1e-10

    exp_ok = 0
    inv_checked = 0
    inv_ok = 0
    issf_ok = 0
    max_exp_violation = 0.0
    max_issf_violation = 0.0

    for _ in range(n_trials):
        alpha = rng.uniform(0.05, 1.0)
        T = rng.uniform(0.5, 5.0)
        h0 = rng.uniform(-2.0, 10.0)
        d = rng.uniform(0.0, 3.0)
        amp = rng.uniform(0.0, 2.0)
        freq = rng.uniform(0.5, 3.0)

        # 1. Nominal CBF: slack(t) >= 0
        pts_nom = integrate_linear_barrier(
            alpha, h0, T, n_steps, lambda t, a=amp, f=freq: a * (1.0 + math.sin(f * t))
        )
        ok_exp = True
        ok_inv = True
        for t, h in pts_nom:
            lb = h0 * math.exp(-alpha * t)
            viol = lb - h
            if viol > max_exp_violation:
                max_exp_violation = viol
            if viol > tol:
                ok_exp = False
            if h0 >= 0.0 and h < -tol:
                ok_inv = False
        if ok_exp:
            exp_ok += 1
        if h0 >= 0.0:
            inv_checked += 1
            if ok_inv:
                inv_ok += 1

        # 2. ISSf-CBF: slack(t) >= -d
        pts_dist = integrate_linear_barrier(
            alpha, h0, T, n_steps, lambda t, dd=d, f=freq: -dd * (0.5 + 0.5 * math.cos(f * t))
        )
        ok_issf = True
        for t, h in pts_dist:
            lb_issf = (h0 + d / alpha) * math.exp(-alpha * t) - d / alpha
            viol = lb_issf - h
            if viol > max_issf_violation:
                max_issf_violation = viol
            if viol > tol:
                ok_issf = False
        if ok_issf:
            issf_ok += 1

    print(f"trials={n_trials}, steps_per_trial={n_steps}")
    print(f"exp_lower_bound: {exp_ok}/{n_trials} (max_violation={max_exp_violation:.3e})")
    print(f"forward_invariant (h0>=0): {inv_ok}/{inv_checked}")
    print(f"issf_bound: {issf_ok}/{n_trials} (max_violation={max_issf_violation:.3e})")

    assert exp_ok == n_trials
    assert inv_ok == inv_checked
    assert issf_ok == n_trials
    print("OK: all Level-3 continuous-time CBF checks passed.")


if __name__ == "__main__":
    main()
