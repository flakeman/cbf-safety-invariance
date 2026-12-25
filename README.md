# Discrete-Time Control Barrier Functions (CBF) Forward Invariance in Lean 4 (`Mathlib4`)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked formalization of **discrete-time Control Barrier Functions (CBF)** over `ℝ` (`Mathlib4`) in **Lean 4** (`leanprover/lean4:v4.38.0-rc2`), proving forward invariance of safe sets `h(x) ≥ 0`, accompanied by an independent Python Monte Carlo verification and plots.

**Author:** Vladimir Kulanov (`flakeman`)  
**Domain:** Robotics & Control / `Control Barrier Functions`

---

## Formalized Theorems (`Module/Proof.lean`)

1. `cbf_single_step_safe` — if `0 < α ≤ 1`, `h ≥ 0`, and `(1 - α) * h ≤ h_next`, then `0 ≤ h_next`.
2. `cbf_trajectory_safe` — inductive forward invariance along any finite trajectory `List ℝ`.
3. **`cbf_robot_1d_e2e`** (end-to-end theorem) — for `x_next = x + u` with barrier `h(x) = x_max - x`, applying `u ≤ α * (x_max - x)` guarantees `x_next ≤ x_max` and satisfies the discrete CBF inequality.

### Verification Status
- `lake env lean CBFModel.lean` → **exit code `0`** (0 errors, 0 warnings, 0 `sorry`, 0 `admit`).
- `#print axioms` → `[propext, Classical.choice, Quot.sound]`.

---

## Numerical Verification (`simulate.py`)

- **Conservative (`α = 0.25`):** `x_final = 9.9977`, `h_min = 0.002328` (`safe = true`)
- **Balanced (`α = 0.50`):** `x_final = 10.0`, `h_min = 0.0` (`safe = true`)
- **Boundary (`α = 1.00`):** `x_final = 10.0`, `h_min = 0.0` (`safe = true`)
- **Counterexample (`α = 1.30`, violates `α ≤ 1`):** `h_min = -0.3` (`safe = false`!)
- **Monte Carlo (`10,000` trajectories × `10` steps = `100,000` transitions):** **`0` violations**, `min_margin = 0.0`.

![CBF Scenarios](cbf_scenarios.png)
![CBF Safety Margin](cbf_margin.png)

## Quick Start
```bash
git clone https://github.com/flakeman/cbf-safety-invariance.git
cd cbf-safety-invariance
lake env lean Module/Proof.lean
python simulate.py
```
