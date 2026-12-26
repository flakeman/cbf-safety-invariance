# Discrete-Time Control Barrier Functions (CBF) Library in Lean 4 (`Mathlib4`)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25635713.svg)](https://doi.org/10.5281/zenodo.25635713)

An idiomatic **Lean 4 / Mathlib4** (`ℝ`) formalization of **discrete-time Control Barrier Functions (CBF)** for safety-critical dynamical systems (`leanprover/lean4:v4.38.0-rc2`), accompanied by an independent Python Monte Carlo verification (`100,000` transitions) and plots.

**Author:** Vladimir Kulanov (`flakeman`)  
**Domain:** Robotics & Control / `Control Barrier Functions`

---

## Library Overview (`CBFLibrary.lean` / `Module/Proof.lean`)

**3 documented structures:** `CBFParams`, `SafeState`, `SafeLinear1D`.

**10 verified theorems & lemmas (0 `sorry`, 0 `admit`, 0 warnings):**
1. `one_sub_alpha_nonneg` — non-negativity of contraction factor `1 - α`.
2. `cbf_single_step_safe` — single-step forward invariance of `{h | 0 ≤ h}`.
3. `cbf_geometric_lower_bound` — closed-form lower bound `(1 - α)^n * h₀ ≤ h n`.
4. `cbf_nat_step_safe` — infinite-horizon forward invariance `∀ n : ℕ, 0 ≤ h n`.
5. `cbf_trajectory_safe` — forward invariance over arbitrary finite lists `List ℝ`.
6. `cbf_composition_min` — composing two simultaneous barriers via `min` preserves safety.
7. `cbf_counterexample_alpha_gt_one` — formal proof that `α > 1` breaks forward invariance.
8. `safetyFilter_is_safe` — the clamping filter `min uDes (α * (xMax - x))` is always safe.
9. `safetyFilter_optimal` — maximality/optimality of the clamping safety filter.
10. **`cbf_robot_1d_e2e`** — end-to-end safety and optimality theorem for a 1D controlled robot.

### Verification Status
- `lake env lean CBFLibrary.lean` → **exit code `0`** (`0` errors, `0` warnings, `0 sorry`, `0 admit`).
- `#print axioms` → `[propext, Classical.choice, Quot.sound]`.

## Numerical Verification (`simulate.py`)
- **Monte Carlo (`10,000` trajectories × `10` steps = `100,000` transitions):** **`0` violations**, `min_margin = 0.0`.
- **Counterexample (`α = 1.30 > 1`):** breaks safety with `h_min = -0.3`.

![CBF Scenarios](cbf_scenarios.png)
![CBF Safety Margin](cbf_margin.png)

## Quick Start
```bash
git clone https://github.com/flakeman/cbf-safety-invariance.git
cd cbf-safety-invariance
lake env lean CBFLibrary.lean
python simulate.py
```

## Citation
```bibtex
@software{kulanov2026_cbf_safety_invariance,
  author = {Kulanov, Vladimir},
  title = {Discrete-Time Control Barrier Functions (CBF) Library in Lean 4},
  version = {2.0.0},
  year = {2026},
  doi = {10.5281/zenodo.25635713},
  url = {https://github.com/flakeman/cbf-safety-invariance}
}
```
