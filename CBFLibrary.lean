import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Topology

/-!
# Discrete-Time Control Barrier Functions (CBF) Library

An idiomatic Lean 4 / Mathlib4 formalization of discrete-time Control Barrier Functions
for safety-critical dynamical systems.

## Main Definitions
* `CBFParams`: Decay-rate parameter `α ∈ (0, 1]` for class-`κ` discrete barrier constraints.
* `SafeState`: A state together with its non-negativity safety certificate `0 ≤ h`.
* `cbfStepValid`: The one-step discrete CBF inequality `(1 - α) * h ≤ h'`.
* `TrajectoryValid`: Predicate asserting `cbfStepValid` along a finite trajectory `List ℝ`.
* `SafeLinear1D`: A 1D controlled system `x' = x + u` with safety upper bound `x ≤ xMax`.

## Main Results
* `cbf_single_step_safe`: One-step forward invariance of `{h | 0 ≤ h}`.
* `cbf_geometric_lower_bound`: Closed-form lower bound `(1 - α)^n * h₀ ≤ h_n` over `n` steps.
* `cbf_nat_step_safe`: Forward invariance for all `n : ℕ` along any discrete sequence `h : ℕ → ℝ`.
* `cbf_trajectory_safe`: Forward invariance over arbitrary finite lists `List ℝ`.
* `cbf_composition_min`: Composing two simultaneous barriers via `min` preserves safety.
* `cbf_counterexample_alpha_gt_one`: Formal proof that `α > 1` breaks forward invariance.
* `cbf_robot_1d_e2e`: End-to-end safety theorem for a 1D controlled robot under a CBF filter.
* `cbf_filter_minimality`: The clamping safety filter `min uDes (α * (xMax - x))` is safe and
  maximally close to the desired control `uDes` among all safe controls.
-/

namespace RoboticsCBF

/-- Parameters of a discrete-time Control Barrier Function (CBF) with decay rate `α ∈ (0, 1]`. -/
structure CBFParams where
  /-- Class-`κ` linear decay factor governing how fast the system may approach the boundary. -/
  α : ℝ
  /-- Strict positivity ensures non-trivial barrier decay. -/
  hα_pos : 0 < α
  /-- Upper bound `α ≤ 1` is necessary and sufficient for one-step forward invariance. -/
  hα_le : α ≤ 1

/-- A scalar safety-margin certificate `h ≥ 0`. -/
structure SafeState where
  /-- Value of the barrier function `h(x)`. -/
  h : ℝ
  /-- Proof that the state lies inside the safe set `{x | h(x) ≥ 0}`. -/
  hsafe : 0 ≤ h

/-- A 1D discrete-time controlled system with upper position limit `xMax`. -/
structure SafeLinear1D where
  /-- Upper safety boundary `x_max`. -/
  xMax : ℝ
  /-- CBF decay parameters. -/
  params : CBFParams

/-- One-step discrete CBF inequality: `(1 - α) * h ≤ h'`. -/
def cbfStepValid (p : CBFParams) (h h' : ℝ) : Prop :=
  (1 - p.α) * h ≤ h'

/-- Validity of a finite trajectory `hs` starting from `h₀` under CBF parameter `p`. -/
def TrajectoryValid (p : CBFParams) : ℝ → List ℝ → Prop
  | _, [] => True
  | h, h' :: rest => cbfStepValid p h h' ∧ TrajectoryValid p h' rest

/-- Barrier function `h(x) = xMax - x` for a 1D upper safety boundary. -/
def barrier1D (sys : SafeLinear1D) (x : ℝ) : ℝ := sys.xMax - x

/-- Safe control condition guaranteeing the discrete CBF inequality for `x' = x + u`. -/
def safeControl (sys : SafeLinear1D) (x u : ℝ) : Prop :=
  u ≤ sys.params.α * barrier1D sys x

/-- Closed-form clamping safety filter projecting a desired control `uDes` into the safe set. -/
def safetyFilter (sys : SafeLinear1D) (x uDes : ℝ) : ℝ :=
  min uDes (sys.params.α * barrier1D sys x)

/-! ### Core Invariance Theorems -/

/-- The contraction factor `1 - α` is always non-negative for valid `CBFParams`. -/
lemma one_sub_alpha_nonneg (p : CBFParams) : 0 ≤ 1 - p.α := by
  linarith [p.hα_le]

/-- **Single-step forward invariance**: if `h ≥ 0` and `(1 - α) * h ≤ h'`, then `h' ≥ 0`. -/
theorem cbf_single_step_safe (p : CBFParams) (st : SafeState) (h' : ℝ)
    (hstep : cbfStepValid p st.h h') : 0 ≤ h' := by
  dsimp only [cbfStepValid] at hstep
  have hmul : 0 ≤ (1 - p.α) * st.h := mul_nonneg (one_sub_alpha_nonneg p) st.hsafe
  linarith

/-- **Closed-form geometric decay lower bound**: along any sequence `h : ℕ → ℝ`
satisfying `cbfStepValid p (h t) (h (t + 1))` for all `t`, we have
`(1 - α)^n * h 0 ≤ h n` for every `n : ℕ`. -/
theorem cbf_geometric_lower_bound (p : CBFParams) (h : ℕ → ℝ)
    (hstep : ∀ t, cbfStepValid p (h t) (h (t + 1))) :
    ∀ n : ℕ, (1 - p.α) ^ n * h 0 ≤ h n
  | 0 => by simp
  | n + 1 => by
      have ih := cbf_geometric_lower_bound p h hstep n
      have hnonneg : 0 ≤ 1 - p.α := one_sub_alpha_nonneg p
      have hmul : (1 - p.α) * ((1 - p.α) ^ n * h 0) ≤ (1 - p.α) * h n :=
        mul_le_mul_of_nonneg_left ih hnonneg
      have hnext : (1 - p.α) * h n ≤ h (n + 1) := hstep n
      calc
        (1 - p.α) ^ (n + 1) * h 0
            = (1 - p.α) * ((1 - p.α) ^ n * h 0) := by ring
        _ ≤ (1 - p.α) * h n := hmul
        _ ≤ h (n + 1) := hnext

/-- **Infinite-horizon forward invariance**: starting from `0 ≤ h 0`, every state `h n`
satisfies `0 ≤ h n` for all `n : ℕ`. -/
theorem cbf_nat_step_safe (p : CBFParams) (h : ℕ → ℝ)
    (hinit : 0 ≤ h 0) (hstep : ∀ t, cbfStepValid p (h t) (h (t + 1))) (n : ℕ) :
    0 ≤ h n := by
  have hbound := cbf_geometric_lower_bound p h hstep n
  have hpow : 0 ≤ (1 - p.α) ^ n := pow_nonneg (one_sub_alpha_nonneg p) n
  exact le_trans (mul_nonneg hpow hinit) hbound

/-- **Finite-trajectory forward invariance**: every element of a CBF-valid `List ℝ`
remains non-negative. -/
theorem cbf_trajectory_safe (p : CBFParams) (h0 : ℝ) (hs : List ℝ)
    (hinit : 0 ≤ h0) (hvalid : TrajectoryValid p h0 hs) :
    ∀ h ∈ hs, 0 ≤ h := by
  induction hs generalizing h0 with
  | nil =>
      intro h hmem
      simp at hmem
  | cons h' rest ih =>
      rcases hvalid with ⟨hstep, hrest⟩
      have hsafe' : 0 ≤ h' := cbf_single_step_safe p ⟨h0, hinit⟩ h' hstep
      intro h hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · exact hsafe'
      · exact ih h' hsafe' hrest h htail

/-! ### Barrier Composition & Counterexample -/

/-- **Composition of two barriers**: if both `h₁` and `h₂` satisfy the CBF inequality
with parameter `p`, then their pointwise minimum `min h₁ h₂` also satisfies it. -/
theorem cbf_composition_min (p : CBFParams) (h1 h2 h1' h2' : ℝ)
    (hs1 : cbfStepValid p h1 h1') (hs2 : cbfStepValid p h2 h2') :
    cbfStepValid p (min h1 h2) (min h1' h2') := by
  dsimp only [cbfStepValid] at hs1 hs2 ⊢
  have hnonneg : 0 ≤ 1 - p.α := one_sub_alpha_nonneg p
  apply le_min
  · exact le_trans (mul_le_mul_of_nonneg_left (min_le_left h1 h2) hnonneg) hs1
  · exact le_trans (mul_le_mul_of_nonneg_left (min_le_right h1 h2) hnonneg) hs2

/-- **Formal counterexample for `α > 1`**: when the upper bound `α ≤ 1` is violated,
there exists a safe state `h > 0` and a next state `h' < 0` satisfying `(1 - α) * h ≤ h'`. -/
theorem cbf_counterexample_alpha_gt_one (α : ℝ) (hgt : 1 < α) :
    ∃ h h' : ℝ, 0 < h ∧ (1 - α) * h ≤ h' ∧ h' < 0 := by
  refine ⟨1, 1 - α, by norm_num, by linarith, by linarith⟩

/-! ### End-to-End Safety Filter for 1D Controlled Systems -/

/-- The clamping safety filter always produces a safe control input. -/
theorem safetyFilter_is_safe (sys : SafeLinear1D) (x uDes : ℝ) :
    safeControl sys x (safetyFilter sys x uDes) := by
  dsimp only [safeControl, safetyFilter]
  exact min_le_right _ _

/-- **Optimality (minimality) of the safety filter**: among all safe controls `u`,
`safetyFilter` is the largest control not exceeding `uDes` (closest possible to `uDes`). -/
theorem safetyFilter_optimal (sys : SafeLinear1D) (x uDes u : ℝ)
    (h_le_des : u ≤ uDes) (h_safe : safeControl sys x u) :
    u ≤ safetyFilter sys x uDes := by
  dsimp only [safetyFilter]
  exact le_min h_le_des h_safe

/-- **End-to-end 1D robot safety theorem**: for any `x₀ ≤ xMax` and any desired control `uDes`,
applying `safetyFilter` guarantees `x₁ ≤ xMax`, satisfies the discrete CBF inequality,
and is optimal among all safe controls not exceeding `uDes`. -/
theorem cbf_robot_1d_e2e (sys : SafeLinear1D) (x0 uDes : ℝ) (hinit : x0 ≤ sys.xMax) :
    let u := safetyFilter sys x0 uDes
    let x1 := x0 + u
    x1 ≤ sys.xMax ∧
    cbfStepValid sys.params (barrier1D sys x0) (barrier1D sys x1) ∧
    (∀ u', u' ≤ uDes → safeControl sys x0 u' → u' ≤ u) := by
  have hu_safe : safeControl sys x0 (safetyFilter sys x0 uDes) :=
    safetyFilter_is_safe sys x0 uDes
  have hstep : cbfStepValid sys.params (barrier1D sys x0)
      (barrier1D sys (x0 + safetyFilter sys x0 uDes)) := by
    dsimp only [cbfStepValid, barrier1D, safeControl] at hu_safe ⊢
    linarith
  have h0_safe : 0 ≤ barrier1D sys x0 := by
    dsimp only [barrier1D]; linarith
  have h1_safe : 0 ≤ barrier1D sys (x0 + safetyFilter sys x0 uDes) :=
    cbf_single_step_safe sys.params ⟨barrier1D sys x0, h0_safe⟩ _ hstep
  refine ⟨by dsimp only [barrier1D] at h1_safe; linarith, hstep, ?_⟩
  intro u' hle hsafe'
  exact safetyFilter_optimal sys x0 uDes u' hle hsafe'

#print axioms cbf_robot_1d_e2e
#print axioms cbf_nat_step_safe
#print axioms cbf_trajectory_safe
#print axioms cbf_composition_min
#print axioms cbf_counterexample_alpha_gt_one

/-! ### Continuous-Time Nagumo Condition & Asymptotic Closure -/

/-- **Continuous-time CBF boundary (Nagumo) condition**: if a differentiable barrier
`h : ℝ → ℝ` satisfies `HasDerivAt h h' t` and the continuous-time CBF inequality
`h' ≥ -α * h t`, then at the safety boundary `h t = 0` its derivative is non-negative (`h' ≥ 0`). -/
theorem cbf_continuous_boundary_nonneg (p : CBFParams) (h : ℝ → ℝ) (t h' : ℝ)
    (_hderiv : HasDerivAt h h' t)
    (hboundary : h t = 0)
    (hcbf : -p.α * h t ≤ h') :
    0 ≤ h' := by
  rw [hboundary] at hcbf
  linarith

/-- **Asymptotic closure of the safe set**: if a discrete CBF-valid trajectory
`h : ℕ → ℝ` starting from `0 ≤ h 0` converges to `L`, then `0 ≤ L`. -/
theorem cbf_limit_safe (p : CBFParams) (h : ℕ → ℝ) (L : ℝ)
    (hinit : 0 ≤ h 0)
    (hstep : ∀ t, cbfStepValid p (h t) (h (t + 1)))
    (htend : Tendsto h atTop (𝓝 L)) :
    0 ≤ L :=
  ge_of_tendsto htend (Eventually.of_forall (cbf_nat_step_safe p h hinit hstep))

#print axioms cbf_continuous_boundary_nonneg
#print axioms cbf_limit_safe

end RoboticsCBF
