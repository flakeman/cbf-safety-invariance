import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace RoboticsCBF

/-- Parameters of a discrete-time Control Barrier Function (CBF). -/
structure CBFParams where
  α : ℝ          -- class-K decay rate
  hα_pos : 0 < α
  hα_le : α ≤ 1

/-- Safety margin state `h(x) ≥ 0` means the system is inside the safe set. -/
structure SafeState where
  h : ℝ
  hsafe : 0 ≤ h

/-- One-step discrete CBF inequality: `h_next ≥ (1 - α) * h`. -/
def cbfStepValid (p : CBFParams) (h h_next : ℝ) : Prop :=
  (1 - p.α) * h ≤ h_next

/-- Single-step forward invariance: if `h ≥ 0` and `cbfStepValid`, then `h_next ≥ 0`. -/
theorem cbf_single_step_safe (p : CBFParams) (st : SafeState) (h_next : ℝ)
    (hstep : cbfStepValid p st.h h_next) :
    0 ≤ h_next := by
  have h1 : 0 ≤ 1 - p.α := by linarith [p.hα_le]
  have h2 : 0 ≤ (1 - p.α) * st.h := mul_nonneg h1 st.hsafe
  dsimp only [cbfStepValid] at hstep
  linarith [hstep]

/-- Multi-step forward invariance over an arbitrary finite trajectory `hs`. -/
def TrajectoryValid (p : CBFParams) : ℝ → List ℝ → Prop
  | _, [] => True
  | h, h_next :: rest => cbfStepValid p h h_next ∧ TrajectoryValid p h_next rest

/-- Every state along a CBF-valid trajectory stays inside the safe set `h ≥ 0`. -/
theorem cbf_trajectory_safe (p : CBFParams) (h0 : ℝ) (hs : List ℝ)
    (hinit : 0 ≤ h0) (hvalid : TrajectoryValid p h0 hs) :
    ∀ h ∈ hs, 0 ≤ h := by
  induction hs generalizing h0 with
  | nil =>
      intro h hmem
      simp at hmem
  | cons h_next rest ih =>
      rcases hvalid with ⟨hstep, hrest⟩
      have hnext_safe : 0 ≤ h_next := cbf_single_step_safe p ⟨h0, hinit⟩ h_next hstep
      intro h hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · exact hnext_safe
      · exact ih h_next hnext_safe hrest h htail

/-- Concrete 1D position safety barrier `h(x) = x_max - x` with control `u`. -/
def barrier1D (x_max x : ℝ) : ℝ := x_max - x

/-- Safe control bound guaranteeing the CBF condition for `x_next = x + u`. -/
def safeControl (p : CBFParams) (x_max x u : ℝ) : Prop :=
  u ≤ p.α * (x_max - x)

/-- End-to-end theorem: if a robot starts at `x0 ≤ x_max` and applies a control
satisfying `u ≤ α * (x_max - x)`, then the resulting state remains safe (`x_next ≤ x_max`)
and satisfies the discrete CBF inequality. -/
theorem cbf_robot_1d_e2e (p : CBFParams) (x_max x0 u : ℝ)
    (hinit : x0 ≤ x_max) (hctrl : safeControl p x_max x0 u) :
    let x1 := x0 + u
    x1 ≤ x_max ∧ cbfStepValid p (barrier1D x_max x0) (barrier1D x_max x1) := by
  have h0_safe : 0 ≤ barrier1D x_max x0 := by
    dsimp only [barrier1D]
    linarith
  have hstep : cbfStepValid p (barrier1D x_max x0) (barrier1D x_max (x0 + u)) := by
    dsimp only [cbfStepValid, barrier1D, safeControl] at *
    linarith
  have h1_safe : 0 ≤ barrier1D x_max (x0 + u) :=
    cbf_single_step_safe p ⟨barrier1D x_max x0, h0_safe⟩ (barrier1D x_max (x0 + u)) hstep
  constructor
  · dsimp only [barrier1D] at h1_safe
    linarith
  · exact hstep

#print axioms cbf_robot_1d_e2e
#print axioms cbf_trajectory_safe

end RoboticsCBF
