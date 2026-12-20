import Mathlib

/-!
Geometric part of PC-90467.  The log-radius h is extended with degree zero
away from the origin.  The value assigned to h at zero is irrelevant.
-/
open Set MeasureTheory Real Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise

noncomputable section
namespace StandingWave

abbrev Space := EuclideanSpace ℝ (Fin 3)
def gauge (h : Space → ℝ) (x : Space) := ‖x‖^2 * exp (-2 * h x)
def body (h : Space → ℝ) (t : ℝ) : Set Space := {x | gauge h x < t}
def path (x v : Space) (s : ℝ) := x + s • v

/-- For the degree-zero extension along a straight line the spherical Hessian
on the tangent component of v is A·h″ + 2B·h′ where A = ‖x‖² and B = x⋅v.
The squared norm of that tangent component is ‖v‖² - B²/A.
We use this line version of the Hessian estimate as an explicit hypothesis. -/
def CurvatureBound (h : Space → ℝ) (q : ℝ) : Prop :=
  ∀ (x v : Space) (s : ℝ), path x v s ≠ 0 →
    let A := ‖path x v s‖^2
    let B := ⟪path x v s,v⟫
    let f := h ∘ path x v
    A^2 * deriv (deriv f) s + 2*A*B * deriv f s ≤ q * (A*‖v‖^2 - B^2)

structure Shape (h : Space → ℝ) (M q : ℝ) : Prop where
  smooth : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ h x
  hom : ∀ (r : ℝ), 0 < r → ∀ x, h (r • x) = h x
  bound : ∀ x, |h x| ≤ M
  symmetry : ∀ x y, ‖x‖ = ‖y‖ → |x 2| = |y 2| → h x = h y
  curvature : CurvatureBound h q
  lt_one : q < 1

@[simp] theorem gauge_zero (h : Space → ℝ) : gauge h 0 = 0 := by
  simp [gauge]

@[simp] theorem path_zero (x v : Space) : path x v 0 = x := by simp [path]
@[simp] theorem path_one (x y : Space) : path x (y-x) 1 = y := by simp [path]

theorem path_deriv (x v : Space) (s : ℝ) : HasDerivAt (path x v) v s := by
  simpa only [one_smul] using! (((hasDerivAt_id' s).smul_const v).const_add x)

theorem path_smooth (x v : Space) (s : ℝ) : ContDiffAt ℝ ∞ (path x v) s := by
  unfold path
  fun_prop

variable {h : Space → ℝ} {M q : ℝ}

theorem Shape.gauge_smooth (hs : Shape h M q) (x : Space) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (gauge h) x :=
  (contDiffAt_id.norm_sq ℝ).mul ((contDiffAt_const.mul (hs.smooth x hx)).exp)

theorem Shape.gauge_continuous (hs : Shape h M q) : Continuous (gauge h) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    change Tendsto (gauge h) (𝓝 0) (𝓝 (gauge h 0))
    rw [gauge_zero]
    have hlim : Tendsto (fun z : Space => ‖z‖^2 * exp (2*M)) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun z : Space => ‖z‖^2 * exp (2*M)) by fun_prop).tendsto 0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds (x := (0:ℝ))) hlim ?_ ?_
    · intro z
      simp only [gauge]
      positivity
    · intro z
      simp only [gauge]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (by linarith [(abs_le.mp (hs.bound z)).1])) (sq_nonneg _)
  · exact (hs.gauge_smooth x hx).continuousAt

private theorem quadratic_pos {A B C a b : ℝ}
    (hA : 0 < A) (hC : 0 < C) (hps : B^2 ≤ A*C)
    (hq : q < 1) (hcurv : A^2*b + 2*A*B*a ≤ q*(A*C-B^2)) :
    0 < C - 4*B*a + 2*A*a^2 - A*b := by
  have hsum : 0 < (1-q)*(A*C-B^2) + (B-A*a)^2 + (A*a)^2 := by
    rcases hps.eq_or_lt with he | he
    · rw [← he, sub_self, mul_zero, zero_add]
      by_cases ha : A*a = 0
      · rw [ha, sub_zero, he]
        positivity
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ha)
    · have h1 := mul_pos (sub_pos.mpr hq) (sub_pos.mpr he)
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h1 (sq_nonneg _)) (sq_nonneg _)
  apply pos_of_mul_pos_right _ hA.le
  linarith only [hsum, hcurv]

theorem Shape.gauge_second_pos (hs : Shape h M q) (x v : Space) (s : ℝ)
    (hx : path x v s ≠ 0) (hv : v ≠ 0) :
    0 < deriv (deriv (gauge h ∘ path x v)) s := by
  let X := path x v
  let f := h ∘ X
  have smooth (t : ℝ) (ht : X t ≠ 0) : ContDiffAt ℝ ∞ f t :=
    (hs.smooth _ ht).comp t (path_smooth x v t)
  have heq : deriv (gauge h ∘ X) =ᶠ[𝓝 s]
      (fun t => 2 * ⟪X t, v⟫ * exp (-2*f t) +
        ‖X t‖^2 * (exp (-2*f t) * (-2 * deriv f t))) := by
    filter_upwards [(path_deriv x v s).continuousAt.eventually_ne hx] with t ht
    have hf := ((smooth t ht).differentiableAt (by simp)).hasDerivAt
    exact ((path_deriv x v t).norm_sq.mul ((hf.const_mul (-2)).exp)).deriv
  have hX : HasDerivAt X v s := path_deriv x v s
  have hB : HasDerivAt (fun t => ⟪X t,v⟫) (‖v‖^2) s := by
    simpa [real_inner_self_eq_norm_sq] using
      HasDerivAt.inner ℝ hX (hasDerivAt_const s v)
  have hf := ((smooth s hx).differentiableAt (by simp)).hasDerivAt
  have hf' : DifferentiableAt ℝ (deriv f) s :=
    ((smooth s hx).derivWithin (m := ∞) (by simp)).differentiableAt (by simp)
  have he := (hf.const_mul (-2)).exp
  have hd := ((hB.const_mul 2).mul he).add
    (hX.norm_sq.mul (he.mul (hf'.hasDerivAt.const_mul (-2))))
  have hineq : ⟪X s,v⟫^2 ≤ ‖X s‖^2*‖v‖^2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (X s) v) 2
  have hu := quadratic_pos (sq_pos_of_pos (norm_pos_iff.mpr hx))
    (sq_pos_of_pos (norm_pos_iff.mpr hv)) hineq hs.lt_one (hs.curvature x v s hx)
  change 0 < deriv (deriv (gauge h ∘ X)) s
  simp only [Pi.mul_def, Pi.add_def] at hd
  rw [heq.deriv_eq, hd.deriv]
  convert mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (exp_pos (-2*f s))) hu using 1
  unfold f X
  ring

end StandingWave
end
