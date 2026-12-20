import Gauge

open Set MeasureTheory Real Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise

noncomputable section
namespace StandingWave
variable {h : Space → ℝ} {M q t : ℝ}

/-- The defining sublevel extends smoothly and has a nonzero differential
at each point of the boundary. This is the regular level set criterion. -/
def RegularBoundary (D : Set Space) : Prop :=
  ∃ g : Space → ℝ, D = {x | g x < 0} ∧
    ∀ x ∈ frontier D, g x = 0 ∧ ContDiffAt ℝ ∞ g x ∧ fderiv ℝ g x ≠ 0

/-- Symmetry under all rotations about the vertical axis and reflection in
the horizontal plane, expressed through their common orbits. -/
def Symmetric (D : Set Space) : Prop :=
  ∀ x y, ‖x‖ = ‖y‖ → |x 2| = |y 2| → (x ∈ D ↔ y ∈ D)

structure Admissible (D : Set Space) : Prop where
  nonempty : D.Nonempty
  bounded : Bornology.IsBounded D
  isOpen : IsOpen D
  segments : ∀ ⦃x⦄, x ∈ closure D → ∀ ⦃y⦄, y ∈ closure D → x ≠ y →
    ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a+b = 1 → a • x + b • y ∈ D
  regular : RegularBoundary D
  symmetry : Symmetric D
  slab : ∀ x ∈ closure D, |x 2| < π / 2

theorem Admissible.strictConvex {D : Set Space} (hD : Admissible D) : StrictConvex ℝ D := by
  intro x hx y hy hxy a b ha hb hab
  rw [hD.isOpen.interior_eq]
  exact hD.segments (subset_closure hx) (subset_closure hy) hxy ha hb hab

theorem Shape.scale_gauge (hs : Shape h M q) (x : Space) (r : ℝ) (hr : 0 < r) :
    gauge h (r • x) = r^2 * gauge h x := by
  simp only [gauge, hs.hom r hr x, norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
  ring

theorem Shape.regular (hs : Shape h M q) (ht : 0 < t) : RegularBoundary (body h t) := by
  refine ⟨fun x => gauge h x - t, by ext; simp [body], ?_⟩
  intro x hx
  have he : gauge h x = t :=
    frontier_lt_subset_eq hs.gauge_continuous (continuous_const (y := t)) hx
  have hn : x ≠ 0 := by
    intro hz
    rw [hz, gauge_zero] at he
    exact ht.ne he
  let f := fun y => gauge h y - t
  have hf : ContDiffAt ℝ ∞ f x := (hs.gauge_smooth x hn).sub contDiffAt_const
  refine ⟨sub_eq_zero.mpr he, hf, ?_⟩
  have hline : HasDerivAt (fun r : ℝ => r • x) x 1 := by
    simpa only [one_smul] using! (hasDerivAt_id' (1:ℝ)).smul_const x
  have hdiff : HasFDerivAt f (fderiv ℝ f x) ((1:ℝ) • x) := by
    rw [one_smul]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have h1 := hdiff.comp_hasDerivAt (1:ℝ) hline
  have h2 : HasDerivAt (f ∘ fun r : ℝ => r • x) (2*t) 1 := by
    have hg : HasDerivAt (fun r : ℝ => r^2*t-t) (2*t) 1 := by
      simpa using (((hasDerivAt_id' (1:ℝ)).pow 2).mul_const t).sub_const t
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with r hr
    simp only [Function.comp_apply, f, hs.scale_gauge x r hr, he]
  intro hz
  have h3 := h1.unique h2
  change fderiv ℝ f x = 0 at hz
  rw [hz] at h3
  exact (by positivity : 0 < 2*t).ne (by simpa using h3)

private theorem strict_segment {f : ℝ → ℝ} {l r u : ℝ}
    (hcont : Continuous f) (hl : f l ≤ t) (hr : f r ≤ t)
    (h₁ : l < u) (h₂ : u < r)
    (hpos : ∀ s ∈ Ioo l r, 0 < deriv (deriv f) s) :
    f u < t := by
  have hcv : StrictConvexOn ℝ (Icc l r) f :=
    strictConvexOn_of_deriv2_pos (convex_Icc l r) hcont.continuousOn (by
      rw [interior_Icc]
      exact hpos)
  have hlt : l < r := h₁.trans h₂
  let a := (r-u)/(r-l)
  let b := (u-l)/(r-l)
  have ha : 0 < a := div_pos (sub_pos.mpr h₂) (sub_pos.mpr hlt)
  have hb : 0 < b := div_pos (sub_pos.mpr h₁) (sub_pos.mpr hlt)
  have hab : a+b = 1 := by
    dsimp [a,b]
    rw [← add_div, div_eq_iff (sub_ne_zero.mpr hlt.ne')]
    ring
  have hw : a • l + b • r = u := by
    simp only [smul_eq_mul, a, b]
    field_simp
    ring
  have he := hcv.2 (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.ne ha hb hab
  rw [hw, smul_eq_mul, smul_eq_mul] at he
  exact lt_of_lt_of_le he (by
    calc a*f l + b*f r ≤ a*t + b*t := add_le_add
            (mul_le_mul_of_nonneg_left hl ha.le) (mul_le_mul_of_nonneg_left hr hb.le)
      _ = t := by rw [← add_mul, hab, one_mul])

/-- The squared gauge is strictly convex along every segment avoiding zero
in its interior. Any segment through zero splits into two such segments. -/
theorem Shape.chord (hs : Shape h M q) (ht : 0 < t)
    (x y : Space) (hx : gauge h x ≤ t) (hy : gauge h y ≤ t) (hxy : x ≠ y)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) :
    gauge h (a • x + b • y) < t := by
  let X := path x (y-x)
  let f := gauge h ∘ X
  have hcont : Continuous f := hs.gauge_continuous.comp
    (continuous_iff_continuousAt.mpr fun s => (path_deriv _ _ s).continuousAt)
  have h0 : f 0 ≤ t := by simpa [f,X] using hx
  have h1 : f 1 ≤ t := by simpa [f,X] using hy
  have hb1 : b < 1 := by linarith
  have hv := sub_ne_zero.mpr hxy.symm
  have hinj : Function.Injective X := by
    intro u v huv
    exact smul_left_injective ℝ hv (add_left_cancel (a := x) huv)
  have hp (s : ℝ) (hX : X s ≠ 0) : 0 < deriv (deriv f) s :=
    hs.gauge_second_pos x (y-x) s hX hv
  have hw : a • x + b • y = X b := by
    unfold X path
    rw [show a = 1-b by linarith, sub_smul, one_smul, smul_sub]
    abel
  rw [hw]
  change f b < t
  by_cases hcross : ∃ s ∈ Ioo (0:ℝ) 1, X s = 0
  · obtain ⟨s,hs0,hs1⟩ := hcross
    have hs2 : f s = 0 := by simp [f,hs1]
    rcases lt_trichotomy b s with hl | he | hr
    · exact strict_segment hcont h0 (hs2.le.trans ht.le) hb hl (fun u hu => hp u
        (fun h => hu.2.ne (hinj (h.trans hs1.symm))))
    · exact he.symm ▸ (hs2.trans_lt ht)
    · exact strict_segment hcont (hs2.le.trans ht.le) h1 hr hb1 (fun u hu => hp u
        (fun h => hu.1.ne' (hinj (h.trans hs1.symm))))
  · exact strict_segment hcont h0 h1 hb hb1 (fun u hu => hp u
      (fun h => hcross ⟨u,hu,h⟩))

theorem Shape.le_of_closure (hs : Shape h M q) {x : Space}
    (hx : x ∈ closure (body h t)) : gauge h x ≤ t :=
  closure_minimal (s := body h t) (t := {x | gauge h x ≤ t})
    (fun y hz => show gauge h y ≤ t from le_of_lt (show gauge h y < t from hz)) (isClosed_le hs.gauge_continuous continuous_const) hx

theorem Shape.radius_bound (hs : Shape h M q) (ht : 0 < t) {x : Space}
    (hx : x ∈ closure (body h t)) : ‖x‖ ≤ √t * exp M := by
  have h₁ : ‖x‖^2 ≤ t * exp (2*M) := by
    calc ‖x‖^2 = gauge h x * exp (2 * h x) := by
              rw [gauge, mul_assoc, ← exp_add, show -2*h x + 2*h x = 0 by ring,
                exp_zero, mul_one]
      _ ≤ t * exp (2*M) := mul_le_mul (hs.le_of_closure hx)
        (exp_le_exp.mpr (by linarith [(abs_le.mp (hs.bound x)).2])) (exp_pos _).le ht.le
  rw [two_mul,exp_add] at h₁
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ √t * exp M)
  rw [mul_pow, Real.sq_sqrt ht.le, sq (exp M)]
  exact h₁

theorem Shape.admissible (hs : Shape h M q) (ht : 0 < t) (hR : √t * exp M < π / 2) :
    Admissible (body h t) := by
  refine ⟨⟨0, by simpa [body] using ht⟩, ?_, isOpen_lt hs.gauge_continuous continuous_const,
    ?_, hs.regular ht, ?_, ?_⟩
  · exact isBounded_iff_forall_norm_le.mpr ⟨_, fun _ hx =>
      hs.radius_bound ht (subset_closure hx)⟩
  · intro x hx y hy hxy a b ha hb hab
    exact hs.chord ht x y (hs.le_of_closure hx) (hs.le_of_closure hy) hxy a b ha hb hab
  · intro x y he hz
    simp only [body, mem_ofPred_eq, gauge, hs.symmetry x y he hz, he]
  · intro x hx
    have h1 : |x 2| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 2
    exact lt_of_le_of_lt (h1.trans (hs.radius_bound ht hx)) hR

end StandingWave
end
