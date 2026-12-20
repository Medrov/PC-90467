import Index
import Transfer

/-!
Geometric consequences of coefficientwise estimates. We use smooth extensions
near each nonzero point to differentiate the series without imposing any
regularity on the degree-zero extension at the origin.
-/

open Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section
namespace StandingWave

def tail (N : ℕ) (H : ℕ → Space → ℝ) (t : ℝ) (x : Space) :=
  ∑' j, t^(N+1+j) * H j x

/-- Spherical second derivative in the line formula, including the scale factor. -/
def angular (f : Space → ℝ) (x v : Space) :=
  (‖x‖^2)^2 * iteratedFDeriv ℝ 2 f x (fun _ => v) +
    2*‖x‖^2*⟪x,v⟫ * iteratedFDeriv ℝ 1 f x (fun _ => v)

def gram (x v : Space) := ‖x‖^2 * ‖v‖^2 - ⟪x,v⟫^2

theorem gram_nonneg (x v : Space) : 0 ≤ gram x v := by
  apply sub_nonneg.mpr
  simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x v) 2

variable {N : ℕ} {A : ℕ → ℝ} {T t b c d M q : ℝ}
  {f g : Space → ℝ} {H : ℕ → Space → ℝ} {x v : Space}

theorem angular_line {s : ℝ} (hf : ContDiffAt ℝ ∞ f (path x v s)) :
    angular f (path x v s) v =
    let X := path x v s
    (‖X‖^2)^2 * deriv (deriv (f ∘ path x v)) s +
      2*‖X‖^2*⟪X,v⟫ * deriv (f ∘ path x v) s := by
  have he : deriv (f ∘ path x v) =ᶠ[𝓝 s] fun r => fderiv ℝ f (path x v r) v := by
    have hu : ∀ᶠ y in 𝓝 (path x v s), ContDiffAt ℝ 1 f y :=
      (hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)
    filter_upwards [(path_deriv x v s).continuousAt.tendsto.eventually hu] with r hr
    exact ((hr.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
      (path_deriv x v r)).deriv
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h2 := (hd.comp_hasDerivAt s (path_deriv x v s)).clm_apply (hasDerivAt_const s v)
  simp only [Function.comp_apply] at h2
  simp only [angular, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply, he.eq_of_nhds,
    he.deriv_eq, h2.deriv, map_zero, add_zero]

theorem angular_add (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    angular (f+g) x v = angular f x v + angular g x v := by
  have h (k : ℕ) := iteratedFDeriv_add_apply (i := k) (hf.of_le (by simp)) (hg.of_le (by simp))
  simp only [angular, h, add_apply]
  ring

theorem angular_scale (hf : ContDiffAt ℝ ∞ f x) (r : ℝ) :
    angular (r • f) x v = r * angular f x v := by
  have h (k : ℕ) := iteratedFDeriv_const_smul_apply (a := r) (i := k) (hf.of_le (by simp))
  simp only [angular, h, smul_apply, smul_eq_mul]
  ring

/-- Coefficient hypotheses. For any nonzero x the common local extensions
can be obtained by a smooth cutoff supported away from zero. The derivative
bound may depend on the neighborhood and the derivative order. -/
structure AngularData (N : ℕ) (A : ℕ → ℝ) (H : ℕ → Space → ℝ) (c d : ℝ) : Prop where
  bound : ∀ j x, |H j x| ≤ c * A j
  hom : ∀ j (r : ℝ), 0 < r → ∀ x, H j (r • x) = H j x
  symmetry : ∀ j x y, ‖x‖ = ‖y‖ → |x 2| = |y 2| → H j x = H j y
  second : ∀ j x v, x ≠ 0 → angular (H j) x v ≤ d * A j * gram x v
  extensions : ∀ x, x ≠ 0 → ∃ (G : ℕ → Space → ℝ) (C : ℕ → ℝ),
    (∀ᶠ y in 𝓝 x, ∀ j, H j y = G j y) ∧ (∀ j, ContDiff ℝ ∞ (G j)) ∧
    (∀ k, 0 ≤ C k) ∧ ∀ (k j : ℕ) (y : Space),
      ‖iteratedFDeriv ℝ k (G j) y‖ ≤ C k * ((N+1+j : ℕ) : ℝ)^k * A j

theorem AngularData.local_sum (h : AngularData N A H c d) (hA : ∀ j, 0 ≤ A j)
    (hs : Summable (weighted N T A)) (ht : |t| < T) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (tail N H t) x ∧
    ∀ v, HasSum (fun j => t^(N+1+j) * angular (H j) x v) (angular (tail N H t) x v) := by
  obtain ⟨G,C,he,hG,hC,hd⟩ := h.extensions x hx
  let F := fun j => t^(N+1+j) • G j
  let R := fun k j : ℕ => ‖t^(N+1+j) • (C k * ((N+1+j : ℕ) : ℝ)^k * A j)‖
  have hF (j : ℕ) : ContDiff ℝ ∞ (F j) := (hG j).const_smul (t^(N+1+j))
  have hR (k : ℕ) (_ : (k : ℕ∞) ≤ ⊤) : Summable (R k) := by
    apply derivative_transfer (hC k) hs hA k _ ht
    intro j
    rw [Real.norm_of_nonneg (by have := hC k; have := hA j; positivity)]
  have hFR (k j : ℕ) (y : Space) (_ : (k : ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ k (F j) y‖ ≤ R k j := by
    unfold F R
    rw [iteratedFDeriv_const_smul_apply ((hG j).contDiffAt.of_le (by simp)),
      norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left ((hd k j y).trans (Real.le_norm_self _)) (norm_nonneg _)
  have heq : tail N H t =ᶠ[𝓝 x] fun y => ∑' j, F j y := by
    filter_upwards [he] with y hy
    exact tsum_congr fun j => by simp [F,hy j]
  refine ⟨(contDiff_tsum (N := ⊤) hF hR hFR).contDiffAt.congr_of_eventuallyEq heq, ?_⟩
  intro v
  have hj (k : ℕ) : HasSum (fun j => iteratedFDeriv ℝ k (F j) x (fun _ => v))
      (iteratedFDeriv ℝ k (tail N H t) x (fun _ => v)) := by
    rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_tsum_apply (N := ⊤) hF hR hFR le_top]
    exact ContinuousMultilinearMap.hasSum_eval
      (Summable.of_norm_bounded (hR k le_top) (fun j => hFR k j x le_top)).hasSum _
  refine (((hj 2).mul_left ((‖x‖^2)^2)).add
    ((hj 1).mul_left (2*‖x‖^2*⟪x,v⟫))).congr_fun ?_
  intro j
  change _ = angular (t^(N+1+j) • G j) x v
  have hj' : H j =ᶠ[𝓝 x] G j := he.mono (fun _ hy => hy j)
  rw [angular_scale (hG j).contDiffAt]
  simp only [angular, (hj'.iteratedFDeriv ℝ 2).eq_of_nhds,
    (hj'.iteratedFDeriv ℝ 1).eq_of_nhds]


theorem AngularData.tail_second (h : AngularData N A H c d) (hA : ∀ j, 0 ≤ A j)
    (hs : Summable (weighted N T A)) (hb : (∑' j, weighted N T A j) ≤ b)
    (hd : 0 ≤ d) (ht0 : 0 ≤ t) (ht : t < T) (hx : x ≠ 0) (v : Space) :
    angular (tail N H t) x v ≤ d * b * gram x v := by
  have ha := (h.local_sum hA hs (by rwa [abs_of_nonneg ht0]) hx).2 v
  have hgr := gram_nonneg x v
  refine le_trans (hasSum_le ?_ ha ((hs.hasSum.mul_left d).mul_right (gram x v))) ?_
  · intro j
    have hu := mul_le_mul_of_nonneg_left (h.second j x v hx) (pow_nonneg ht0 (N+1+j))
    have hAj := hA j
    refine hu.trans ?_
    unfold weighted
    calc
      _ = d * (A j * t^(N+1+j)) * gram x v := by ring
      _ ≤ _ := by gcongr
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hd) hgr

/-- Adding the convergent tail to a finite prefix. The positive time condition
is used only in the one-sided estimate of the spherical second derivative. -/
theorem shape_of_tail (hf : Shape f M q) (h : AngularData N A H c d)
    (hA : ∀ j, 0 ≤ A j) (hs : Summable (weighted N T A))
    (hb : (∑' j, weighted N T A j) ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hq : q + d*b < 1) (ht0 : 0 ≤ t) (ht : t < T) :
    Shape (f + tail N H t) (M + c*b) (q + d*b) := by
  have ht' : |t| < T := by rwa [abs_of_nonneg ht0]
  have hg (x : Space) (hx : x ≠ 0) := (h.local_sum hA hs ht' hx).1
  refine ⟨fun x hx => (hf.smooth x hx).add (hg x hx), ?_, ?_, ?_, ?_, hq⟩
  · intro r hr x
    simp only [Pi.add_apply, hf.hom r hr, tail, h.hom _ r hr]
  · intro x
    have hnorm := (norm_transfer (v := fun j => H j x) hc hs hb
      (fun j => by simpa only [Real.norm_eq_abs] using h.bound j x) ht'.le).2
    rw [Real.norm_eq_abs] at hnorm
    exact (abs_add_le _ _).trans (add_le_add (hf.bound x) hnorm)
  · intro x y he hz
    simp only [Pi.add_apply, hf.symmetry x y he hz, tail, h.symmetry _ x y he hz]
  · intro x v s hx
    have hu : angular f (path x v s) v ≤ q * gram (path x v s) v := by
      rw [angular_line (hf.smooth _ hx)]
      exact hf.curvature x v s hx
    have hfull : angular (f + tail N H t) (path x v s) v ≤ (q+d*b) * gram (path x v s) v := by
      rw [angular_add (hf.smooth _ hx) (hg _ hx), add_mul]
      exact add_le_add hu (h.tail_second hA hs hb hd ht0 ht hx v)
    rw [angular_line (f := f + tail N H t) ((hf.smooth _ hx).add (hg _ hx))] at hfull
    exact hfull


/-- The remaining inputs are a bounded smooth prefix, the coefficient estimates,
and the analytic and vanishing-Taylor-coefficient statements for the moments. -/
theorem family_of_series {P : ℝ → Space → ℝ} {K : ℝ}
    (hP : ∀ t ∈ Set.Ioo 0 T, Shape (P t) M q)
    (h : AngularData N A H c d) (hA : ∀ j, 0 ≤ A j)
    (hs : Summable (weighted N T A)) (hb : (∑' j, weighted N T A j) ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hq : q + d*b < 1)
    (hm : ∀ θ : Space, ‖θ‖ = 1 → ∃ F : ℝ → ℂ,
      AnalyticOnNhd ℝ F (Set.Ioo (-T) T) ∧
        Set.EqOn F (moment (P + tail N H) K θ) (Set.Ioo 0 T) ∧
        ∀ j : ℕ, iteratedDeriv j F 0 = 0) :
    Family (P + tail N H) K T (M+c*b) (q+d*b) :=
  ⟨fun t ht => shape_of_tail (hP t ht) h hA hs hb hc hd hq ht.1.le ht.2, hm⟩

end StandingWave
end
