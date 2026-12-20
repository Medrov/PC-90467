import Mathlib

open Set Real

noncomputable section
namespace StandingWave

private theorem from_deriv {f : ℝ → ℝ} (h : Differentiable ℝ f)
    (h0 : f 0 = 0) (hd : ∀ x : ℝ, 0 < x → 0 ≤ deriv f x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    h.continuous.continuousOn h.differentiableOn (by simpa only [interior_Ici,mem_Ioi] using hd)
  exact h0.ge.trans (hm (by simp) (mem_Ici.mpr hx) hx)

private theorem cos_le_four {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x^2/2 + x^4/24 := by
  apply sub_nonneg.mp
  refine from_deriv (f := fun z => 1 - z^2/2 + z^4/24 - cos z) (by fun_prop) (by norm_num) ?_ hx
  intro z hz
  rw [deriv_fun_sub (by fun_prop) (by fun_prop), deriv_fun_add (by fun_prop) (by fun_prop),
    deriv_fun_sub (by fun_prop) (by fun_prop)]
  simp only [deriv_const, deriv_div_const, deriv_pow_field, Real.deriv_cos]
  norm_num
  linarith [sin_ge_sub_cube hz.le]

private theorem sin_le_five {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x^3/6 + x^5/120 := by
  apply sub_nonneg.mp
  refine from_deriv (f := fun z => z - z^3/6 + z^5/120 - sin z) (by fun_prop) (by norm_num) ?_ hx
  intro z hz
  rw [deriv_fun_sub (by fun_prop) (by fun_prop), deriv_fun_add (by fun_prop) (by fun_prop),
    deriv_fun_sub (by fun_prop) (by fun_prop)]
  simp only [deriv_id'', deriv_div_const, deriv_pow_field, Real.deriv_sin]
  norm_num
  linarith [cos_le_four hz.le]

private theorem cos_ge_six {x : ℝ} (hx : 0 ≤ x) :
    1 - x^2/2 + x^4/24 - x^6/720 ≤ cos x := by
  apply sub_nonneg.mp
  refine from_deriv (f := fun z => cos z - (1 - z^2/2 + z^4/24 - z^6/720))
    (by fun_prop) (by norm_num) ?_ hx
  intro z hz
  rw [deriv_fun_sub (by fun_prop) (by fun_prop), deriv_fun_sub (by fun_prop) (by fun_prop),
    deriv_fun_add (by fun_prop) (by fun_prop), deriv_fun_sub (by fun_prop) (by fun_prop)]
  simp only [deriv_const, deriv_div_const, deriv_pow_field, Real.deriv_cos]
  norm_num
  linarith [sin_le_five hz.le]

/-- Numerator of the unperturbed spherical Fourier transform. -/
def rootFn (x : ℝ) : ℝ := sin x - x * cos x

private theorem shifted_root (x : ℝ) :
    rootFn (3*π/2 - x) = (3*π/2 - x) * sin x - cos x := by
  unfold rootFn
  rw [show 3*π/2 - x = (π/2-x)+π by ring, sin_add_pi, cos_add_pi,
    sin_pi_div_two_sub, cos_pi_div_two_sub]
  ring

theorem exists_root :
    ∃ K : ℝ, 4.4934 < K ∧ K < 4.49341 ∧ sin K = K * cos K ∧ K^2 < 20.2 := by
  let a := 3*π/2 - 0.218987
  let b := 3*π/2 - 0.2189792
  have ha : 4.4934 < a := by unfold a; linarith [pi_gt_d20]
  have hb : b < 4.49341 := by unfold b; linarith [pi_lt_d20]
  have hab : a ≤ b := by unfold a b; linarith
  have hfa : 0 < rootFn a := by
    unfold a
    rw [shifted_root]
    have h := mul_le_mul_of_nonneg_left (sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 0.218987))
      (show 0 ≤ 3*π/2 - 0.218987 by unfold a at ha; linarith)
    linarith [pi_gt_d20,cos_le_four (by norm_num : (0:ℝ) ≤ 0.218987)]
  have hfb : rootFn b < 0 := by
    unfold b
    rw [shifted_root]
    have h := mul_le_mul_of_nonneg_left (sin_le_five (by norm_num : (0:ℝ) ≤ 0.2189792))
      (show 0 ≤ 3*π/2 - 0.2189792 by linarith [pi_gt_d20])
    linarith [pi_lt_d20,cos_ge_six (by norm_num : (0:ℝ) ≤ 0.2189792)]
  have hc : Continuous rootFn := by unfold rootFn; fun_prop
  obtain ⟨K,hK,he⟩ := intermediate_value_Ioo' hab hc.continuousOn ⟨hfb,hfa⟩
  have lo := ha.trans hK.1
  have hi := hK.2.trans hb
  refine ⟨K,lo,hi,sub_eq_zero.mp he,?_⟩
  nlinarith

theorem root_deriv (x : ℝ) : deriv rootFn x = x * sin x := by
  unfold rootFn
  rw [deriv_fun_sub (by fun_prop) (by fun_prop), deriv_fun_mul (by fun_prop) (by fun_prop),
    deriv_id'',Real.deriv_cos,Real.deriv_sin]
  ring

private theorem root_anti : StrictAntiOn rootFn (Icc π (2*π)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold rootFn; fun_prop)
  rw [interior_Icc]
  intro x hx
  obtain ⟨hl,hu⟩ := hx
  rw [root_deriv]
  apply mul_neg_of_pos_of_neg (pi_pos.trans hl)
  have he := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl) (show x-π < π by linarith)
  rw [sin_sub_pi] at he
  exact neg_pos.mp he

/-- This enclosure singles out the first positive root. -/
theorem first_root {K : ℝ} (hK : π < K) (hK' : K < 2*π) (he : sin K = K * cos K)
    {x : ℝ} (hx : 0 < x) (h : x < K) : 0 < rootFn x := by
  by_cases hx' : x ≤ π
  · have hm : StrictMonoOn rootFn (Icc 0 π) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold rootFn; fun_prop)
      rw [interior_Icc]
      intro z hz
      rw [root_deriv]
      exact mul_pos hz.1 (sin_pos_of_pos_of_lt_pi hz.1 hz.2)
    simpa [rootFn] using hm ⟨le_rfl,pi_pos.le⟩ ⟨hx.le,hx'⟩ hx
  · have hm := root_anti ⟨(lt_of_not_ge hx').le,(h.trans hK').le⟩ ⟨hK.le,hK'.le⟩ h
    exact (show rootFn K = 0 from sub_eq_zero.mpr he) ▸ hm

theorem root_bounds {K : ℝ} (hK : π < K) (hK' : K < 2*π) (he : sin K = K * cos K) :
    4.4934 < K ∧ K < 4.49341 ∧ K^2 < 20.2 := by
  obtain ⟨x,hl,hu,hx,hs⟩ := exists_root
  have he' : rootFn x = rootFn K :=
    (sub_eq_zero.mpr hx).trans (sub_eq_zero.mpr he).symm
  have h : x = K := root_anti.injOn ⟨by linarith [pi_lt_d20],by linarith [pi_gt_d20]⟩
    ⟨hK.le,hK'.le⟩ he'
  exact h ▸ ⟨hl,hu,hs⟩

end StandingWave
end
