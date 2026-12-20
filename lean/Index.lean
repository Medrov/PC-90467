import Geometry

open Set MeasureTheory Real Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise

noncomputable section
namespace StandingWave

/-- The standing-wave Fourier integrand in the statement of PC-90467. -/
def wave (n : ℝ) (θ x : Space) : ℂ :=
  (Real.cos (x 2) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (⟪θ,x⟫ : ℂ))

/-- The stated feasibility condition, including existence of all integrals. -/
def Feasible (n : ℝ) : Prop :=
  1 < n ∧ ∃ D : Set Space, Admissible D ∧
    ∀ θ : Space, ‖θ‖ = 1 → IntegrableOn (wave n θ) D volume ∧
      (∫ x in D, wave n θ x) = 0

def nStar : ℝ := sInf {n | Feasible n}

/-- Unit-scale integral before the dilation by √t. -/
def moment (h : ℝ → Space → ℝ) (K : ℝ) (θ : Space) (t : ℝ) : ℂ :=
  ∫ x in body (h t) 1, (Real.cos (√t * x 2) : ℂ) *
    Complex.exp (-Complex.I * (K : ℂ) * (⟪θ,x⟫ : ℂ))

/-- The hypotheses on the log-radius family coming from the analytic construction.
We use an extension for negative t because √t in the physical integral is real.
Vanishing Taylor coefficients are stated as vanishing derivatives of every order. -/
structure Family (h : ℝ → Space → ℝ) (K T M q : ℝ) : Prop where
  shape : ∀ t ∈ Ioo (0:ℝ) T, Shape (h t) M q
  moments : ∀ θ : Space, ‖θ‖ = 1 → ∃ F : ℝ → ℂ,
    AnalyticOnNhd ℝ F (Ioo (-T) T) ∧ EqOn F (moment h K θ) (Ioo 0 T) ∧
      ∀ j : ℕ, iteratedDeriv j F 0 = 0

variable {h : ℝ → Space → ℝ} {M q K T t b n : ℝ}

theorem Family.moment_zero (hs : Family h K T M q) (ht : t ∈ Ioo 0 T)
    (θ : Space) (hθ : ‖θ‖ = 1) : moment h K θ t = 0 := by
  obtain ⟨F, hF, he, hj⟩ := hs.moments θ hθ
  have ht0 : 0 < T := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Ioo (-T) T := ⟨neg_neg_of_pos ht0,ht0⟩
  have horder : analyticOrderAt F 0 = ⊤ := by
    by_contra ht'
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp ht'
    exact ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hF 0 h0)).mp hm.symm).2 (hj m)
  have heq : F =ᶠ[𝓝 0] 0 := analyticOrderAt_eq_top.mp horder
  rw [← he ht]
  exact hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo h0 heq
    (show t ∈ Ioo (-T) T from ⟨h0.1.trans ht.1,ht.2⟩)

theorem dilate_body {f : Space → ℝ} (hs : Shape f M q) (ht : 0 < t) :
    √t • body f 1 = body f t := by
  have hpos := Real.sqrt_pos.mpr ht
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne']
  change gauge f ((√t)⁻¹ • x) < 1 ↔ gauge f x < t
  rw [hs.scale_gauge x _ (inv_pos.mpr hpos),inv_pow,Real.sq_sqrt ht.le,
    inv_mul_lt_iff₀ ht, mul_one]

theorem wave_integrable (D : Set Space) (hD : Admissible D) (n : ℝ) (θ : Space) :
    IntegrableOn (wave n θ) D volume := by
  have hf : Continuous (wave n θ) := by
    unfold wave
    fun_prop
  exact (hf.continuousOn.integrableOn_compact hD.bounded.isCompact_closure).mono_set
    subset_closure

theorem Family.wave_zero (hs : Family h K T M q)
    (ht : t ∈ Ioo 0 T) (hk : n * √t = K)
    (θ : Space) (hθ : ‖θ‖ = 1) :
    (∫ x in body (h t) t, wave n θ x) = 0 := by
  have he : (∫ x in body (h t) 1, wave n θ (√t • x)) = 0 := by
    rw [← hs.moment_zero ht θ hθ]
    unfold moment
    apply setIntegral_congr_fun (isOpen_lt
      (hs.shape _ ht).gauge_continuous continuous_const).measurableSet
    intro x _
    simp only [wave, PiLp.smul_apply, smul_eq_mul, real_inner_smul_right,
      Complex.ofReal_mul, ← hk]
    ring_nf
  rw [Measure.setIntegral_comp_smul volume _ _ (Real.sqrt_pos.mpr ht.1).ne',
      dilate_body (hs.shape _ ht) ht.1] at he
  exact (smul_eq_zero.mp he).resolve_left (by have := ht.1; positivity)

theorem Family.feasible_at (hs : Family h K T M q) (hn : 1 < n)
    (ht : t ∈ Ioo 0 T) (hk : n * √t = K) (hr : √t * exp M < π / 2) :
    Feasible n := by
  have hD := (hs.shape _ ht).admissible ht.1 hr
  exact ⟨hn, body (h t) t, hD, fun θ hθ =>
    ⟨wave_integrable _ hD n θ, hs.wave_zero ht hk θ hθ⟩⟩

theorem Family.feasible_above (hs : Family h K T M q) (hn : 1 < n)
    (hK : 0 < K) (hstep : K^2 < T*n^2) (hR : √T * exp M < π / 2) :
    Feasible n := by
  have hn0 := zero_lt_one.trans hn
  have hp : 0 < K^2/n^2 := by positivity
  have hu : K^2/n^2 < T := (div_lt_iff₀ (by positivity : 0 < n^2)).mpr hstep
  refine hs.feasible_at hn ⟨hp,hu⟩ ?_ ?_
  · rw [Real.sqrt_div (sq_nonneg K),Real.sqrt_sq hK.le,Real.sqrt_sq hn0.le]
    field_simp
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt hu.le) (exp_pos _).le) hR

theorem radius_small (hT : T ≤ 1) (hM : M ≤ 1/5) : √T * exp M < π / 2 := by
  have he : exp M ≤ 5/4 := by
    refine le_trans (exp_le_exp.mpr hM) ?_
    have ht := exp_bound_div_one_sub_of_interval
      (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num)
    norm_num at ht
    exact ht
  have hr : √T ≤ 1 := by simpa using Real.sqrt_le_sqrt hT
  calc √T * exp M ≤ 1 * exp M := mul_le_mul_of_nonneg_right hr (exp_pos _).le
    _ < π/2 := by linarith [Real.pi_gt_three]

theorem nStar_le {a : ℝ} (ha : Feasible a) : nStar ≤ a :=
  csInf_le (s := {n | Feasible n}) ⟨1, fun _ hn => hn.1.le⟩ ha

/-- Sufficient conditions for feasibility at every index ≥ b and the infimum
upper bound. The analytic input is isolated in Family. -/
theorem index_bound (hs : Family h K T M q)
    (hb : 1 < b) (hK : 0 < K) (hstep : K^2 < T*b^2)
    (hT : T ≤ 1) (hM : M ≤ 1/5) :
    (∀ n : ℝ, b ≤ n → Feasible n) ∧ nStar ≤ b := by
  have hT0 : 0 < T := pos_of_mul_pos_left (lt_of_le_of_lt (sq_nonneg _) hstep) (sq_nonneg b)
  have hf (n : ℝ) (hn : b ≤ n) : Feasible n :=
    hs.feasible_above (hb.trans_le hn) hK
      (lt_of_lt_of_le hstep (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith : 0 ≤ b) hn 2) hT0.le)) (radius_small hT hM)
  exact ⟨hf, nStar_le (hf b le_rfl)⟩

end StandingWave
end
