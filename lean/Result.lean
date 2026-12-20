import Dot
import Root
import Series
import Split

/-!
For PC-90467. The proof in this module is conditional on the explicit analytic
data below. No numerical conclusions are taken from the proposed infimum.
The two tables are the transfer budgets and the contributions of shape modes.
-/
open Set Real Finset
noncomputable section
namespace StandingWave
open Numeric

abbrev T0 : ℝ := 3/4
abbrev b0 : ℝ := 9/10000
/-- These hypotheses are proved in the mathematical text and by outward
interval bounds. Establishing them in Lean still requires the analytic
construction of the fields and their coefficient estimates. -/
structure AnalyticInput (K : ℝ) (P : ℝ → Space → ℝ) (H : ℕ → Space → ℝ)
    (A V : ℕ → ℝ) : Prop where
  shapePrefix : ∀ t ∈ Ioo (0:ℝ) T0, Shape (P t) 0.105 0.620
  coefficients : AngularData 80 A H (1/162) (2+1/162)
  nonneg : ∀ j, 0 ≤ A j
  majorant : ∀ j, 0 ≤ V j
  vsum : Summable (fun k => V k * T0^k)
  vmax : (∑' k, V k * T0^k) ≤ (upperV:ℝ) / scale
  vmin : (lowerP:ℝ) / scale ≤ ∑ k ∈ range 80, V k * T0^k
  fields : TableRows 80 A T0 b0 V
  moments : ∀ θ : Space, ‖θ‖ = 1 → ∃ F : ℝ → ℂ,
    AnalyticOnNhd ℝ F (Ioo (-T0) T0) ∧ EqOn F (moment (P + tail 80 H) K θ) (Ioo 0 T0) ∧
    ∀ j : ℕ, iteratedDeriv j F 0 = 0

variable {K : ℝ} {P : ℝ → Space → ℝ} {H : ℕ → Space → ℝ} {A V : ℕ → ℝ}

theorem verified_tail (h : AnalyticInput K P H A V) :
    Summable (weighted 80 T0 A) ∧ (∑' j, weighted 80 T0 A j) ≤ b0 :=
  split_tail_bound (by norm_num [T0]) (by norm_num [b0]) h.nonneg h.majorant h.vsum
    h.vmax h.vmin (table_split h.fields) budget

theorem verified_family (h : AnalyticInput K P H A V) :
    Family (P + tail 80 H) K T0 (0.105+1/162*b0) (0.620+(2+1/162)*b0) :=
  family_of_series h.shapePrefix h.coefficients h.nonneg
    (verified_tail h).1 (verified_tail h).2 (by norm_num) (by norm_num)
    (by norm_num [b0]) h.moments

theorem threshold (hK : π < K) (hK' : K < 2*π) (he : sin K = K * cos K) :
    1 < 2*K/√3 ∧ 2*K/√3 < 5.188543 := by
  obtain ⟨h1,h2,_⟩ := root_bounds hK hK' he
  have hp : (0:ℝ) < √3 := by positivity
  have hl : (1.7320508:ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hu : √3 < (2:ℝ) := by norm_num [Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)]
  exact ⟨(lt_div_iff₀ hp).mpr (by linarith), (div_lt_iff₀ hp).mpr (by linarith)⟩

/-- Both conclusions are conditional. In particular the assumptions do
not require any feasible index, or the value of the infimum. -/
theorem pc90467 (hK : π < K) (hK' : K < 2*π) (he : sin K = K * cos K)
    (h : AnalyticInput K P H A V) :
    (∀ n : ℝ, 2*K/√3 < n → Feasible n) ∧ nStar ≤ 2*K/√3 ∧
    (∀ n : ℝ, 5.188543 ≤ n → Feasible n) ∧ nStar < 5.188543 ∧ Feasible 6.87 := by
  obtain ⟨ht,hl⟩ := threshold hK hK' he
  have hf (n : ℝ) (hn : 2*K/√3 < n) : Feasible n := by
    refine (verified_family h).feasible_above (ht.trans hn) (Real.pi_pos.trans hK) ?_
      (radius_small (by norm_num [T0]) (by norm_num [b0]))
    have hh := pow_lt_pow_left₀ hn (by linarith : 0 ≤ 2*K/√3) (by decide : (2:ℕ) ≠ 0)
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hh
    unfold T0
    nlinarith
  have hu : nStar ≤ 2*K/√3 := by
    by_contra! hgt
    obtain ⟨n,h1,h2⟩ := exists_between hgt
    exact h2.not_ge (nStar_le (hf n h1))
  exact ⟨hf,hu,fun n hn => hf n (hl.trans_le hn),hu.trans_lt hl,
    hf _ (hl.trans (by norm_num))⟩

#print axioms exists_root
#print axioms verified_tail
#print axioms pc90467
end StandingWave
end
