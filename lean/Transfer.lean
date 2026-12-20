import Majorant

/-!
Passage from a weighted scalar tail estimate to convergence for values and
derivatives. The coefficient bounds are hypotheses on the angular basis.
-/
open Set
noncomputable section
namespace StandingWave

variable {N : ℕ} {A : ℕ → ℝ} {T b c : ℝ} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℕ → E}

/-- Norm of a tail on the full real interval |t| ≤ T. The constant c can
encode the conversion from the velocity norm to the desired spatial norm. -/
theorem norm_transfer [CompleteSpace E] (hc : 0 ≤ c) (hs : Summable (weighted N T A))
    (hb : (∑' j, weighted N T A j) ≤ b)
    (hv : ∀ j, ‖v j‖ ≤ c * A j) {t : ℝ} (ht : |t| ≤ T) :
    Summable (fun j => t^(N+1+j) • v j) ∧ ‖∑' j, t^(N+1+j) • v j‖ ≤ c * b := by
  have hm (j : ℕ) : ‖t^(N+1+j) • v j‖ ≤ c * weighted N T A j := by
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    have hT := (abs_nonneg t).trans ht
    calc |t| ^ (N+1+j) * ‖v j‖
      _ ≤ T^(N+1+j) * (c * A j) := mul_le_mul
        (pow_le_pow_left₀ (abs_nonneg _) ht _) (hv j) (norm_nonneg _) (by positivity)
      _ = c * weighted N T A j := by unfold weighted; ring
  have hv' := Summable.of_norm_bounded (hs.mul_left c) hm
  have hnorm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm (hs.mul_left c)
  refine ⟨hv', (norm_tsum_le_tsum_norm hnorm).trans ?_⟩
  have h := hnorm.tsum_le_tsum hm (hs.mul_left c)
  rw [hs.tsum_mul_left] at h
  exact h.trans (mul_le_mul_of_nonneg_left hb hc)

/-- Polynomial losses in time order, e.g. from any fixed number of rotation
derivatives, preserve absolute convergence inside the disk. -/
theorem derivative_transfer (hc : 0 ≤ c) (hs : Summable (weighted N T A))
    (hA : ∀ j, 0 ≤ A j) (k : ℕ)
    (hv : ∀ j, ‖v j‖ ≤ c * ((N+1+j : ℕ) : ℝ)^k * A j)
    {t : ℝ} (ht : |t| < T) :
    Summable fun j => ‖t^(N+1+j) • v j‖ := by
  let r := |t| / T
  have hT := (abs_nonneg t).trans_lt ht
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (by unfold r; positivity)]
    exact (div_lt_one hT).mpr ht
  have hgeo := summable_pow_mul_geometric_of_norm_lt_one k hr
  have hsum : Summable fun j : ℕ => ((N+1+j : ℕ) : ℝ)^k * r^(N+1+j) := by
    simpa only [add_comm _ (N+1)] using (summable_nat_add_iff (N+1)).mpr hgeo
  let S := ∑' j, weighted N T A j
  have hh (j : ℕ) : weighted N T A j ≤ S := hs.le_tsum j
    (fun i _ => mul_nonneg (hA i) (pow_nonneg hT.le _))
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hsum.mul_left (c*S))
  intro j
  let m := N+1+j
  rw [norm_smul, norm_pow, Real.norm_eq_abs]
  calc
    _ ≤ |t|^m * (c * (m:ℝ)^k * A j) := mul_le_mul_of_nonneg_left (hv j) (by positivity)
    _ = c * weighted N T A j * ((m:ℝ)^k * r^m) := by
      unfold weighted r
      change _ = c * (A j * T^m) * ((m:ℝ)^k * (|t| / T)^m)
      rw [div_pow]
      field_simp
    _ ≤ c * S * ((m:ℝ)^k * r^m) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hh j) hc) (by unfold r; positivity)

end StandingWave
end
