import Mathlib

/-!
The terminal charge reaches arbitrarily high angular degrees. Here k
is half the angular degree, and L k = (2k)(2k+1). The shift z represents
twice the angular eigenvalue of any companion field mode.
-/
open Real Finset
noncomputable section
namespace StandingWave.HighModes

def L (k : ℝ) : ℝ := 2*k*(2*k+1)

theorem shifted {k z : ℝ} (hk : 81 ≤ k) (hz : 0 ≤ z) :
    √(L k + z) / k ≤ √(L 81 + z) / 81 := by
  have hp : 0 < k := by linarith
  have hL : 0 ≤ L k := by unfold L; positivity
  have hL' : 0 ≤ L 81 := by norm_num [L]
  have hs : (√(L k + z) / k)^2 ≤ (√(L 81 + z) / 81)^2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
    unfold L
    have hc : 0 ≤ (k-81)*(162*k+z*(k+81)) :=
      mul_nonneg (by linarith) (by positivity)
    linarith only [hc]
  exact le_of_sq_le_sq hs (by positivity)

theorem tail_charge {ι : Type*} [Fintype ι] {k a b c : ℝ}
    (hk : 81 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {p z : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hz : ∀ i, 0 ≤ z i) :
    ((∑ i, p i * √(L k + z i)) + a / √(L k) + b + c*√(L k)) / k ≤
      ((∑ i, p i * √(L 81 + z i)) + a / √(L 81) + b + c*√(L 81)) / 81 := by
  have hpos : (0:ℝ) < k := by linarith
  have hL : L 81 ≤ L k := by unfold L; nlinarith
  have hl : 0 < L 81 := by norm_num [L]
  simp only [add_div, Finset.sum_div]
  refine add_le_add (add_le_add (add_le_add (sum_le_sum ?_) ?_) ?_) ?_
  · intro i _
    rw [mul_div_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (shifted hk (hz i)) (hp i)
  · have h1 := div_le_div_of_nonneg_left ha (Real.sqrt_pos.mpr hl) (Real.sqrt_le_sqrt hL)
    refine (div_le_div_of_nonneg_right h1 hpos.le).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hk
  · exact div_le_div_of_nonneg_left hb (by norm_num) hk
  · rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using shifted hk (le_refl (0:ℝ))) hc

theorem stable_bucket {k l : ℕ} (hk : 81 ≤ k) (hl : l ≤ 23) :
    min 40 (k-l) = 40 ∧ max 81 k = k := by omega

#print axioms tail_charge
end StandingWave.HighModes
end
