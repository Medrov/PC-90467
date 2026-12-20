import Mathlib

/-!
Comparison arguments for the formal time expansion. No condition below
assumes summability of the unknown sequence A. The construction of the
comparison sequences from the field equation is an external input.
-/
open Finset
noncomputable section
namespace StandingWave

/-- Finite adjoint estimate. The entries of B need not be nonnegative
once the two pointwise inequalities are established. -/
theorem adjoint_weight {ι : Type*} [Fintype ι] {X f w c : ι → ℝ} {B : ι → ι → ℝ}
    (hX : ∀ i, 0 ≤ X i) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∀ i, X i ≤ f i + ∑ j, B j i * X j)
    (h2 : ∀ i, c i + ∑ j, B i j * w j ≤ w i) :
    ∑ i, c i * X i ≤ ∑ i, w i * f i := by
  have hu : ∑ i, w i * X i ≤ (∑ i, w i * f i) + ∑ i, ∑ j, w i * (B j i * X j) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h1 i) (hw i)
  have hl : (∑ i, c i * X i) + ∑ i, ∑ j, B i j * w j * X i ≤ ∑ i, w i * X i := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← sum_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (h2 i) (hX i)
  have he : (∑ i, ∑ j, w i * (B j i * X j)) = ∑ i, ∑ j, B i j * w j * X i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he] at hu
  exact le_of_add_le_add_right (hl.trans hu)

variable {N : ℕ} {A : ℕ → ℝ} {T b u p : ℝ}

/-- The tail index j stands for time order N+1+j. In the application,
A j is that order times the c-norm of the corresponding log-radius coefficient. -/
def weighted (N : ℕ) (T : ℝ) (A : ℕ → ℝ) (j : ℕ) : ℝ :=
  A j * T^(N+1+j)

/-- A polynomial majorizing the first m unknown coefficients which spends its
remaining budget at index m. -/
theorem pad {m : ℕ} (hT : 0 < T) (hA : ∀ j, 0 ≤ A j)
    (h : ∑ j ∈ range m, weighted N T A j ≤ b) :
    ∃ Y : ℕ → ℝ, (∀ j, 0 ≤ Y j) ∧ (∀ j < m, A j ≤ Y j) ∧
      (∀ j > m, Y j = 0) ∧ ∑ j ∈ range (m+1), weighted N T Y j = b := by
  let L := ∑ j ∈ range m, weighted N T A j
  let Y := fun j => if j < m then A j else if j = m then (b - L) / T^(N+1+m) else 0
  refine ⟨Y, ?_, ?_, ?_, ?_⟩
  · intro j
    have hu : 0 ≤ b - L := sub_nonneg.mpr h
    unfold Y
    split_ifs
    · exact hA _
    · positivity
    · exact le_rfl
  · intro j hj
    simp [Y, hj]
  · intro j hj
    simp [Y, hj.not_gt, hj.ne']
  · have he : ∑ j ∈ range m, weighted N T Y j = L := by
      exact sum_congr rfl fun j hj => by simp [weighted, Y, mem_range.mp hj]
    rw [sum_range_succ, he]
    simp only [weighted, Y, lt_self_iff_false, ↓reduceIte]
    rw [div_mul_cancel₀ _ (by positivity)]
    ring

/-- For each polynomial input Y, the velocity comparison V controls the
output one order further. The constants u,p bound its full value from above
and the value of its prefix of length N from below. -/
def VelocityComparison (N : ℕ) (A : ℕ → ℝ) (T b u p : ℝ) : Prop :=
  ∀ (m : ℕ) (Y : ℕ → ℝ), (∀ j, 0 ≤ Y j) → (∀ j < m, A j ≤ Y j) →
    (∀ j > m, Y j = 0) → (∑ j ∈ range (m+1), weighted N T Y j = b) →
      ∃ V : ℕ → ℝ, (∀ j, 0 ≤ V j) ∧ (∀ j ≤ m, A j ≤ V (N+j)) ∧
        Summable (fun k => V k * T^k) ∧ (∑' k, V k * T^k) ≤ u ∧
        p ≤ ∑ k ∈ range N, V k * T^k

/-- The induction at finite orders, prior to any use of an infinite sum of A. -/
theorem partial_bound (hT : 0 < T) (hb : 0 ≤ b) (hA : ∀ j, 0 ≤ A j)
    (hc : VelocityComparison N A T b u p) (hclose : T * (u-p) ≤ b) (m : ℕ) :
    ∑ j ∈ range m, weighted N T A j ≤ b := by
  induction m with
  | zero => simpa using hb
  | succ m ih =>
    obtain ⟨Y,hY,hY',hY'',hYb⟩ := pad hT hA ih
    obtain ⟨V,hV,hAV,hVs,hu,hp⟩ := hc m Y hY hY' hY'' hYb
    have hpart := (hVs.sum_le_tsum (range (N + (m+1))) fun k _ =>
      mul_nonneg (hV k) (pow_nonneg hT.le _)).trans hu
    rw [sum_range_add] at hpart
    have htail : ∑ j ∈ range (m+1), V (N+j) * T^(N+j) ≤ u-p := by linarith
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left htail hT.le).trans hclose)
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    unfold weighted
    rw [show N+1+j = N+j+1 by omega, pow_succ]
    have hcomp := mul_le_mul_of_nonneg_right (hAV j (Nat.le_of_lt_succ (mem_range.mp hj)))
      (pow_nonneg hT.le (N+j+1))
    rw [pow_succ] at hcomp
    exact hcomp.trans_eq (by ring)

/-- Convergence and the tail budget follow from the finite induction. -/
theorem tail_bound (hT : 0 < T) (hb : 0 ≤ b) (hA : ∀ j, 0 ≤ A j)
    (hc : VelocityComparison N A T b u p) (hclose : T * (u-p) ≤ b) :
    Summable (weighted N T A) ∧ (∑' j, weighted N T A j) ≤ b := by
  have hm := partial_bound hT hb hA hc hclose
  have hs := summable_of_sum_range_le (fun j => mul_nonneg (hA j) (pow_nonneg hT.le _)) hm
  exact ⟨hs, hs.tsum_le_of_sum_range_le hm⟩

end StandingWave
end
