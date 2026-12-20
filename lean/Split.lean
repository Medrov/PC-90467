import Majorant

/-!
The split comparison separates the velocity of the prescribed prefix
from the perturbation due to the unknown log-radius coefficients.
The perturbation only requires estimates on finite sections.
-/

open Finset
noncomputable section
namespace StandingWave

variable {N : ℕ} {A V : ℕ → ℝ} {T b u p r e F : ℝ}

/-- The polynomial supplied to the comparison at each induction step. -/
def Padded (N : ℕ) (A : ℕ → ℝ) (T b : ℝ) (m : ℕ) (Y : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ Y j) ∧ (∀ j < m, A j ≤ Y j) ∧ (∀ j > m, Y j = 0) ∧
    ∑ j ∈ range (m+1), weighted N T Y j = b

/-- A fixed comparison V and a budget r for the velocity perturbation. -/
def SplitComparison (N : ℕ) (A : ℕ → ℝ) (T b : ℝ) (V : ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ (m : ℕ) (Y : ℕ → ℝ), Padded N A T b m Y →
    (∑ j ∈ range (m+1), A j * T^(N+j)) ≤
      (∑ j ∈ range (m+1), V (N+j) * T^(N+j)) + r

/-- X,f are finite vectors of time-weighted norms of the field perturbation
and its direct forcing, respectively. Their entries may depend on the input
polynomial. The transfer matrix B and the test weights c,w are fixed. -/
theorem split_of_adjoint {ι : Type*} [Fintype ι] {w c : ι → ℝ} {B : ι → ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hB : ∀ i, c i + ∑ j, B i j * w j ≤ w i)
    (he : 0 ≤ e)
    (hfield : ∀ (m : ℕ) (Y : ℕ → ℝ), Padded N A T b m Y →
      ∃ X f : ι → ℝ, (∀ i, 0 ≤ X i) ∧ (∀ i, X i ≤ f i + ∑ j, B j i * X j) ∧
        (∑ i, w i * f i) ≤ F ∧
        (∑ j ∈ range (m+1), A j * T^(N+j)) ≤
          (∑ j ∈ range (m+1), V (N+j) * T^(N+j)) + (r + e * ∑ i, c i * X i)) :
    SplitComparison N A T b V (r + e * F) := by
  intro m Y hY
  obtain ⟨X,f,hX,hf,hF,hvel⟩ := hfield m Y hY
  exact hvel.trans (add_le_add_right (add_le_add_right
    (mul_le_mul_of_nonneg_left ((adjoint_weight hX hw hf hB).trans hF) he) _) _)

/-- Finite induction in the split comparison. -/
theorem split_partial_bound (hT : 0 < T) (hb : 0 ≤ b) (hA : ∀ j, 0 ≤ A j)
    (hV : ∀ k, 0 ≤ V k) (hVs : Summable (fun k => V k * T^k))
    (hu : (∑' k, V k * T^k) ≤ u) (hp : p ≤ ∑ k ∈ range N, V k * T^k)
    (hc : SplitComparison N A T b V r) (hclose : T * ((u-p)+r) ≤ b) (m : ℕ) :
    ∑ j ∈ range m, weighted N T A j ≤ b := by
  induction m with
  | zero => simpa using hb
  | succ m ih =>
    obtain ⟨Y,hY⟩ := pad hT hA ih
    have hpart := (hVs.sum_le_tsum (range (N + (m+1))) fun k _ =>
      mul_nonneg (hV k) (pow_nonneg hT.le _)).trans hu
    rw [sum_range_add] at hpart
    have htail : ∑ j ∈ range (m+1), V (N+j) * T^(N+j) ≤ u-p := by linarith
    have hvel := (hc m Y hY).trans (add_le_add_left htail r)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hvel hT.le).trans hclose)
    rw [mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro j _
    unfold weighted
    rw [show N+1+j = N+j+1 by omega, pow_succ]
    ring

/-- A finite-section perturbation argument suffices for convergence of the
unknown tail. Only the fixed comparison V needs a sum as a hypothesis. -/
theorem split_tail_bound (hT : 0 < T) (hb : 0 ≤ b) (hA : ∀ j, 0 ≤ A j)
    (hV : ∀ k, 0 ≤ V k) (hVs : Summable (fun k => V k * T^k))
    (hu : (∑' k, V k * T^k) ≤ u) (hp : p ≤ ∑ k ∈ range N, V k * T^k)
    (hc : SplitComparison N A T b V r) (hclose : T * ((u-p)+r) ≤ b) :
    Summable (weighted N T A) ∧ (∑' j, weighted N T A j) ≤ b := by
  have hm := split_partial_bound hT hb hA hV hVs hu hp hc hclose
  have hs := summable_of_sum_range_le (fun j => mul_nonneg (hA j) (pow_nonneg hT.le _)) hm
  exact ⟨hs, hs.tsum_le_of_sum_range_le hm⟩

end StandingWave
end
