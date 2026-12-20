import Arithmetic
import Split

/-!
The integer list certificates imply the real finite-dimensional adjoint
and perturbation estimates with the actual coefficients of the rounded tables.
-/

open Finset
noncomputable section
namespace StandingWave.Numeric

theorem dot_real {n : ℕ} {a b : List ℕ} (ha : a.length = n) (hb : b.length = n) :
    (dot a b : ℝ) = ∑ i : Fin n, (a.getD i.val 0 : ℝ) * (b.getD i.val 0 : ℝ) := by
  induction n generalizing a b with
  | zero =>
    simp only [List.length_eq_zero_iff] at ha hb
    simp [ha, hb, dot]
  | succ n ih =>
    cases a with
    | nil => simp at ha
    | cons x a =>
      cases b with
      | nil => simp at hb
      | cons y b =>
        simp only [List.length_cons, Nat.succ.injEq] at ha hb
        rw [Fin.sum_univ_succ]
        simp only [dot, Nat.cast_add, Nat.cast_mul, Fin.val_zero, List.getD_cons_zero,
          Fin.val_succ, List.getD_cons_succ, ih ha hb]

abbrev Row := ℕ × List ℕ
def rowBase (r : Row) : ℝ := r.1 / (scale:ℝ)
def rowEntry (r : Row) (j : Fin 41) : ℝ := r.2.getD j.val 0 / (scale:ℝ)
def rowWeight (j : Fin 41) : ℝ := weights.getD j.val 0 / (scale:ℝ)
def rowDot (r : Row) : ℝ := ∑ j, rowEntry r j * rowWeight j

def traceAt (i : Fin 41) : Row := traceRows[i.val]'(lengths.2.1.symm ▸ i.isLt)
def chargeAt (k : Fin 82) : Row := chargeRows[k.val]'(lengths.2.2.symm ▸ k.isLt)

theorem rowWeight_nonneg (i : Fin 41) : 0 ≤ rowWeight i := by
  unfold rowWeight
  positivity

theorem rowValue_eq (r : Row) (hr : r.2.length = 41) :
    rowValue r = rowBase r + rowDot r := by
  have hs : (0:ℝ) < scale := by norm_num [scale]
  unfold rowValue rowBase rowDot rowEntry rowWeight cost
  rw [Nat.cast_add,Nat.cast_mul,dot_real hr lengths.1,add_div,Finset.sum_div]
  congr 1
  · field_simp
  · exact sum_congr rfl fun i _ => by ring

theorem trace_bound (i : Fin 41) : rowBase (traceAt i) + rowDot (traceAt i) < rowWeight i := by
  have hi : i.val < weights.length := by rw [lengths.1]; exact i.isLt
  have hm : (traceAt i, weights.getD i.val 0) ∈ traceChecks := by
    have hj : i.val < traceChecks.length := by
      rw [traceChecks,List.length_zip,lengths.1,lengths.2.1,min_self]
      exact i.isLt
    unfold traceChecks at hj
    have h := List.getElem_mem hj
    unfold traceChecks
    rw [List.getElem_zip] at h
    rw [List.getD_eq_getElem _ _ hi]
    exact h
  have hl : (traceAt i).2.length = 41 :=
    eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp trace_all _ hm)).1
  rw [← rowValue_eq _ hl]
  exact trace_row hm

theorem charge_bound (k : Fin 82) : rowBase (chargeAt k) + rowDot (chargeAt k) < 13/10 := by
  have hm : chargeAt k ∈ chargeRows := List.getElem_mem _
  have hl : (chargeAt k).2.length = 41 :=
    eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp charge_all _ hm)).1
  rw [← rowValue_eq _ hl]
  exact charge_row hm

theorem table_adjoint {X f : Fin 41 → ℝ} (hX : ∀ i, 0 ≤ X i)
    (h : ∀ i, X i ≤ f i + ∑ j, rowEntry (traceAt j) i * X j) :
    ∑ i, rowBase (traceAt i) * X i ≤ ∑ i, rowWeight i * f i :=
  adjoint_weight hX rowWeight_nonneg h (fun i => (trace_bound i).le)

/-- The weighted aggregate form accounts for bucket shifts towards larger
weights, even when a componentwise estimate on each output is unavailable. -/
theorem table_transfer {X : Fin 41 → ℝ} {F : ℝ} (hX : ∀ i, 0 ≤ X i)
    (h : ∑ i, rowWeight i * X i ≤ F + ∑ i, rowDot (traceAt i) * X i) :
    ∑ i, rowBase (traceAt i) * X i ≤ F := by
  refine le_of_add_le_add_right (le_trans ?_ h)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (trace_bound i).le (hX i)

theorem table_charges {Y : Fin 82 → ℝ} {b : ℝ} (hY : ∀ k, 0 ≤ Y k)
    (hb : ∑ k, Y k ≤ b) :
    ∑ k, (rowBase (chargeAt k) + rowDot (chargeAt k)) * Y k ≤ 13/10 * b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 13/10))
  rw [mul_sum]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (charge_bound k).le (hY k)


/-- Finite-section perturbation inequality using the actual 41 transfer
and 82 charge rows. The unknowns X and Z may depend on the padded polynomial. -/
def TableRows (N : ℕ) (A : ℕ → ℝ) (T b : ℝ) (V : ℕ → ℝ) : Prop :=
  ∀ m Y, Padded N A T b m Y →
    ∃ (X : Fin 41 → ℝ) (Z : Fin 82 → ℝ),
      (∀ i, 0 ≤ X i) ∧ (∀ k, 0 ≤ Z k) ∧ (∑ k, Z k) ≤ b ∧
      (∑ j ∈ range (m+1), A j * T^(N+j)) + (∑ i, rowWeight i * X i) ≤
      (∑ j ∈ range (m+1), V (N+j) * T^(N+j)) +
        (∑ i, (rowBase (traceAt i) + rowDot (traceAt i)) * X i) +
        (∑ k, (rowBase (chargeAt k) + rowDot (chargeAt k)) * Z k)

theorem table_split {N : ℕ} {A V : ℕ → ℝ} {T b : ℝ} (h : TableRows N A T b V) :
    SplitComparison N A T b V (13/10*b) := by
  intro m Y hY
  obtain ⟨X,Z,hX,hZ,hb,hrows⟩ := h m Y hY
  have hx : (∑ i, (rowBase (traceAt i) + rowDot (traceAt i)) * X i) ≤
      ∑ i, rowWeight i * X i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (trace_bound i).le (hX i)
  linarith only [hx,table_charges hZ hb,hrows]

end StandingWave.Numeric
end
