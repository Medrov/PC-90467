import Tables
import Mathlib

namespace StandingWave.Numeric
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- All input entries in Tables have the same fixed denominator. -/
def dot : List Nat → List Nat → Nat
 | a::as, b::bs => a*b + dot as bs
 | _,_ => 0

def cost (r : Nat × List Nat) : Nat := scale * r.1 + dot r.2 weights

def fits (r : Nat × List Nat) (cap : Nat) : Bool :=
  r.2.length == 41 && decide (cost r < scale * cap)

def traceChecks := List.zip traceRows weights

theorem lengths : weights.length = 41 ∧ traceRows.length = 41 ∧ chargeRows.length = 82 := by
  decide +kernel

theorem sorted : (weights.zip weights.tail).all (fun p => decide (p.2 ≤ p.1)) = true ∧
    weights.all (fun w => decide (0 < w)) = true := by
  decide +kernel

theorem trace_all : traceChecks.all (fun p => fits p.1 p.2) = true := by
  decide +kernel

theorem charge_all : chargeRows.all (fun r => fits r (13*scale/10)) = true := by
  decide +kernel

noncomputable def rowValue (r : Nat × List Nat) : ℝ := (cost r : ℝ) / (scale:ℝ)^2

theorem fits_real {r : Nat × List Nat} {cap : Nat} (h : fits r cap = true) :
    rowValue r < (cap:ℝ) / scale := by
  have hc : cost r < scale * cap := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  have hr : (cost r : ℝ) < (scale : ℝ) * cap := by exact_mod_cast hc
  have hs : (0:ℝ) < scale := by norm_num [scale]
  unfold rowValue
  field_simp
  nlinarith

theorem trace_row {r : Nat × List Nat} {w : Nat} (hm : (r,w) ∈ traceChecks) :
    rowValue r < (w:ℝ) / scale :=
  fits_real (List.all_eq_true.mp trace_all _ hm)

theorem charge_row {r : Nat × List Nat} (hm : r ∈ chargeRows) :
    rowValue r < 13/10 := by
  refine (fits_real (List.all_eq_true.mp charge_all _ hm)).trans_le ?_
  norm_num [scale]

theorem budget :
    (3/4:ℝ) * (((upperV:ℝ) / scale - (lowerP:ℝ) / scale) + (13/10)*(9/10000)) ≤ 9/10000 := by
  norm_num [upperV,lowerP,scale]

#print axioms trace_all
#print axioms charge_all
#print axioms charge_row
end StandingWave.Numeric
