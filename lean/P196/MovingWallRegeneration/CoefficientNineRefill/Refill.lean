import P196.MovingWallRegeneration.CoefficientNineRefill.Entry
import P196.MovingWallRegeneration.JunctionTail.TerminalGauge

/-! Exact refund interface into the checked nine-entry class. Terminal13/4
healing is the published gauge theorem. Reachability of the refill source
from a complete return remains separate; one paid source tile is not a cycle. -/
namespace V3NineRefill
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def nineRefillSource (a : Nat) : List Nat := nineEntrySource a ++ [10,10,13]

theorem nine_refill_cap (t a : Nat) (ht : t % 6 = 0) (ha : a ≤ 7) :
    highCarry t (nineRefillSource a) = 0 ∧
    capIn t (nineRefillSource a) = 1 ∧
    capNext t (nineRefillSource a) = nineEntryTarget a ++ V (t + 1) ∧
    capPort t (nineRefillSource a) = V (t + 1) := by
  have hr : rightCarry t = 1 := by simp [rightCarry, ht]
  have ht1 : (t + 1) % 6 = 1 := by omega
  have he : t % 2 = 0 := by omega
  have ho : ¬t % 2 = 1 := by omega
  have ha0 : a / 10 = 0 := by omega
  have ha1 : a % 10 = a := by omega
  have ha2 : (a + 1) / 10 = 0 := by omega
  have ha3 : (a + 1) % 10 = a + 1 := by omega
  have hh : highCarry t (nineRefillSource a) = 0 := by
    simp [highCarry, nineRefillSource, nineEntrySource, norm_cons, hr, ha0]
  have hi : capIn t (nineRefillSource a) = 1 := by simp [capIn, hh]
  have hv : V (t + 1) = [5,2,5] := by simp [V, ht1, N76AssemblyMod11.innerBands]
  refine ⟨hh,hi,?_,?_⟩
  · change capNext t (nineEntrySource a ++ [10,10,13]) = _
    change highCarry t [a,1,8,3,1,4,10,10,13] = 0 at hh
    change capIn t [a,1,8,3,1,4,10,10,13] = 1 at hi
    simp [capNext, ho, capEven, hi, hh, nineEntrySource, nineEntryTarget,
      norm_cons, hr, ha0, ha1, ha2, ha3, hv, Nat.add_assoc, Nat.add_comm]
  · have hp := (even_right_port t 13 1 he (by decide) (by decide)).mpr
      (by simp [tailAllowed, ht])
    change capPort t (nineEntrySource a ++ [10,10,13]) = _
    change capIn t [a,1,8,3,1,4,10,10,13] = 1 at hi
    simpa [capPort, ho, nineEntrySource, hi, norm_cons, ha2] using hp

/-- Full original raw splice with actual LEFT inlet and two inner tiles. -/
theorem nine_refill_complete_splice (t a q : Nat) (A : List Nat)
    (ht : t % 6 = 0) (ha : a ≤ 7)
    (hJ : ∀ x ∈ word A (q + 1) (nineRefillSource a), x ≤ 18)
    (hin : lowCarry t A = 1) :
    mwNextJ 10 (B t) (U t) (word A (q + 1) (nineRefillSource a)) (V t) (C t) =
      U (t + 1) ++
        (word (leftEven t A 1 0) q (nineEntryTarget a) ++ rp (V (t + 1)) 2) := by
  obtain ⟨hh,hi,hn,hp⟩ := nine_refill_cap t a ht ha
  have hs := cap_even_transport t A (nineEntrySource a ++ [10,10]) q 13 (by omega)
    (by simpa [nineRefillSource, List.append_assoc] using hJ)
    (by simpa [nineRefillSource, List.append_assoc, hin] using hh)
  change mwNextJ 10 (B t) (U t) (word A (q + 1) (nineRefillSource a)) (V t) (C t) =
    U (t + 1) ++ (leftEven t A (capIn t (nineRefillSource a))
      (highCarry t (nineRefillSource a)) ++
      (List.replicate q 9 ++ (capNext t (nineRefillSource a) ++
        capPort t (nineRefillSource a)))) at hs
  rw [hh,hi,hn,hp] at hs
  simpa [word, rp, List.append_assoc] using hs

/-- Direct reuse of the published terminal gauge. The full successor agrees
with that of the entry source carrying one ordinary V0 tile. -/
theorem nine_refill_existing_gauge (t a q : Nat) (A : List Nat)
    (ht : t % 6 = 0) (ha : a ≤ 7)
    (hA : ∀ x ∈ A, x ≤ 18) :
    mwNextJ 10 (B t) (U t)
        (word A q (nineEntrySource a ++ V t)) (V t) (C t) =
      mwNextJ 10 (B t) (U t) (word A q (nineRefillSource a)) (V t) (C t) := by
  have hv : V t = [10,10,4] := by simp [V, ht, N76AssemblyMod11.innerBands]
  have hb : ∀ x ∈ word A q (nineEntrySource a ++ [10]), x ≤ 18 := by
    intro x hx
    simp only [word, nineEntrySource, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx
    · exact hA x hx
    · have h9 := (List.mem_replicate.mp hx).2
      omega
    · rcases hx with hx | rfl
      · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals omega
      · decide
  have h := phase0_terminal_gauge t (word A q (nineEntrySource a ++ [10])) 10 ht hb (by decide)
  simpa only [word, nineRefillSource, hv, List.append_assoc,
    List.cons_append, List.nil_append] using h

theorem nine_refill_width (a : Nat) :
    (nineRefillSource a).length = (nineEntryTarget a).length + 3 := by
  simp [nineRefillSource, nineEntrySource, nineEntryTarget]

/-- Trim2 returns one extra inner tile relative to trim1, under the original
counter convention and its explicit minimum counter guard. -/
theorem nine_refill_counter_gain (k p : Nat) (hk : 2 ≤ k) :
    k + 2 + p - 2 = (k + 1 + p - 2) + 1 := by omega

#print axioms nine_refill_cap
#print axioms nine_refill_complete_splice
#print axioms nine_refill_existing_gauge
#print axioms nine_refill_width
#print axioms nine_refill_counter_gain
end V3NineRefill
