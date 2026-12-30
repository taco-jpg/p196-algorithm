import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_18.Data
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_15.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_16.Basic

namespace N228RootPrefix1741318
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem checked0 : stepCheck (tableFrame 0) prefixes0 prefixes1 = true := by
  decide +kernel

theorem step0 (Q Z : List Nat) (hE : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix prefixes0 Q) : HasPrefix prefixes1 Z :=
  transfer (tableFrame 0) prefixes0 prefixes1 Q Z
    (by decide) (by decide) (by decide) checked0 hp hE

theorem checked1 : stepCheck (tableFrame 1) prefixes1 prefixes2 = true := by
  decide +kernel

theorem step1 (Q Z : List Nat) (hE : Accept (tableFrame 1) Q Z)
    (hp : HasPrefix prefixes1 Q) : HasPrefix prefixes2 Z :=
  transfer (tableFrame 1) prefixes1 prefixes2 Q Z
    (by decide) (by decide) (by decide) checked1 hp hE

theorem checked2 : stepCheck (tableFrame 2) prefixes2 prefixes3 = true := by
  decide +kernel

theorem step2 (Q Z : List Nat) (hE : Accept (tableFrame 2) Q Z)
    (hp : HasPrefix prefixes2 Q) : HasPrefix prefixes3 Z :=
  transfer (tableFrame 2) prefixes2 prefixes3 Q Z
    (by decide) (by decide) (by decide) checked2 hp hE

theorem checked3 : stepCheck (tableFrame 3) prefixes3 prefixes4 = true := by
  decide +kernel

theorem step3 (Q Z : List Nat) (hE : Accept (tableFrame 3) Q Z)
    (hp : HasPrefix prefixes3 Q) : HasPrefix prefixes4 Z :=
  transfer (tableFrame 3) prefixes3 prefixes4 Q Z
    (by decide) (by decide) (by decide) checked3 hp hE

theorem checked4 : stepCheck (tableFrame 4) prefixes4 prefixes5 = true := by
  decide +kernel

theorem step4 (Q Z : List Nat) (hE : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix prefixes4 Q) : HasPrefix prefixes5 Z :=
  transfer (tableFrame 4) prefixes4 prefixes5 Q Z
    (by decide) (by decide) (by decide) checked4 hp hE

/-- The actual phase5 prefix belongs to one of two previously checked families. -/
theorem phase5_cover (P : List Nat) (h : P ∈ prefixes5) :
    P ∈ N228RootPrefix1741315.prefixes5 ∨ P ∈ N228RootPrefix1741316.prefixes5 := by
  simp only [prefixes5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem phase5_joins (Q : List Nat) (h : HasPrefix prefixes5 Q) :
    HasPrefix N228RootPrefix1741315.prefixes5 Q ∨
    HasPrefix N228RootPrefix1741316.prefixes5 Q := by
  obtain ⟨P,hP,T,hQ⟩ := h
  rcases phase5_cover P hP with h15 | h16
  · exact Or.inl ⟨P,h15,T,hQ⟩
  · exact Or.inr ⟨P,h16,T,hQ⟩

theorem no_after5_fifteen (Q : Nat → List Nat)
    (hE : ∀ t, t < 16 → Accept (tableFrame t) (Q t) (Q (t+1)))
    (h5 : HasPrefix N228RootPrefix1741315.prefixes5 (Q 5)) : False := by
  have h6 := N228RootPrefix1741315.step5 (Q 5) (Q 6) (hE 5 (by decide)) h5
  have h7 := N228RootPrefix1741315.step6 (Q 6) (Q 7) (hE 6 (by decide)) h6
  have h8 := N228RootPrefix1741315.step7 (Q 7) (Q 8) (hE 7 (by decide)) h7
  have h9 := N228RootPrefix1741315.step8 (Q 8) (Q 9) (hE 8 (by decide)) h8
  have h10 := N228RootPrefix1741315.step9 (Q 9) (Q 10) (hE 9 (by decide)) h9
  have h11 := N228RootPrefix1741315.step10 (Q 10) (Q 11) (hE 10 (by decide)) h10
  have h12 := N228RootPrefix1741315.step11 (Q 11) (Q 12) (hE 11 (by decide)) h11
  have h13 := N228RootPrefix1741315.step12 (Q 12) (Q 13) (hE 12 (by decide)) h12
  have h14 := N228RootPrefix1741315.step13 (Q 13) (Q 14) (hE 13 (by decide)) h13
  have h15 := N228RootPrefix1741315.step14 (Q 14) (Q 15) (hE 14 (by decide)) h14
  have h16 := N228RootPrefix1741315.step15 (Q 15) (Q 16) (hE 15 (by decide)) h15
  obtain ⟨S,hS,_,_⟩ := h16
  exact List.not_mem_nil hS

theorem no_after5_sixteen (Q : Nat → List Nat)
    (hE : ∀ t, t < 16 → Accept (tableFrame t) (Q t) (Q (t+1)))
    (h5 : HasPrefix N228RootPrefix1741316.prefixes5 (Q 5)) : False := by
  have h6 := N228RootPrefix1741316.step5 (Q 5) (Q 6) (hE 5 (by decide)) h5
  have h7 := N228RootPrefix1741316.step6 (Q 6) (Q 7) (hE 6 (by decide)) h6
  have h8 := N228RootPrefix1741316.step7 (Q 7) (Q 8) (hE 7 (by decide)) h7
  have h9 := N228RootPrefix1741316.step8 (Q 8) (Q 9) (hE 8 (by decide)) h8
  have h10 := N228RootPrefix1741316.step9 (Q 9) (Q 10) (hE 9 (by decide)) h9
  obtain ⟨S,hS,_,_⟩ := h10
  exact List.not_mem_nil hS

/-- Five new original transfers join the same phase5 word to a checked suffix chain. -/
theorem no_literal_sixteen (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,4,13,18] ++ T)
    (hE : ∀ t, t < 16 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h0 : HasPrefix prefixes0 (Q 0) := ⟨[17,4,13,18],by decide,T,hroot⟩
  have h1 := step0 (Q 0) (Q 1) (hE 0 (by decide)) h0
  have h2 := step1 (Q 1) (Q 2) (hE 1 (by decide)) h1
  have h3 := step2 (Q 2) (Q 3) (hE 2 (by decide)) h2
  have h4 := step3 (Q 3) (Q 4) (hE 3 (by decide)) h3
  have h5 := step4 (Q 4) (Q 5) (hE 4 (by decide)) h4
  rcases phase5_joins (Q 5) h5 with h15 | h16
  · exact no_after5_fifteen Q hE h15
  · exact no_after5_sixteen Q hE h16

theorem no_original_sixteen (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0 = [17,4,13,18] ++ T)
    (hE : ∀ t, t < 16 → mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) : False := by
  apply no_literal_sixteen Q T hroot
  intro t ht
  exact (table_accept_iff_original t (by omega) _ _).mpr (hE t ht)

/-- Roots0,76,152 are independently indexed; their words need not coincide. -/
theorem first228_no_prefix1741318 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,4,13,18] ++ T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply no_literal_sixteen (fun i => Q (76*k.val+i)) T
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228 = 76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

#print axioms checked0
#print axioms checked1
#print axioms checked2
#print axioms checked3
#print axioms checked4
#print axioms phase5_cover
#print axioms phase5_joins
#print axioms no_after5_fifteen
#print axioms no_after5_sixteen
#print axioms no_literal_sixteen
#print axioms no_original_sixteen
#print axioms first228_no_prefix1741318
end N228RootPrefix1741318
