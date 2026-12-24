import P196.N228RootPrefix17415.Fifths

namespace N228RootPrefix17415
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The45 edges belong to one actual root, independently for each lap. -/
theorem first228_edges45 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) :
    ∀ i, i<45 → Accept (tableFrame i)
      (Q (76*k.val+i)) (Q (76*k.val+(i+1))) := by
  intro i hi
  have hl := (literal_first228_iff_original Q).mpr h
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228=76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

theorem first228_no_forbidden_fourth (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (a : Nat) (T : List Nat) (ha : a ∈ forbiddenFourths) :
    Q (76*k.val) ≠ [17,4,15,a]++T := by
  intro hroot
  apply no_literal_forbidden_fourth (fun i => Q (76*k.val+i)) a T ha
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  exact first228_edges45 Q h k i (by omega)

theorem first228_fourth_mem (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (a : Nat) (T : List Nat) (hroot : Q (76*k.val)=[17,4,15,a]++T) :
    a ∈ allowedFourths := by
  have he := first228_edges45 Q h k 0 (by decide)
  have ha : a ≤ 18 := he.1 a (by simpa only [Nat.add_zero,hroot] using
    (show a ∈ [17,4,15,a]++T from by simp))
  rcases fourth_cover ⟨a,by omega⟩ with hf|hg
  · exact False.elim (first228_no_forbidden_fourth Q h k a T hf hroot)
  · exact hg

theorem first228_no_forbidden_fifth (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (a b : Nat) (T : List Nat) (hab : (a,b) ∈ forbiddenFifthPairs) :
    Q (76*k.val) ≠ [17,4,15,a,b]++T := by
  intro hroot
  apply no_literal_forbidden_fifth (fun i => Q (76*k.val+i)) a b T hab
    (by simpa only [Nat.add_zero] using hroot)
  exact first228_edges45 Q h k

/-- A necessary22-pair restriction. No surviving pair is asserted attainable. -/
theorem first228_fifth_pair_mem (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (a b : Nat) (T : List Nat) (hroot : Q (76*k.val)=[17,4,15,a,b]++T) :
    (a,b) ∈ allowedFifthPairs := by
  have he := first228_edges45 Q h k 0 (by decide)
  have ha : a ≤ 18 := he.1 a (by simpa only [Nat.add_zero,hroot] using
    (show a ∈ [17,4,15,a,b]++T from by simp))
  have hb : b ≤ 18 := he.1 b (by simpa only [Nat.add_zero,hroot] using
    (show b ∈ [17,4,15,a,b]++T from by simp))
  have ha' : a ∈ allowedFourths :=
    first228_fourth_mem Q h k a (b::T) (by simpa using hroot)
  rcases fifth_cover ⟨a,by omega⟩ ⟨b,by omega⟩ ha' with hf|hg
  · exact False.elim (first228_no_forbidden_fifth Q h k a b T hf hroot)
  · exact hg

#print axioms first228_edges45
#print axioms first228_no_forbidden_fourth
#print axioms first228_fourth_mem
#print axioms first228_no_forbidden_fifth
#print axioms first228_fifth_pair_mem
end N228RootPrefix17415
