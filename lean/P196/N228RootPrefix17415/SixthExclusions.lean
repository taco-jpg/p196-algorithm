import P196.N228RootPrefix17415.First228
import P196.N228RootPrefix17415.SixthChecks.FourEighteenSixteen
import P196.N228RootPrefix17415.SixthChecks.FourEighteenSeventeen
import P196.N228RootPrefix17415.SixthChecks.FourEighteenEighteen
import P196.N228RootPrefix17415.SixthChecks.EighteenFifteenZero
import P196.N228RootPrefix17415.SixthChecks.EighteenFifteenOne
import P196.N228RootPrefix17415.SixthChecks.EighteenFifteenNine

namespace N228RootPrefix17415
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem no_first228_prefix_of_exhausted
    (P : List Nat) (n : Nat) (hn : n ≤ 45) (hc : layers [P] n = [])
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (T : List Nat) : Q (76*k.val) ≠ P++T := by
  intro hroot
  have hp : HasPrefix [P] (Q (76*k.val+0)) :=
    ⟨P,by simp,T,by simpa only [Nat.add_zero] using hroot⟩
  have he := layers_sound n [P] (fun i => Q (76*k.val+i)) hp
    (fun t ht => geometry45 ⟨t,by omega⟩)
    (fun t ht => high45 ⟨t,by omega⟩)
    (fun t ht => first228_edges45 Q h k t (by omega))
  rw [hc] at he
  obtain ⟨A,hA,_,_⟩ := he
  exact List.not_mem_nil hA

theorem first228_no_prefix1741541816
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (T : List Nat) : Q (76*k.val) ≠ [17,4,15,4,18,16]++T :=
  no_first228_prefix_of_exhausted [17,4,15,4,18,16] 23 (by decide)
    sixth1741541816_exhausted Q h k T

theorem first228_no_prefix1741541817
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (T : List Nat) : Q (76*k.val) ≠ [17,4,15,4,18,17]++T :=
  no_first228_prefix_of_exhausted [17,4,15,4,18,17] 23 (by decide)
    sixth1741541817_exhausted Q h k T

theorem first228_no_prefix1741541818
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (T : List Nat) : Q (76*k.val) ≠ [17,4,15,4,18,18]++T :=
  no_first228_prefix_of_exhausted [17,4,15,4,18,18] 18 (by decide)
    sixth1741541818_exhausted Q h k T

theorem first228_no_prefix1741518150
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (T : List Nat) : Q (76*k.val) ≠ [17,4,15,18,15,0]++T :=
  no_first228_prefix_of_exhausted [17,4,15,18,15,0] 16 (by decide)
    sixth1741518150_exhausted Q h k T

theorem first228_no_prefix1741518151
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (T : List Nat) : Q (76*k.val) ≠ [17,4,15,18,15,1]++T :=
  no_first228_prefix_of_exhausted [17,4,15,18,15,1] 16 (by decide)
    sixth1741518151_exhausted Q h k T

theorem first228_no_prefix1741518159
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (T : List Nat) : Q (76*k.val) ≠ [17,4,15,18,15,9]++T :=
  no_first228_prefix_of_exhausted [17,4,15,18,15,9] 16 (by decide)
    sixth1741518159_exhausted Q h k T

#print axioms first228_no_prefix1741541816
#print axioms first228_no_prefix1741541817
#print axioms first228_no_prefix1741541818
#print axioms first228_no_prefix1741518150
#print axioms first228_no_prefix1741518151
#print axioms first228_no_prefix1741518159
end N228RootPrefix17415
