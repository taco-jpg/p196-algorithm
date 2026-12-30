import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_9.Basic

namespace N228RootPrefix174131
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def extra0 : List (List Nat) := [[17,4,13,1]]
def extra1 : List (List Nat) := [[12,12,8,5]]
def extra2 : List (List Nat) := [[6,5,17,10],[6,5,17,11]]
def extra3 : List (List Nat) := [[10,11,13,9],[10,11,13,10]]
def extra4 : List (List Nat) := [[2,4,7,9],[2,4,8,0],[2,4,8,1],[2,4,8,2]]
def extra5 : List (List Nat) := [[3,6,11,17],[3,6,12,8]]
def extra6 : List (List Nat) := [[7,13,3,15],[7,13,3,16],[7,13,4,17],[7,13,4,18]]
def extra7 : List (List Nat) := [[8,11,7,9],[8,11,8,12]]
def extra8 : List (List Nat) := [[2,15,18],[2,16,9],[2,18,4],[2,18,5]]
def extra9 : List (List Nat) := [[10,8,15],[10,9,6],[10,11,13],[10,11,14]]
def extra10 : List (List Nat) := [[1,9,13],[1,9,14],[1,18,10],[1,18,11],[2,4,7],[2,4,8],[2,4,9],[2,4,10]]
def extra11 : List (List Nat) := [[7,11,3],[7,11,4],[8,6,5],[8,6,14]]
def extra12 : List (List Nat) := []

def prefixes0 : List (List Nat) := N228RootPrefix174139.prefixes0 ++ extra0
def prefixes1 : List (List Nat) := N228RootPrefix174139.prefixes1 ++ extra1
def prefixes2 : List (List Nat) := N228RootPrefix174139.prefixes2 ++ extra2
def prefixes3 : List (List Nat) := N228RootPrefix174139.prefixes3 ++ extra3
def prefixes4 : List (List Nat) := N228RootPrefix174139.prefixes4 ++ extra4
def prefixes5 : List (List Nat) := N228RootPrefix174139.prefixes5 ++ extra5
def prefixes6 : List (List Nat) := N228RootPrefix174139.prefixes6 ++ extra6
def prefixes7 : List (List Nat) := N228RootPrefix174139.prefixes7 ++ extra7
def prefixes8 : List (List Nat) := N228RootPrefix174139.prefixes8 ++ extra8
def prefixes9 : List (List Nat) := N228RootPrefix174139.prefixes9 ++ extra9
def prefixes10 : List (List Nat) := N228RootPrefix174139.prefixes10 ++ extra10
def prefixes11 : List (List Nat) := N228RootPrefix174139.prefixes11 ++ extra11
def prefixes12 : List (List Nat) := N228RootPrefix174132.prefixes12

theorem prefix_union_cases (L R : List (List Nat)) (Q : List Nat)
    (h : HasPrefix (L ++ R) Q) : HasPrefix L Q ∨ HasPrefix R Q := by
  obtain ⟨P,hP,T,hQ⟩ := h
  rcases List.mem_append.mp hP with hL | hR
  · exact Or.inl ⟨P,hL,T,hQ⟩
  · exact Or.inr ⟨P,hR,T,hQ⟩

theorem prefix_union_left (L R : List (List Nat)) (Q : List Nat)
    (h : HasPrefix L Q) : HasPrefix (L ++ R) Q := by
  obtain ⟨P,hP,T,hQ⟩ := h
  exact ⟨P,List.mem_append.mpr (Or.inl hP),T,hQ⟩

theorem prefix_union_right (L R : List (List Nat)) (Q : List Nat)
    (h : HasPrefix R Q) : HasPrefix (L ++ R) Q := by
  obtain ⟨P,hP,T,hQ⟩ := h
  exact ⟨P,List.mem_append.mpr (Or.inr hP),T,hQ⟩

end N228RootPrefix174131
