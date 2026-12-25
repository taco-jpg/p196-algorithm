import P196.N228RootPrefix17415.Engine

namespace N228RootPrefix17415
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

-- These declared seeds are retained in the no-replay record. The raw
-- exploratory journal is unavailable. Only the following kernel proof
-- can establish their exclusion; no exploratory result is a premise.
def allowedFourths : List Nat := [4,5,13,14,18]
def forbiddenFourths : List Nat := [0,1,2,3,6,7,8,9,10,11,12,15,16,17]
def fourthSeeds : List (List Nat) :=
  forbiddenFourths.map (fun a => [17,4,15,a])

theorem fourth_cover : ∀ a : Fin 19,
    a.val ∈ forbiddenFourths ∨ a.val ∈ allowedFourths := by
  decide +kernel

theorem fourths_exhausted : layers fourthSeeds 37 = [] := by
  decide +kernel

theorem no_literal_forbidden_fourth (Q : Nat → List Nat) (a : Nat) (T : List Nat)
    (ha : a ∈ forbiddenFourths) (hroot : Q 0 = [17,4,15,a]++T)
    (hE : ∀ t, t<37 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have hp : HasPrefix fourthSeeds (Q 0) :=
    ⟨[17,4,15,a],List.mem_map.mpr ⟨a,ha,rfl⟩,T,hroot⟩
  have hn := layers_sound 37 fourthSeeds Q hp
    (fun t ht => geometry45 ⟨t,by omega⟩)
    (fun t ht => high45 ⟨t,by omega⟩) hE
  rw [fourths_exhausted] at hn
  obtain ⟨P,hP,_,_⟩ := hn
  exact List.not_mem_nil hP

#print axioms fourth_cover
#print axioms fourths_exhausted
#print axioms no_literal_forbidden_fourth
end N228RootPrefix17415
