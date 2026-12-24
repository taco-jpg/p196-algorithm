import P196.N228RootPrefix17415.Fourths

namespace N228RootPrefix17415
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def allowedFifthPairs : List (Nat × Nat) := [(4,9),(4,18),(5,0),(5,1),(5,10),(13,18),(14,0),(14,1),(14,9),(14,10),(18,0),(18,2),(18,3),(18,5),(18,6),(18,7),(18,9),(18,11),(18,12),(18,14),(18,15),(18,16)]
def forbiddenFifthPairs : List (Nat × Nat) := [(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,10),(4,11),(4,12),(4,13),(4,14),(4,15),(4,16),(4,17),(5,2),(5,3),(5,4),(5,5),(5,6),(5,7),(5,8),(5,9),(5,11),(5,12),(5,13),(5,14),(5,15),(5,16),(5,17),(5,18),(13,0),(13,1),(13,2),(13,3),(13,4),(13,5),(13,6),(13,7),(13,8),(13,9),(13,10),(13,11),(13,12),(13,13),(13,14),(13,15),(13,16),(13,17),(14,2),(14,3),(14,4),(14,5),(14,6),(14,7),(14,8),(14,11),(14,12),(14,13),(14,14),(14,15),(14,16),(14,17),(14,18),(18,1),(18,4),(18,8),(18,10),(18,13),(18,17),(18,18)]
def fifthSeeds : List (List Nat) :=
  forbiddenFifthPairs.map (fun p => [17,4,15,p.1,p.2])

theorem fifth_cover : ∀ a b : Fin 19, a.val ∈ allowedFourths →
    (a.val,b.val) ∈ forbiddenFifthPairs ∨ (a.val,b.val) ∈ allowedFifthPairs := by
  decide +kernel

-- This is proof-kernel evaluation over the declared seeds, not a replay
-- of either lost Python discovery journal.
theorem fifths_exhausted : layers fifthSeeds 45 = [] := by
  decide +kernel

theorem no_literal_forbidden_fifth (Q : Nat → List Nat)
    (a b : Nat) (T : List Nat) (hab : (a,b) ∈ forbiddenFifthPairs)
    (hroot : Q 0 = [17,4,15,a,b]++T)
    (hE : ∀ t, t<45 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have hp : HasPrefix fifthSeeds (Q 0) :=
    ⟨[17,4,15,a,b],List.mem_map.mpr ⟨(a,b),hab,rfl⟩,T,hroot⟩
  have hn := layers_sound 45 fifthSeeds Q hp
    (fun t ht => geometry45 ⟨t,ht⟩)
    (fun t ht => high45 ⟨t,ht⟩) hE
  rw [fifths_exhausted] at hn
  obtain ⟨P,hP,_,_⟩ := hn
  exact List.not_mem_nil hP

#print axioms fifth_cover
#print axioms fifths_exhausted
#print axioms no_literal_forbidden_fifth
end N228RootPrefix17415
