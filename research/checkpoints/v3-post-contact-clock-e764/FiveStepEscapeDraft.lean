import P196.V3ProtectedFront.PostContactOneCell

/-! Research checkpoint only: a finite certificate for one conditional
five-step escape route. Not included in the verified source tree or catalog.
The ordinary composition has not been formalized in this checkpoint.
-/
namespace V3ProtectedFront.ResearchEscapeDraft
open Agent120.Neutral LatticeBand P8SharpShield
open V3ProtectedFront.Window V3ProtectedFront.AfterContact
open V3ProtectedFront.PostContactOneCell

def escape : List Nat := (cap ⟨4,by decide⟩).take 35++[16,18]
def one : List Nat := (cap ⟨5,by decide⟩).take 35++[13,16]
def two (b : Fin 2) : List Nat := (cap ⟨6,by decide⟩).take 35++[8,13+b.val]
def three (b : Fin 2) : List Nat := (cap ⟨7,by decide⟩).take 35++[9,12+b.val]
def target : List Nat := (cap ⟨0,by decide⟩).take 34++[18,9]

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem finite_route :
    (∀ x : Fin 9,PrefixStep (extended ⟨9,by decide⟩ x.val) escape) ∧
    PrefixStep escape one ∧ Ready one ∧
    (∀ h : Fin 2,branchPrefix one h.val=two h) ∧
    (∀ b : Fin 2,PrefixStep (two b) (three b) ∧ PrefixStep (three b) target) ∧
    target.take 34=(cap ⟨0,by decide⟩).take 34 ∧
    gv target 34=18 ∧ gv target 35=9 ∧ gv (cap ⟨0,by decide⟩) 34=17 := by
  unfold PrefixStep Ready
  decide +kernel

#print axioms finite_route
end V3ProtectedFront.ResearchEscapeDraft
