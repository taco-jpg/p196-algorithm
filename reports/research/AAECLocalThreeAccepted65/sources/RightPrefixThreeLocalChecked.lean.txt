import P196.UniformCapGluing.RightPrefixThreeLocalWindow
import P196.UniformCapGluing.RightPrefixThreeCheck000
import P196.UniformCapGluing.RightPrefixThreeCheck001
import P196.UniformCapGluing.RightPrefixThreeCheck002
import P196.UniformCapGluing.RightPrefixThreeCheck003
import P196.UniformCapGluing.RightPrefixThreeCheck004
import P196.UniformCapGluing.RightPrefixThreeCheck005
import P196.UniformCapGluing.RightPrefixThreeCheck006
import P196.UniformCapGluing.RightPrefixThreeCheck007
import P196.UniformCapGluing.RightPrefixThreeCheck008
import P196.UniformCapGluing.RightPrefixThreeCheck009
import P196.UniformCapGluing.RightPrefixThreeCheck010
import P196.UniformCapGluing.RightPrefixThreeCheck011
import P196.UniformCapGluing.RightPrefixThreeCheck012
import P196.UniformCapGluing.RightPrefixThreeCheck013
import P196.UniformCapGluing.RightPrefixThreeCheck014
import P196.UniformCapGluing.RightPrefixThreeCheck015
import P196.UniformCapGluing.RightPrefixThreeCheck076
import P196.UniformCapGluing.RightPrefixThreeCheck092
import P196.UniformCapGluing.RightPrefixThreeCheck093
import P196.UniformCapGluing.RightPrefixThreeCheck094
import P196.UniformCapGluing.RightPrefixThreeCheck095
import P196.UniformCapGluing.RightPrefixThreeCheck096
import P196.UniformCapGluing.RightPrefixThreeCheck097
import P196.UniformCapGluing.RightPrefixThreeCheck098
import P196.UniformCapGluing.RightPrefixThreeCheck099
import P196.UniformCapGluing.RightPrefixThreeCheck100
import P196.UniformCapGluing.RightPrefixThreeCheck101
import P196.UniformCapGluing.RightPrefixThreeCheck102
import P196.UniformCapGluing.RightPrefixThreeCheck103
import P196.UniformCapGluing.RightPrefixThreeCheck104
namespace N76RightPrefixThree.Table
open N76UniformCapGluing N76UniformCapPrefixGraph N76RightInteriorCoherence
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def SelectedLocalKind3 (i : Nat) : Prop := i≤15 ∨ i=76 ∨ 92≤i
instance (i : Nat) : Decidable (SelectedLocalKind3 i) := by
  unfold SelectedLocalKind3
  infer_instance

theorem selected_local_kind_checked : ∀ i : Fin 105,
    SelectedLocalKind3 i.val → KindChecked (kinds.getD i.val default) :=
  (Fin.cases (fun _ => check000) (Fin.cases (fun _ => check001) (Fin.cases (fun _ => check002) (Fin.cases (fun _ => check003) (Fin.cases (fun _ => check004) (Fin.cases (fun _ => check005) (Fin.cases (fun _ => check006) (Fin.cases (fun _ => check007) (Fin.cases (fun _ => check008) (Fin.cases (fun _ => check009) (Fin.cases (fun _ => check010) (Fin.cases (fun _ => check011) (Fin.cases (fun _ => check012) (Fin.cases (fun _ => check013) (Fin.cases (fun _ => check014) (Fin.cases (fun _ => check015) (Fin.cases (by intro h; change ((16 : Nat) ≤ 15 ∨ (16 : Nat) = 76 ∨ 92 ≤ (16 : Nat)) at h; omega) (Fin.cases (by intro h; change ((17 : Nat) ≤ 15 ∨ (17 : Nat) = 76 ∨ 92 ≤ (17 : Nat)) at h; omega) (Fin.cases (by intro h; change ((18 : Nat) ≤ 15 ∨ (18 : Nat) = 76 ∨ 92 ≤ (18 : Nat)) at h; omega) (Fin.cases (by intro h; change ((19 : Nat) ≤ 15 ∨ (19 : Nat) = 76 ∨ 92 ≤ (19 : Nat)) at h; omega) (Fin.cases (by intro h; change ((20 : Nat) ≤ 15 ∨ (20 : Nat) = 76 ∨ 92 ≤ (20 : Nat)) at h; omega) (Fin.cases (by intro h; change ((21 : Nat) ≤ 15 ∨ (21 : Nat) = 76 ∨ 92 ≤ (21 : Nat)) at h; omega) (Fin.cases (by intro h; change ((22 : Nat) ≤ 15 ∨ (22 : Nat) = 76 ∨ 92 ≤ (22 : Nat)) at h; omega) (Fin.cases (by intro h; change ((23 : Nat) ≤ 15 ∨ (23 : Nat) = 76 ∨ 92 ≤ (23 : Nat)) at h; omega) (Fin.cases (by intro h; change ((24 : Nat) ≤ 15 ∨ (24 : Nat) = 76 ∨ 92 ≤ (24 : Nat)) at h; omega) (Fin.cases (by intro h; change ((25 : Nat) ≤ 15 ∨ (25 : Nat) = 76 ∨ 92 ≤ (25 : Nat)) at h; omega) (Fin.cases (by intro h; change ((26 : Nat) ≤ 15 ∨ (26 : Nat) = 76 ∨ 92 ≤ (26 : Nat)) at h; omega) (Fin.cases (by intro h; change ((27 : Nat) ≤ 15 ∨ (27 : Nat) = 76 ∨ 92 ≤ (27 : Nat)) at h; omega) (Fin.cases (by intro h; change ((28 : Nat) ≤ 15 ∨ (28 : Nat) = 76 ∨ 92 ≤ (28 : Nat)) at h; omega) (Fin.cases (by intro h; change ((29 : Nat) ≤ 15 ∨ (29 : Nat) = 76 ∨ 92 ≤ (29 : Nat)) at h; omega) (Fin.cases (by intro h; change ((30 : Nat) ≤ 15 ∨ (30 : Nat) = 76 ∨ 92 ≤ (30 : Nat)) at h; omega) (Fin.cases (by intro h; change ((31 : Nat) ≤ 15 ∨ (31 : Nat) = 76 ∨ 92 ≤ (31 : Nat)) at h; omega) (Fin.cases (by intro h; change ((32 : Nat) ≤ 15 ∨ (32 : Nat) = 76 ∨ 92 ≤ (32 : Nat)) at h; omega) (Fin.cases (by intro h; change ((33 : Nat) ≤ 15 ∨ (33 : Nat) = 76 ∨ 92 ≤ (33 : Nat)) at h; omega) (Fin.cases (by intro h; change ((34 : Nat) ≤ 15 ∨ (34 : Nat) = 76 ∨ 92 ≤ (34 : Nat)) at h; omega) (Fin.cases (by intro h; change ((35 : Nat) ≤ 15 ∨ (35 : Nat) = 76 ∨ 92 ≤ (35 : Nat)) at h; omega) (Fin.cases (by intro h; change ((36 : Nat) ≤ 15 ∨ (36 : Nat) = 76 ∨ 92 ≤ (36 : Nat)) at h; omega) (Fin.cases (by intro h; change ((37 : Nat) ≤ 15 ∨ (37 : Nat) = 76 ∨ 92 ≤ (37 : Nat)) at h; omega) (Fin.cases (by intro h; change ((38 : Nat) ≤ 15 ∨ (38 : Nat) = 76 ∨ 92 ≤ (38 : Nat)) at h; omega) (Fin.cases (by intro h; change ((39 : Nat) ≤ 15 ∨ (39 : Nat) = 76 ∨ 92 ≤ (39 : Nat)) at h; omega) (Fin.cases (by intro h; change ((40 : Nat) ≤ 15 ∨ (40 : Nat) = 76 ∨ 92 ≤ (40 : Nat)) at h; omega) (Fin.cases (by intro h; change ((41 : Nat) ≤ 15 ∨ (41 : Nat) = 76 ∨ 92 ≤ (41 : Nat)) at h; omega) (Fin.cases (by intro h; change ((42 : Nat) ≤ 15 ∨ (42 : Nat) = 76 ∨ 92 ≤ (42 : Nat)) at h; omega) (Fin.cases (by intro h; change ((43 : Nat) ≤ 15 ∨ (43 : Nat) = 76 ∨ 92 ≤ (43 : Nat)) at h; omega) (Fin.cases (by intro h; change ((44 : Nat) ≤ 15 ∨ (44 : Nat) = 76 ∨ 92 ≤ (44 : Nat)) at h; omega) (Fin.cases (by intro h; change ((45 : Nat) ≤ 15 ∨ (45 : Nat) = 76 ∨ 92 ≤ (45 : Nat)) at h; omega) (Fin.cases (by intro h; change ((46 : Nat) ≤ 15 ∨ (46 : Nat) = 76 ∨ 92 ≤ (46 : Nat)) at h; omega) (Fin.cases (by intro h; change ((47 : Nat) ≤ 15 ∨ (47 : Nat) = 76 ∨ 92 ≤ (47 : Nat)) at h; omega) (Fin.cases (by intro h; change ((48 : Nat) ≤ 15 ∨ (48 : Nat) = 76 ∨ 92 ≤ (48 : Nat)) at h; omega) (Fin.cases (by intro h; change ((49 : Nat) ≤ 15 ∨ (49 : Nat) = 76 ∨ 92 ≤ (49 : Nat)) at h; omega) (Fin.cases (by intro h; change ((50 : Nat) ≤ 15 ∨ (50 : Nat) = 76 ∨ 92 ≤ (50 : Nat)) at h; omega) (Fin.cases (by intro h; change ((51 : Nat) ≤ 15 ∨ (51 : Nat) = 76 ∨ 92 ≤ (51 : Nat)) at h; omega) (Fin.cases (by intro h; change ((52 : Nat) ≤ 15 ∨ (52 : Nat) = 76 ∨ 92 ≤ (52 : Nat)) at h; omega) (Fin.cases (by intro h; change ((53 : Nat) ≤ 15 ∨ (53 : Nat) = 76 ∨ 92 ≤ (53 : Nat)) at h; omega) (Fin.cases (by intro h; change ((54 : Nat) ≤ 15 ∨ (54 : Nat) = 76 ∨ 92 ≤ (54 : Nat)) at h; omega) (Fin.cases (by intro h; change ((55 : Nat) ≤ 15 ∨ (55 : Nat) = 76 ∨ 92 ≤ (55 : Nat)) at h; omega) (Fin.cases (by intro h; change ((56 : Nat) ≤ 15 ∨ (56 : Nat) = 76 ∨ 92 ≤ (56 : Nat)) at h; omega) (Fin.cases (by intro h; change ((57 : Nat) ≤ 15 ∨ (57 : Nat) = 76 ∨ 92 ≤ (57 : Nat)) at h; omega) (Fin.cases (by intro h; change ((58 : Nat) ≤ 15 ∨ (58 : Nat) = 76 ∨ 92 ≤ (58 : Nat)) at h; omega) (Fin.cases (by intro h; change ((59 : Nat) ≤ 15 ∨ (59 : Nat) = 76 ∨ 92 ≤ (59 : Nat)) at h; omega) (Fin.cases (by intro h; change ((60 : Nat) ≤ 15 ∨ (60 : Nat) = 76 ∨ 92 ≤ (60 : Nat)) at h; omega) (Fin.cases (by intro h; change ((61 : Nat) ≤ 15 ∨ (61 : Nat) = 76 ∨ 92 ≤ (61 : Nat)) at h; omega) (Fin.cases (by intro h; change ((62 : Nat) ≤ 15 ∨ (62 : Nat) = 76 ∨ 92 ≤ (62 : Nat)) at h; omega) (Fin.cases (by intro h; change ((63 : Nat) ≤ 15 ∨ (63 : Nat) = 76 ∨ 92 ≤ (63 : Nat)) at h; omega) (Fin.cases (by intro h; change ((64 : Nat) ≤ 15 ∨ (64 : Nat) = 76 ∨ 92 ≤ (64 : Nat)) at h; omega) (Fin.cases (by intro h; change ((65 : Nat) ≤ 15 ∨ (65 : Nat) = 76 ∨ 92 ≤ (65 : Nat)) at h; omega) (Fin.cases (by intro h; change ((66 : Nat) ≤ 15 ∨ (66 : Nat) = 76 ∨ 92 ≤ (66 : Nat)) at h; omega) (Fin.cases (by intro h; change ((67 : Nat) ≤ 15 ∨ (67 : Nat) = 76 ∨ 92 ≤ (67 : Nat)) at h; omega) (Fin.cases (by intro h; change ((68 : Nat) ≤ 15 ∨ (68 : Nat) = 76 ∨ 92 ≤ (68 : Nat)) at h; omega) (Fin.cases (by intro h; change ((69 : Nat) ≤ 15 ∨ (69 : Nat) = 76 ∨ 92 ≤ (69 : Nat)) at h; omega) (Fin.cases (by intro h; change ((70 : Nat) ≤ 15 ∨ (70 : Nat) = 76 ∨ 92 ≤ (70 : Nat)) at h; omega) (Fin.cases (by intro h; change ((71 : Nat) ≤ 15 ∨ (71 : Nat) = 76 ∨ 92 ≤ (71 : Nat)) at h; omega) (Fin.cases (by intro h; change ((72 : Nat) ≤ 15 ∨ (72 : Nat) = 76 ∨ 92 ≤ (72 : Nat)) at h; omega) (Fin.cases (by intro h; change ((73 : Nat) ≤ 15 ∨ (73 : Nat) = 76 ∨ 92 ≤ (73 : Nat)) at h; omega) (Fin.cases (by intro h; change ((74 : Nat) ≤ 15 ∨ (74 : Nat) = 76 ∨ 92 ≤ (74 : Nat)) at h; omega) (Fin.cases (by intro h; change ((75 : Nat) ≤ 15 ∨ (75 : Nat) = 76 ∨ 92 ≤ (75 : Nat)) at h; omega) (Fin.cases (fun _ => check076) (Fin.cases (by intro h; change ((77 : Nat) ≤ 15 ∨ (77 : Nat) = 76 ∨ 92 ≤ (77 : Nat)) at h; omega) (Fin.cases (by intro h; change ((78 : Nat) ≤ 15 ∨ (78 : Nat) = 76 ∨ 92 ≤ (78 : Nat)) at h; omega) (Fin.cases (by intro h; change ((79 : Nat) ≤ 15 ∨ (79 : Nat) = 76 ∨ 92 ≤ (79 : Nat)) at h; omega) (Fin.cases (by intro h; change ((80 : Nat) ≤ 15 ∨ (80 : Nat) = 76 ∨ 92 ≤ (80 : Nat)) at h; omega) (Fin.cases (by intro h; change ((81 : Nat) ≤ 15 ∨ (81 : Nat) = 76 ∨ 92 ≤ (81 : Nat)) at h; omega) (Fin.cases (by intro h; change ((82 : Nat) ≤ 15 ∨ (82 : Nat) = 76 ∨ 92 ≤ (82 : Nat)) at h; omega) (Fin.cases (by intro h; change ((83 : Nat) ≤ 15 ∨ (83 : Nat) = 76 ∨ 92 ≤ (83 : Nat)) at h; omega) (Fin.cases (by intro h; change ((84 : Nat) ≤ 15 ∨ (84 : Nat) = 76 ∨ 92 ≤ (84 : Nat)) at h; omega) (Fin.cases (by intro h; change ((85 : Nat) ≤ 15 ∨ (85 : Nat) = 76 ∨ 92 ≤ (85 : Nat)) at h; omega) (Fin.cases (by intro h; change ((86 : Nat) ≤ 15 ∨ (86 : Nat) = 76 ∨ 92 ≤ (86 : Nat)) at h; omega) (Fin.cases (by intro h; change ((87 : Nat) ≤ 15 ∨ (87 : Nat) = 76 ∨ 92 ≤ (87 : Nat)) at h; omega) (Fin.cases (by intro h; change ((88 : Nat) ≤ 15 ∨ (88 : Nat) = 76 ∨ 92 ≤ (88 : Nat)) at h; omega) (Fin.cases (by intro h; change ((89 : Nat) ≤ 15 ∨ (89 : Nat) = 76 ∨ 92 ≤ (89 : Nat)) at h; omega) (Fin.cases (by intro h; change ((90 : Nat) ≤ 15 ∨ (90 : Nat) = 76 ∨ 92 ≤ (90 : Nat)) at h; omega) (Fin.cases (by intro h; change ((91 : Nat) ≤ 15 ∨ (91 : Nat) = 76 ∨ 92 ≤ (91 : Nat)) at h; omega) (Fin.cases (fun _ => check092) (Fin.cases (fun _ => check093) (Fin.cases (fun _ => check094) (Fin.cases (fun _ => check095) (Fin.cases (fun _ => check096) (Fin.cases (fun _ => check097) (Fin.cases (fun _ => check098) (Fin.cases (fun _ => check099) (Fin.cases (fun _ => check100) (Fin.cases (fun _ => check101) (Fin.cases (fun _ => check102) (Fin.cases (fun _ => check103) (Fin.cases (fun _ => check104) (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- Reference the imported, already checked private clock theorem by its
exact Lean 4.19 internal name. The accepted Data module is unchanged. -/
local macro "acceptedKindClock3" : term =>
  pure <| Lean.mkIdent <| Lean.mkPrivateNameCore
    `P196.UniformCapGluing.RightPrefixThreeData
    `N76RightPrefixThree.Table.kind_clock

private theorem selected_local_clock : ∀ t : Fin 228,
    SelectedLocalPhase3 t →
      SelectedLocalKind3 (kindSelectors.getD t.val 0) := by
  decide +kernel

theorem selected_local_phase_checked (t : Fin 228)
    (ht : SelectedLocalPhase3 t) : RankCheckedAt3 rank incoming t := by
  intro a b q e beta
  let i := kindSelectors.getD t.val 0
  let k := kinds.getD i default
  obtain ⟨hi,hH,hM,hU,hS,hT⟩ := acceptedKindClock3 t
  change k.high=Six.high t at hH
  change k.moving=Six.moving t at hM
  change k.value=sixValue 0 t.val at hU
  change k.source=rowIndex t at hS
  change k.target=rowIndex (nextPhase t) at hT
  have he : e.val<(if k.moving then 19 else 1) := by
    rw [hM]
    exact e.isLt
  have hs : SelectedLocalKind3 i := selected_local_clock t ht
  have hh := selected_local_kind_checked ⟨i,hi⟩ hs a b q ⟨e.val,he⟩ beta
  change KindStep k a b q e.val beta.val at hh
  simpa only [KindStep,KindEdge,RankStep3,RankEdge3,rank,incoming,
    hH,hM,hU,hS,hT,localStep3_eq_arithmetic] using hh

#print axioms selected_local_kind_checked
#print axioms selected_local_phase_checked
end N76RightPrefixThree.Table
