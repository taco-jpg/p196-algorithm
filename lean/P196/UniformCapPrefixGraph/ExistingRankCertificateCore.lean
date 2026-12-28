import P196.UniformCapPrefixGraph.Data

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
A finite-kind interface for the existing two-cell rank data.
The original Data table and generic Rank theorem are reused unchanged.
Original phase transport includes both rotations and the closing edge227->0.
-/
namespace N76UniformCapPrefixGraph
namespace ExistingRankCertificate
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def RowEdge (source target a b y z : Nat) : Prop :=
  (0<Six.rowRank source a b → Six.rowIncoming source a b=false →
    0<Six.rowRank target y z ∧ Six.rowRank target y z<Six.rowRank source a b) ∧
  (0<Six.rowRank target y z → Six.rowIncoming target y z=true →
    0<Six.rowRank source a b ∧ Six.rowRank source a b<Six.rowRank target y z)

instance instDecidableRowEdge (source target a b y z : Nat) :
    Decidable (RowEdge source target a b y z) := by
  unfold RowEdge
  infer_instance

def KindStep (k : Six.Kind) (a b e beta : Nat) : Prop :=
  match localStep k.high k.moving k.value a b e beta with
  | none => True
  | some (y,z) => RowEdge k.source k.target a b y z

instance instDecidableKindStep (k : Six.Kind) (a b e beta : Nat) :
    Decidable (KindStep k a b e beta) := by
  unfold KindStep
  split <;> infer_instance

def KindChecked (k : Six.Kind) : Prop :=
  ∀ (a b : Fin 19) (e : Fin (if k.moving then 19 else 1)) (beta : Fin 2),
    KindStep k a b e beta

instance instDecidableKindChecked (k : Six.Kind) :
    Decidable (KindChecked k) := by
  unfold KindChecked
  infer_instance

private theorem original_kind_geometry :
    ∀ (r : Fin 2) (t : Fin 228),
    let k := Six.kindAt (Six.kindIndex r t)
    k.high=Six.high t ∧ k.moving=Six.moving t ∧ k.value=Six.value r t ∧
    k.source=Six.rowIndex r t ∧
    k.target=Six.rowIndex r (cycNext 228 (by decide) t) ∧
    Six.kindIndex r t<175 := by
  decide +kernel

theorem rank_checked_of_kind_checks
    (hc : ∀ i : Fin 175, KindChecked (Six.kindAt i.val)) (r : Fin 2) :
    RankChecked 228 (by decide) Six.high Six.moving (Six.value r)
      (Six.rank r) (Six.incoming r) := by
  intro t a b e beta
  let k := Six.kindAt (Six.kindIndex r t)
  have geometry := original_kind_geometry r t
  change k.high=Six.high t ∧ k.moving=Six.moving t ∧ k.value=Six.value r t ∧
    k.source=Six.rowIndex r t ∧
    k.target=Six.rowIndex r (cycNext 228 (by decide) t) ∧
    Six.kindIndex r t<175 at geometry
  rcases geometry with ⟨hH,hM,hU,hsource,htarget,hindex⟩
  have all := hc ⟨Six.kindIndex r t,hindex⟩
  change KindChecked k at all
  have ebound : e.val<(if k.moving then 19 else 1) := by
    simpa only [hM] using e.isLt
  have checked := all a b ⟨e.val,ebound⟩ beta
  change KindStep k a b e beta at checked
  simpa only [RankStep,RankEdge,KindStep,RowEdge,Six.rank,Six.incoming,
    hH,hM,hU,hsource,htarget] using checked

end ExistingRankCertificate
end N76UniformCapPrefixGraph
#print axioms N76UniformCapPrefixGraph.ExistingRankCertificate.rank_checked_of_kind_checks
