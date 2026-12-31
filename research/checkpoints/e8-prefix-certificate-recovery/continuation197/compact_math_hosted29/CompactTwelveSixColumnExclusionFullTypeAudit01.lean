import CompactTwelveSixColumnExclusion
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactTwelveSixPredecessor
open Rec0Rotation.CompactCutCapExtraction
open Rec0Rotation.CompactTwelveSixColumnExclusion
set_option autoImplicit false
set_option Elab.async false

example
    (u : Nat) (C : List Nat) (k : Nat)
    (hb : Bounded C) (hs : C.reverse=C) (hk : k+3≤C.length)
    (hcheck : compactCheck u C=true)
    (hhead : ∀ i : Time80, cutColumnEighty u C k i =
      if i.val%2=0 then 12 else 6) :
    ∃ e v : Block → Bit,
      cutProfileEighty u C k=incomingProfile e v ∧
      Link (liftEighty (cutProfileEighty u C k))
        (liftEighty (cutColumnEighty u C k)) (liftEighty stockProfile) :=
  actual_cut_twelve_six_predecessor u C k hb hs hk hcheck hhead

example
    (u : Fin 20) (C : List Nat) (k : Nat)
    (hb : Bounded C) (hs : C.reverse=C) (hk : k+3≤C.length)
    (hhead : ∀ i : Time80, cutColumnEighty u.val C k i =
      if i.val%2=0 then 12 else 6) :
    ¬ compactCheck u.val C=true :=
  no_compact_cut_twelve_six_column u C k hb hs hk hhead

#print axioms Rec0Rotation.CompactTwelveSixColumnExclusion.actual_cut_twelve_six_predecessor
#print axioms Rec0Rotation.CompactTwelveSixColumnExclusion.no_compact_cut_twelve_six_column
