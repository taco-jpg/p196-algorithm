import P196.OriginalForwardImage.Recognizer

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace P196.OriginalForwardImage
open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard (ready_foldPrefix stepWord_foldPrefix)

example : Type := @P196.OriginalForwardImage.SmallState

example : Option (Fin 10) → Int := @P196.OriginalForwardImage.delayValue

example : ∀ (s : SmallState),
    State := @P196.OriginalForwardImage.SmallState.decode

example : ∀ (s : State),
    Prop := @P196.OriginalForwardImage.BoundedState

example : ∀ (s : SmallState),
    BoundedState s.decode := @P196.OriginalForwardImage.SmallState.bounded

example : ∀ (s : State) (hs : BoundedState s),
    ∃ b : SmallState, b.decode = s := @P196.OriginalForwardImage.bounded_lift

example : ∀ (b : Nat) (hb : b ≤ 1),
    BoundedState (initial b) := @P196.OriginalForwardImage.bounded_initial

example : ∀ {s t : State} {q : Nat}
    (hs : BoundedState s) (he : Transition s q t),
    BoundedState t := @P196.OriginalForwardImage.bounded_transition

example : List (Option (Fin 10)) := @P196.OriginalForwardImage.smallDelays

example : ∀ (d : Option (Fin 10)),
    d ∈ smallDelays := @P196.OriginalForwardImage.smallDelays_complete

example : List SmallState := @P196.OriginalForwardImage.allSmallStates

example : ∀ (s : SmallState),
    s ∈ allSmallStates := @P196.OriginalForwardImage.allSmallStates_complete

example : ∀ (N : Nat), Type := @P196.OriginalForwardImage.ImageState

example : ∀ (N : Nat),
    List (ImageState N) := @P196.OriginalForwardImage.imageStates

example : ∀ (N : Nat) (s : ImageState N),
    s ∈ imageStates N := @P196.OriginalForwardImage.imageStates_complete

example : ∀ {N : Nat} (A : DFA N),
    ImageState N → Prop := @P196.OriginalForwardImage.imageStart

example : ∀ {N : Nat} (A : DFA N),
    ImageState N → Nat → ImageState N → Prop := @P196.OriginalForwardImage.imageStep

example : ∀ {N : Nat} (A : DFA N),
    ImageState N → Option Nat → Prop := @P196.OriginalForwardImage.imageFinal

example : ∀ {N : Nat} (A : DFA N),
    NFA (ImageState N) := @P196.OriginalForwardImage.imageNFA

example : ∀ {N : Nat} (A : DFA N),
    ImageState N → List Nat → Option Nat → Prop := @P196.OriginalForwardImage.imageMeaning

example : ∀ {N : Nat} (A : DFA N)
    {s t : ImageState N} {xs : List Nat}
    (hp : NFA.Path (imageNFA A) s xs t)
    (c : Option Nat) (hf : imageFinal A t c),
    imageMeaning A s xs c := @P196.OriginalForwardImage.image_path_sound

example : ∀ {N : Nat} {A : DFA N}
    {a : Fin N} {s : State} {xs : List Nat} {c : Option Nat}
    (hr : OutputRun A a s xs c) (b : SmallState) (hb : b.decode = s),
    ∃ t, NFA.Path (imageNFA A) (ImageState.live a b) xs t ∧
      imageFinal A t c := @P196.OriginalForwardImage.image_run_complete

example : ∀ {N : Nat} (A : DFA N) (v : Word),
    (imageNFA A).accepts v ↔ OutputRelation A v := @P196.OriginalForwardImage.imageNFA_accepts

example : ∀ (N : Nat) (A : DFA N),
    ∃ K : Nat, ∃ B : DFA K, ∀ v : Word,
      B.accepts v ↔
        ∃ w : Word, Ready w ∧ A.accepts w ∧ v = stepWord w := @P196.OriginalForwardImage.exists_forward_image

end P196.OriginalForwardImage

#print axioms P196.OriginalForwardImage.SmallState.bounded
#print axioms P196.OriginalForwardImage.bounded_lift
#print axioms P196.OriginalForwardImage.bounded_initial
#print axioms P196.OriginalForwardImage.bounded_transition
#print axioms P196.OriginalForwardImage.allSmallStates_complete
#print axioms P196.OriginalForwardImage.imageStates_complete
#print axioms P196.OriginalForwardImage.image_path_sound
#print axioms P196.OriginalForwardImage.image_run_complete
#print axioms P196.OriginalForwardImage.imageNFA_accepts
#print axioms P196.OriginalForwardImage.exists_forward_image
