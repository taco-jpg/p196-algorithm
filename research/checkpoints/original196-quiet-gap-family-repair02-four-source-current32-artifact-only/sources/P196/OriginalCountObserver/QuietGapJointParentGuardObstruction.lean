import P196.OriginalCountObserver.QuietGapResidueParentGuard

/-!
Two exact selected-parent observations do not determine the common successor.
Every witness below has an arbitrary common zero suffix after four fixed zeros.
The complete raw depth-two signatures remain different. No H10 or literal196
membership is asserted for the alternative words.
-/
namespace P196.OriginalCountObserver.QuietGapJointParentGuardObstruction

open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.CorrelatedPredecessorEquality
open P196.OriginalCountObserver.WeightedPrefixComputation
open P196.OriginalCountObserver.RawPrefixProjection
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.StageThirtyThreeCompactMachine
  (physical residueObserver full_base_refines_residue)
open P196.OriginalCountObserver.FirstHit89QuietGapFamily (family)
open P196.OriginalCountObserver.QuietGapResidueParentGuard (residueParent)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

deriving instance DecidableEq for Node

def withZeros (w : Word) (k : Nat) : Word :=
  ⟨w.pairs ++ List.replicate k 0, w.center⟩

private def wordA : Word := ⟨[4, 4, 0, 11, 10, 9, 9, 9, 10, 11, 0, 4, 4, 0, 0, 0, 0], some 0⟩

private def wordQ : Word := ⟨[4, 4, 0, 11, 10, 9, 9, 9, 10, 11, 4, 4, 0, 0, 0, 0, 0], some 0⟩

private def wordR : Word := ⟨[17, 0, 1, 11, 0, 0, 0, 0, 2, 1, 8, 0, 0, 0, 0, 0, 0], none⟩

private def wordS : Word := ⟨[17, 0, 1, 2, 0, 0, 0, 0, 11, 10, 0, 17, 0, 0, 0, 0, 0], none⟩

private def wordV : Word := ⟨[8, 8, 1, 3, 2, 0, 0, 0, 2, 3, 9, 8, 0, 0, 0, 0, 0], some 0⟩

private def wordE : Word := residueParent 4
private def wordT : Word := family 4

def oddAnchor (k : Nat) : Word := withZeros wordA k
def oddAlternative (k : Nat) : Word := withZeros wordQ k
def evenAlternative (k : Nat) : Word := withZeros wordR k
def separatingParent (k : Nat) : Word := withZeros wordS k
def alternative (k : Nat) : Word := withZeros wordV k

private theorem family_tail (k : Nat) :
    family (4 + k) = withZeros wordT k := by
  change (⟨[8,8,1,3,2,0,0,0,2,3,1,8,8] ++
      List.replicate (4+k) 0, some 0⟩ : Word) =
    ⟨([8,8,1,3,2,0,0,0,2,3,1,8,8] ++ List.replicate 4 0) ++
      List.replicate k 0, some 0⟩
  rw [← List.replicate_append_replicate (n := 4) (m := k) (a := 0),
    List.append_assoc]

private theorem residue_parent_tail (k : Nat) :
    residueParent (4 + k) = withZeros wordE k := by
  change (⟨[17,0,10,2,0,0,0,0,11,1,0,8,0] ++
      List.replicate (4+k) 0, none⟩ : Word) =
    ⟨([17,0,10,2,0,0,0,0,11,1,0,8,0] ++ List.replicate 4 0) ++
      List.replicate k 0, none⟩
  rw [← List.replicate_append_replicate (n := 4) (m := k) (a := 0),
    List.append_assoc]

private def idx (n : Nat) : Fin BaseSize :=
  ⟨n % BaseSize, Nat.mod_lt _ (by decide)⟩

private def sameMembers {α : Type} [DecidableEq α]
    (xs ys : List α) : Bool :=
  xs.all (fun x => decide (x ∈ ys)) &&
    ys.all (fun y => decide (y ∈ xs))

private theorem sameMembers_iff {α : Type} [DecidableEq α]
    (xs ys : List α) :
    sameMembers xs ys = true ↔ ∀ z, z ∈ xs ↔ z ∈ ys := by
  simp only [sameMembers, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hxy, hyx⟩ z
    exact ⟨hxy z, hyx z⟩
  · intro h
    exact ⟨fun z hz => (h z).mp hz, fun z hz => (h z).mpr hz⟩

private def fullLayer0 : List (Node BaseSize BaseSize) := initialLayer fullBase fullBase

private def fullLayer1 : List (Node BaseSize BaseSize) :=
  [.echo (idx 17287327),
   .live (idx 13000951) (physical 2),
   .live (idx 55860791) (physical 11),
   .live (idx 55860791) (physical 12)]

private def fullLayer2 : List (Node BaseSize BaseSize) :=
  [.echo (idx 17293684),
   .live (idx 81579202) (physical 2),
   .live (idx 283010273) (physical 25),
   .live (idx 283010273) (physical 26),
   .live (idx 321589676) (physical 44),
   .done (idx 55860791) (some 0)]

private def fullLayer3 : List (Node BaseSize BaseSize) :=
  [.echo (idx 17293684),
   .live (idx 8722132) (physical 2),
   .live (idx 283000154) (physical 25),
   .live (idx 283000154) (physical 26),
   .live (idx 321616985) (physical 44),
   .done (idx 283010273) (some 0)]

private def fullLayer4 : List (Node BaseSize BaseSize) :=
  [.echo (idx 115860625),
   .live (idx 90151990) (physical 3)]

private def fullLayer5 : List (Node BaseSize BaseSize) :=
  [.echo (idx 115867519),
   .live (idx 124454218) (physical 23)]

private def fullLayer6 : List (Node BaseSize BaseSize) :=
  [.echo (idx 115882963),
   .live (idx 471625654) (physical 2),
   .live (idx 510194254) (physical 23)]

private def fullLayer7 : List (Node BaseSize BaseSize) :=
  [.echo (idx 115913257),
   .live (idx 471572788) (physical 2),
   .live (idx 1307323213) (physical 3),
   .live (idx 510209698) (physical 23)]

private def fullLayer8 : List (Node BaseSize BaseSize) :=
  [.echo (idx 115939987),
   .live (idx 471669313) (physical 2),
   .live (idx 1307295592) (physical 3),
   .live (idx 510242368) (physical 23),
   .live (idx 450219970) (physical 24)]

private def fullLayer9 : List (Node BaseSize BaseSize) :=
  [.echo (idx 115939990),
   .live (idx 471586303) (physical 2),
   .live (idx 471688618) (physical 3),
   .live (idx 124456447) (physical 23),
   .live (idx 124454218) (physical 24)]

private def fullLayer10 : List (Node BaseSize BaseSize) :=
  [.echo (idx 115940056),
   .live (idx 471597622) (physical 2),
   .live (idx 471603115) (physical 3),
   .live (idx 124438957) (physical 23),
   .live (idx 124516324) (physical 24)]

private def fullLayer11 : List (Node BaseSize BaseSize) :=
  [.echo (idx 463067122),
   .live (idx 497307724) (physical 2),
   .live (idx 441612979) (physical 23),
   .live (idx 510188347) (physical 24)]

private def fullLayer12 : List (Node BaseSize BaseSize) :=
  [.echo (idx 463087165),
   .live (idx 1320178075) (physical 2),
   .live (idx 497315368) (physical 3),
   .live (idx 441638410) (physical 24)]

private def fullLayer13 : List (Node BaseSize BaseSize) :=
  [.echo (idx 463067089),
   .live (idx 1320180511) (physical 2),
   .live (idx 1251588838) (physical 23),
   .live (idx 441627217) (physical 24)]

private def fullLayer14 : List (Node BaseSize BaseSize) :=
  [.echo (idx 463099759),
   .live (idx 497289739) (physical 2),
   .live (idx 1268795977) (physical 24)]

private def fullLayer15 : List (Node BaseSize BaseSize) :=
  [.echo (idx 493082383),
   .live (idx 1311609625) (physical 2),
   .live (idx 501574942) (physical 3),
   .live (idx 445897870) (physical 23),
   .live (idx 514473799) (physical 24)]

private def fullLayer16 : List (Node BaseSize BaseSize) :=
  [.echo (idx 463082533),
   .live (idx 1320177541) (physical 2),
   .live (idx 497315428) (physical 3),
   .live (idx 1251574285) (physical 23),
   .live (idx 441638503) (physical 24)]

private def fullLayer17 : List (Node BaseSize BaseSize) :=
  [.echo (idx 463067089),
   .live (idx 497324191) (physical 2),
   .live (idx 441589648) (physical 23),
   .live (idx 1268769247) (physical 24)]

private def fullLayer18 : List (Node BaseSize BaseSize) :=
  [.echo (idx 73003775),
   .live (idx 34431499) (physical 3)]

private def fullLayer19 : List (Node BaseSize BaseSize) :=
  [.echo (idx 407295983),
   .live (idx 175865290) (physical 23)]

private def fullLayer20 : List (Node BaseSize BaseSize) :=
  [.echo (idx 398717468),
   .live (idx 595865002) (physical 3)]

private def fullLayer21 : List (Node BaseSize BaseSize) :=
  [.echo (idx 364438694),
   .live (idx 180167554) (physical 23)]

private def fullLayer22 : List (Node BaseSize BaseSize) :=
  [.echo (idx 407285681)]

private def fullLayer23 : List (Node BaseSize BaseSize) :=
  [.echo (idx 407285696)]

private def fullLayer24 : List (Node BaseSize BaseSize) :=
  [.echo (idx 377285777)]

private def fullLayer25 : List (Node BaseSize BaseSize) :=
  [.echo (idx 385857248)]

private def fullLayer26 : List (Node BaseSize BaseSize) :=
  [.echo (idx 407285777)]

private def fullLayer27 : List (Node BaseSize BaseSize) :=
  [.echo (idx 1105856486)]

private def fullLayer28 : List (Node BaseSize BaseSize) :=
  [.echo (idx 407285753)]

private def fullLayer29 : List (Node BaseSize BaseSize) :=
  [.echo (idx 407285756)]

private def fullLayer30 : List (Node BaseSize BaseSize) :=
  [.echo (idx 385860641),
   .live (idx 578717596) (physical 2)]

private def fullLayer31 : List (Node BaseSize BaseSize) :=
  [.echo (idx 377288981),
   .live (idx 1384430938) (physical 3)]

private def fullLayer32 : List (Node BaseSize BaseSize) :=
  [.echo (idx 407295791),
   .live (idx 175867570) (physical 23)]

private def fullLayer33 : List (Node BaseSize BaseSize) :=
  [.echo (idx 407285684)]

private def fullLayer34 : List (Node BaseSize BaseSize) :=
  [.echo (idx 407285693)]

private def fullLayer35 : List (Node BaseSize BaseSize) :=
  [.echo (idx 364428665)]

private def fullLayer36 : List (Node BaseSize BaseSize) :=
  [.echo (idx 385857230)]

private def fullLayer37 : List (Node BaseSize BaseSize) :=
  [.echo (idx 1105856483)]

private def fullLayer38 : List (Node BaseSize BaseSize) :=
  [.echo (idx 364432154),
   .live (idx 1367287954) (physical 2)]

private def fullLayer39 : List (Node BaseSize BaseSize) :=
  [.echo (idx 407289251),
   .live (idx 1363009090) (physical 2)]

private def fullLayer40 : List (Node BaseSize BaseSize) :=
  [.echo (idx 407289254),
   .live (idx 1362998977) (physical 2)]

private def fullLayer41 : List (Node BaseSize BaseSize) :=
  [.echo (idx 407289251),
   .live (idx 1362998992) (physical 2)]

private def fullLayer42 : List (Node BaseSize BaseSize) :=
  [.echo (idx 377289050),
   .live (idx 1384427689) (physical 3)]

private def fullLayer43 : List (Node BaseSize BaseSize) :=
  [.echo (idx 398724464),
   .live (idx 197285920) (physical 23)]

private def fullLayer44 : List (Node BaseSize BaseSize) :=
  [.echo (idx 407285789)]

private def fullLayer45 : List (Node BaseSize BaseSize) :=
  [.echo (idx 73000358)]

private def fullLayer46 : List (Node BaseSize BaseSize) :=
  [.echo (idx 407285738)]

private theorem full_move_0 :
    LayerStep fullBase fullBase fullLayer0 4 fullLayer1 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_1 :
    LayerStep fullBase fullBase fullLayer1 4 fullLayer2 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_2 :
    LayerStep fullBase fullBase fullLayer2 0 fullLayer3 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_3 :
    LayerStep fullBase fullBase fullLayer3 11 fullLayer4 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_4 :
    LayerStep fullBase fullBase fullLayer4 10 fullLayer5 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_5 :
    LayerStep fullBase fullBase fullLayer5 9 fullLayer6 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_6 :
    LayerStep fullBase fullBase fullLayer6 9 fullLayer7 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_7 :
    LayerStep fullBase fullBase fullLayer7 9 fullLayer8 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_8 :
    LayerStep fullBase fullBase fullLayer8 10 fullLayer9 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_9 :
    LayerStep fullBase fullBase fullLayer9 11 fullLayer10 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_10 :
    LayerStep fullBase fullBase fullLayer10 0 fullLayer11 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_11 :
    LayerStep fullBase fullBase fullLayer11 4 fullLayer12 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_12 :
    LayerStep fullBase fullBase fullLayer12 4 fullLayer13 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_13 :
    LayerStep fullBase fullBase fullLayer13 0 fullLayer14 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_14 :
    LayerStep fullBase fullBase fullLayer14 0 fullLayer14 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_15 :
    LayerStep fullBase fullBase fullLayer10 4 fullLayer15 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_16 :
    LayerStep fullBase fullBase fullLayer15 4 fullLayer16 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_17 :
    LayerStep fullBase fullBase fullLayer16 0 fullLayer17 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_18 :
    LayerStep fullBase fullBase fullLayer17 0 fullLayer14 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_19 :
    LayerStep fullBase fullBase fullLayer0 17 fullLayer18 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_20 :
    LayerStep fullBase fullBase fullLayer18 0 fullLayer19 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_21 :
    LayerStep fullBase fullBase fullLayer19 10 fullLayer20 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_22 :
    LayerStep fullBase fullBase fullLayer20 2 fullLayer21 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_23 :
    LayerStep fullBase fullBase fullLayer21 0 fullLayer22 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_24 :
    LayerStep fullBase fullBase fullLayer22 0 fullLayer23 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_25 :
    LayerStep fullBase fullBase fullLayer23 0 fullLayer22 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_26 :
    LayerStep fullBase fullBase fullLayer23 11 fullLayer24 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_27 :
    LayerStep fullBase fullBase fullLayer24 1 fullLayer25 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_28 :
    LayerStep fullBase fullBase fullLayer25 0 fullLayer26 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_29 :
    LayerStep fullBase fullBase fullLayer26 8 fullLayer27 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_30 :
    LayerStep fullBase fullBase fullLayer27 0 fullLayer28 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_31 :
    LayerStep fullBase fullBase fullLayer28 0 fullLayer29 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_32 :
    LayerStep fullBase fullBase fullLayer29 0 fullLayer28 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_33 :
    LayerStep fullBase fullBase fullLayer19 1 fullLayer30 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_34 :
    LayerStep fullBase fullBase fullLayer30 11 fullLayer31 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_35 :
    LayerStep fullBase fullBase fullLayer31 0 fullLayer32 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_36 :
    LayerStep fullBase fullBase fullLayer32 0 fullLayer33 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_37 :
    LayerStep fullBase fullBase fullLayer33 0 fullLayer34 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_38 :
    LayerStep fullBase fullBase fullLayer34 0 fullLayer33 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_39 :
    LayerStep fullBase fullBase fullLayer33 2 fullLayer35 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_40 :
    LayerStep fullBase fullBase fullLayer35 1 fullLayer36 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_41 :
    LayerStep fullBase fullBase fullLayer36 8 fullLayer37 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_42 :
    LayerStep fullBase fullBase fullLayer37 0 fullLayer29 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_43 :
    LayerStep fullBase fullBase fullLayer30 2 fullLayer38 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_44 :
    LayerStep fullBase fullBase fullLayer38 0 fullLayer39 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_45 :
    LayerStep fullBase fullBase fullLayer39 0 fullLayer40 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_46 :
    LayerStep fullBase fullBase fullLayer40 0 fullLayer41 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_47 :
    LayerStep fullBase fullBase fullLayer41 0 fullLayer40 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_48 :
    LayerStep fullBase fullBase fullLayer40 11 fullLayer42 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_49 :
    LayerStep fullBase fullBase fullLayer42 10 fullLayer43 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_50 :
    LayerStep fullBase fullBase fullLayer43 0 fullLayer44 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_51 :
    LayerStep fullBase fullBase fullLayer44 17 fullLayer45 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_52 :
    LayerStep fullBase fullBase fullLayer45 0 fullLayer46 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem full_move_53 :
    LayerStep fullBase fullBase fullLayer46 0 fullLayer46 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem certificate_A :
    PrefixCertificate fullBase fullBase wordA.pairs fullLayer14 := by
  refine ⟨fullLayer0, initialLayer_exact fullBase fullBase, ?_⟩
  apply LayerRun.cons full_move_0
  apply LayerRun.cons full_move_1
  apply LayerRun.cons full_move_2
  apply LayerRun.cons full_move_3
  apply LayerRun.cons full_move_4
  apply LayerRun.cons full_move_5
  apply LayerRun.cons full_move_6
  apply LayerRun.cons full_move_7
  apply LayerRun.cons full_move_8
  apply LayerRun.cons full_move_9
  apply LayerRun.cons full_move_10
  apply LayerRun.cons full_move_11
  apply LayerRun.cons full_move_12
  apply LayerRun.cons full_move_13
  apply LayerRun.cons full_move_14
  apply LayerRun.cons full_move_14
  apply LayerRun.cons full_move_14
  exact LayerRun.nil _

private theorem certificate_Q :
    PrefixCertificate fullBase fullBase wordQ.pairs fullLayer14 := by
  refine ⟨fullLayer0, initialLayer_exact fullBase fullBase, ?_⟩
  apply LayerRun.cons full_move_0
  apply LayerRun.cons full_move_1
  apply LayerRun.cons full_move_2
  apply LayerRun.cons full_move_3
  apply LayerRun.cons full_move_4
  apply LayerRun.cons full_move_5
  apply LayerRun.cons full_move_6
  apply LayerRun.cons full_move_7
  apply LayerRun.cons full_move_8
  apply LayerRun.cons full_move_9
  apply LayerRun.cons full_move_15
  apply LayerRun.cons full_move_16
  apply LayerRun.cons full_move_17
  apply LayerRun.cons full_move_18
  apply LayerRun.cons full_move_14
  apply LayerRun.cons full_move_14
  apply LayerRun.cons full_move_14
  exact LayerRun.nil _

private theorem certificate_E :
    PrefixCertificate fullBase fullBase wordE.pairs fullLayer28 := by
  refine ⟨fullLayer0, initialLayer_exact fullBase fullBase, ?_⟩
  apply LayerRun.cons full_move_19
  apply LayerRun.cons full_move_20
  apply LayerRun.cons full_move_21
  apply LayerRun.cons full_move_22
  apply LayerRun.cons full_move_23
  apply LayerRun.cons full_move_24
  apply LayerRun.cons full_move_25
  apply LayerRun.cons full_move_24
  apply LayerRun.cons full_move_26
  apply LayerRun.cons full_move_27
  apply LayerRun.cons full_move_28
  apply LayerRun.cons full_move_29
  apply LayerRun.cons full_move_30
  apply LayerRun.cons full_move_31
  apply LayerRun.cons full_move_32
  apply LayerRun.cons full_move_31
  apply LayerRun.cons full_move_32
  exact LayerRun.nil _

private theorem certificate_R :
    PrefixCertificate fullBase fullBase wordR.pairs fullLayer28 := by
  refine ⟨fullLayer0, initialLayer_exact fullBase fullBase, ?_⟩
  apply LayerRun.cons full_move_19
  apply LayerRun.cons full_move_20
  apply LayerRun.cons full_move_33
  apply LayerRun.cons full_move_34
  apply LayerRun.cons full_move_35
  apply LayerRun.cons full_move_36
  apply LayerRun.cons full_move_37
  apply LayerRun.cons full_move_38
  apply LayerRun.cons full_move_39
  apply LayerRun.cons full_move_40
  apply LayerRun.cons full_move_41
  apply LayerRun.cons full_move_42
  apply LayerRun.cons full_move_32
  apply LayerRun.cons full_move_31
  apply LayerRun.cons full_move_32
  apply LayerRun.cons full_move_31
  apply LayerRun.cons full_move_32
  exact LayerRun.nil _

private theorem certificate_S :
    PrefixCertificate fullBase fullBase wordS.pairs fullLayer46 := by
  refine ⟨fullLayer0, initialLayer_exact fullBase fullBase, ?_⟩
  apply LayerRun.cons full_move_19
  apply LayerRun.cons full_move_20
  apply LayerRun.cons full_move_33
  apply LayerRun.cons full_move_43
  apply LayerRun.cons full_move_44
  apply LayerRun.cons full_move_45
  apply LayerRun.cons full_move_46
  apply LayerRun.cons full_move_47
  apply LayerRun.cons full_move_48
  apply LayerRun.cons full_move_49
  apply LayerRun.cons full_move_50
  apply LayerRun.cons full_move_51
  apply LayerRun.cons full_move_52
  apply LayerRun.cons full_move_53
  apply LayerRun.cons full_move_53
  apply LayerRun.cons full_move_53
  apply LayerRun.cons full_move_53
  exact LayerRun.nil _

private theorem odd_observation_zero :
    observation inner wordQ = observation inner wordA :=
  counted_prefix_observation_eq fullBase fullBase wordQ wordA rfl
    (prefix_eq_of_certificates fullBase fullBase wordQ wordA
      fullLayer14 certificate_Q certificate_A rfl)

private theorem even_observation_zero :
    observation inner wordR = observation inner wordE :=
  counted_prefix_observation_eq fullBase fullBase wordR wordE rfl
    (prefix_eq_of_certificates fullBase fullBase wordR wordE
      fullLayer28 certificate_R certificate_E rfl)

private theorem observation_tail {N : Nat} (M : DFA N)
    (v w : Word) (k : Nat) (h : observation M v = observation M w) :
    observation M (withZeros v k) = observation M (withZeros w k) := by
  apply Prod.ext
  · change M.run M.start (v.pairs ++ List.replicate k 0) =
      M.run M.start (w.pairs ++ List.replicate k 0)
    rw [DFA.run_append, DFA.run_append]
    exact congrArg (fun s => M.run s (List.replicate k 0)) (congrArg Prod.fst h)
  · change v.center = w.center
    have hc : v.center = w.center :=
      congrArg (fun z : Fin N × Option Nat => z.2) h
    exact hc

theorem joint_parent_observations (k : Nat) :
    observation inner (oddAlternative k) = observation inner (oddAnchor k) ∧
    observation inner (evenAlternative k) =
      observation inner (residueParent (4+k)) := by
  constructor
  · exact observation_tail inner wordQ wordA k odd_observation_zero
  · rw [residue_parent_tail]
    exact observation_tail inner wordR wordE k even_observation_zero

private def quiet (b : Nat) : State :=
  ⟨b,0,0,if b = 0 then -1 else 0,true⟩

private theorem quiet_edge (b : Nat) :
    Transition (quiet b) 0 (quiet b) := by
  simp [Transition,nextState,quiet]

private theorem quiet_emit (b : Nat) :
    emit (quiet b) 0 0 = 0 := by
  by_cases hb : b = 0 <;> simp [emit,quiet,hb]

private theorem quiet_path (b k : Nat) :
    PairPath (quiet b) (List.replicate k 0) (List.replicate k 0) (quiet b) := by
  induction k with
  | zero => exact PairPath.nil _
  | succ k ih =>
    have h := PairPath.cons (quiet_edge b) ih
    change PairPath (quiet b) (0 :: List.replicate k 0)
      (emit (quiet b) 0 0 :: List.replicate k 0) (quiet b) at h
    simpa only [List.replicate_succ, quiet_emit] using h

private theorem path_append {s t u : State} {xs ys zs ws : List Nat}
    (h : PairPath s xs ys t) (h' : PairPath t zs ws u) :
    PairPath s (xs ++ zs) (ys ++ ws) u := by
  induction h with
  | nil _ => exact h'
  | cons he ht ih => exact PairPath.cons he (ih h')

private theorem path_A :
    PairPath (initial 0) wordA.pairs wordT.pairs (quiet 0) := by
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  exact PairPath.nil _

private theorem path_Q :
    PairPath (initial 0) wordQ.pairs wordV.pairs (quiet 0) := by
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  exact PairPath.nil _

private theorem path_R :
    PairPath (initial 1) wordR.pairs wordV.pairs (quiet 1) := by
  apply PairPath.cons (t := ⟨1, 1, 0, 7, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 1, 2, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 0, 1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 2, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 8, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  exact PairPath.nil _

private theorem path_S :
    PairPath (initial 1) wordS.pairs wordT.pairs (quiet 1) := by
  apply PairPath.cons (t := ⟨1, 1, 0, 7, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 2, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 1, 1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 1, 2, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 1, 1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 0, 7, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  exact PairPath.nil _

private theorem padded_edge (b : Nat) (hb : b ≤ 1) (v w : Word)
    (hp : PairPath (initial b) v.pairs w.pairs (quiet b))
    (ht : Terminal (quiet b) v.center)
    (he : terminalExtra (quiet b) v.center = none)
    (hc : terminalCenter (quiet b) v.center = w.center) (k : Nat) :
    Ready (withZeros v k) ∧ stepWord (withZeros v k) = withZeros w k := by
  have h := pairPath_semantics b hb
    (v.pairs ++ List.replicate k 0) (w.pairs ++ List.replicate k 0)
    (quiet b) v.center (path_append hp (quiet_path b k)) ht
  simpa only [withZeros, he, hc, Option.toList_none, List.append_nil] using h

theorem original_joint_edges (k : Nat) :
    (Ready (oddAnchor k) ∧ stepWord (oddAnchor k) = family (4+k)) ∧
    (Ready (oddAlternative k) ∧ stepWord (oddAlternative k) = alternative k) ∧
    (Ready (evenAlternative k) ∧ stepWord (evenAlternative k) = alternative k) ∧
    (Ready (separatingParent k) ∧
      stepWord (separatingParent k) = family (4+k)) := by
  rw [family_tail]
  exact ⟨padded_edge 0 (by decide) wordA wordT path_A
      (by decide) (by decide) (by decide) k,
    padded_edge 0 (by decide) wordQ wordV path_Q
      (by decide) (by decide) (by decide) k,
    padded_edge 1 (by decide) wordR wordV path_R
      (by decide) (by decide) (by decide) k,
    padded_edge 1 (by decide) wordS wordT path_S
      (by decide) (by decide) (by decide) k⟩

theorem exact_counts_and_centers (k : Nat) :
    (oddAnchor k).pairs.length = 17+k ∧
    (oddAlternative k).pairs.length = 17+k ∧
    (evenAlternative k).pairs.length = 17+k ∧
    (alternative k).pairs.length = 17+k ∧
    (oddAlternative k).center = some 0 ∧
    (evenAlternative k).center = none ∧
    (alternative k).center = some 0 := by
  simp [oddAnchor,oddAlternative,evenAlternative,alternative,withZeros,
    wordA,wordQ,wordR,wordV]
  omega

private theorem base_move_0 :
    fullBase.step (idx 0) 8 = idx 34431499 := by decide +kernel

private theorem base_move_1 :
    fullBase.step (idx 34431499) 8 = idx 98722141 := by decide +kernel

private theorem base_move_2 :
    fullBase.step (idx 98722141) 1 = idx 98722474 := by decide +kernel

private theorem base_move_3 :
    fullBase.step (idx 98722474) 3 = idx 98726140 := by decide +kernel

private theorem base_move_4 :
    fullBase.step (idx 98726140) 2 = idx 98725606 := by decide +kernel

private theorem base_move_5 :
    fullBase.step (idx 98725606) 0 = idx 98725606 := by decide +kernel

private theorem base_move_6 :
    fullBase.step (idx 98725606) 2 = idx 98726272 := by decide +kernel

private theorem base_move_7 :
    fullBase.step (idx 98726272) 3 = idx 98725774 := by decide +kernel

private theorem base_move_8 :
    fullBase.step (idx 98725774) 1 = idx 98721943 := by decide +kernel

private theorem base_move_9 :
    fullBase.step (idx 98721943) 8 = idx 98724310 := by decide +kernel

private theorem base_move_10 :
    fullBase.step (idx 98724310) 8 = idx 98722174 := by decide +kernel

private theorem base_move_11 :
    fullBase.step (idx 98722174) 0 = idx 98722174 := by decide +kernel

private theorem base_move_12 :
    fullBase.step (idx 98725774) 9 = idx 98743318 := by decide +kernel

private theorem base_move_13 :
    fullBase.step (idx 98743318) 8 = idx 98774446 := by decide +kernel

private theorem base_move_14 :
    fullBase.step (idx 98774446) 0 = idx 98748607 := by decide +kernel

private theorem base_move_15 :
    fullBase.step (idx 98748607) 0 = idx 98722174 := by decide +kernel

private theorem base_run_T :
    fullBase.run fullBase.start wordT.pairs = idx 98722174 := by
  change fullBase.run (idx 0) [8, 8, 1, 3, 2, 0, 0, 0, 2, 3, 1, 8, 8, 0, 0, 0, 0] = _
  change fullBase.run (fullBase.step (idx 0) 8) [8, 1, 3, 2, 0, 0, 0, 2, 3, 1, 8, 8, 0, 0, 0, 0] = _
  rw [base_move_0]
  change fullBase.run (fullBase.step (idx 34431499) 8) [1, 3, 2, 0, 0, 0, 2, 3, 1, 8, 8, 0, 0, 0, 0] = _
  rw [base_move_1]
  change fullBase.run (fullBase.step (idx 98722141) 1) [3, 2, 0, 0, 0, 2, 3, 1, 8, 8, 0, 0, 0, 0] = _
  rw [base_move_2]
  change fullBase.run (fullBase.step (idx 98722474) 3) [2, 0, 0, 0, 2, 3, 1, 8, 8, 0, 0, 0, 0] = _
  rw [base_move_3]
  change fullBase.run (fullBase.step (idx 98726140) 2) [0, 0, 0, 2, 3, 1, 8, 8, 0, 0, 0, 0] = _
  rw [base_move_4]
  change fullBase.run (fullBase.step (idx 98725606) 0) [0, 0, 2, 3, 1, 8, 8, 0, 0, 0, 0] = _
  rw [base_move_5]
  change fullBase.run (fullBase.step (idx 98725606) 0) [0, 2, 3, 1, 8, 8, 0, 0, 0, 0] = _
  rw [base_move_5]
  change fullBase.run (fullBase.step (idx 98725606) 0) [2, 3, 1, 8, 8, 0, 0, 0, 0] = _
  rw [base_move_5]
  change fullBase.run (fullBase.step (idx 98725606) 2) [3, 1, 8, 8, 0, 0, 0, 0] = _
  rw [base_move_6]
  change fullBase.run (fullBase.step (idx 98726272) 3) [1, 8, 8, 0, 0, 0, 0] = _
  rw [base_move_7]
  change fullBase.run (fullBase.step (idx 98725774) 1) [8, 8, 0, 0, 0, 0] = _
  rw [base_move_8]
  change fullBase.run (fullBase.step (idx 98721943) 8) [8, 0, 0, 0, 0] = _
  rw [base_move_9]
  change fullBase.run (fullBase.step (idx 98724310) 8) [0, 0, 0, 0] = _
  rw [base_move_10]
  change fullBase.run (fullBase.step (idx 98722174) 0) [0, 0, 0] = _
  rw [base_move_11]
  change fullBase.run (fullBase.step (idx 98722174) 0) [0, 0] = _
  rw [base_move_11]
  change fullBase.run (fullBase.step (idx 98722174) 0) [0] = _
  rw [base_move_11]
  change fullBase.run (fullBase.step (idx 98722174) 0) [] = _
  rw [base_move_11]
  rfl

private theorem base_run_V :
    fullBase.run fullBase.start wordV.pairs = idx 98722174 := by
  change fullBase.run (idx 0) [8, 8, 1, 3, 2, 0, 0, 0, 2, 3, 9, 8, 0, 0, 0, 0, 0] = _
  change fullBase.run (fullBase.step (idx 0) 8) [8, 1, 3, 2, 0, 0, 0, 2, 3, 9, 8, 0, 0, 0, 0, 0] = _
  rw [base_move_0]
  change fullBase.run (fullBase.step (idx 34431499) 8) [1, 3, 2, 0, 0, 0, 2, 3, 9, 8, 0, 0, 0, 0, 0] = _
  rw [base_move_1]
  change fullBase.run (fullBase.step (idx 98722141) 1) [3, 2, 0, 0, 0, 2, 3, 9, 8, 0, 0, 0, 0, 0] = _
  rw [base_move_2]
  change fullBase.run (fullBase.step (idx 98722474) 3) [2, 0, 0, 0, 2, 3, 9, 8, 0, 0, 0, 0, 0] = _
  rw [base_move_3]
  change fullBase.run (fullBase.step (idx 98726140) 2) [0, 0, 0, 2, 3, 9, 8, 0, 0, 0, 0, 0] = _
  rw [base_move_4]
  change fullBase.run (fullBase.step (idx 98725606) 0) [0, 0, 2, 3, 9, 8, 0, 0, 0, 0, 0] = _
  rw [base_move_5]
  change fullBase.run (fullBase.step (idx 98725606) 0) [0, 2, 3, 9, 8, 0, 0, 0, 0, 0] = _
  rw [base_move_5]
  change fullBase.run (fullBase.step (idx 98725606) 0) [2, 3, 9, 8, 0, 0, 0, 0, 0] = _
  rw [base_move_5]
  change fullBase.run (fullBase.step (idx 98725606) 2) [3, 9, 8, 0, 0, 0, 0, 0] = _
  rw [base_move_6]
  change fullBase.run (fullBase.step (idx 98726272) 3) [9, 8, 0, 0, 0, 0, 0] = _
  rw [base_move_7]
  change fullBase.run (fullBase.step (idx 98725774) 9) [8, 0, 0, 0, 0, 0] = _
  rw [base_move_12]
  change fullBase.run (fullBase.step (idx 98743318) 8) [0, 0, 0, 0, 0] = _
  rw [base_move_13]
  change fullBase.run (fullBase.step (idx 98774446) 0) [0, 0, 0, 0] = _
  rw [base_move_14]
  change fullBase.run (fullBase.step (idx 98748607) 0) [0, 0, 0] = _
  rw [base_move_15]
  change fullBase.run (fullBase.step (idx 98722174) 0) [0, 0] = _
  rw [base_move_11]
  change fullBase.run (fullBase.step (idx 98722174) 0) [0] = _
  rw [base_move_11]
  change fullBase.run (fullBase.step (idx 98722174) 0) [] = _
  rw [base_move_11]
  rfl

private theorem base_observation_zero :
    observation fullBase wordV = observation fullBase wordT := by
  change (fullBase.run fullBase.start wordV.pairs,some 0) =
    (fullBase.run fullBase.start wordT.pairs,some 0)
  rw [base_run_V,base_run_T]

private theorem carry_observation_zero :
    CarryParityFactor.prefixState wordV =
      CarryParityFactor.prefixState wordT := by decide

theorem successor_base_and_carry (k : Nat) :
    observation fullBase (alternative k) =
      observation fullBase (family (4+k)) ∧
    CarryParityFactor.prefixState (alternative k) =
      CarryParityFactor.prefixState (family (4+k)) := by
  rw [family_tail]
  constructor
  · exact observation_tail fullBase wordV wordT k base_observation_zero
  · change (wordV.pairs ++ List.replicate k 0).foldl CarryParityFactor.next 0 =
      (wordT.pairs ++ List.replicate k 0).foldl CarryParityFactor.next 0
    rw [List.foldl_append,List.foldl_append]
    exact congrArg
      (fun s : Fin 8 => (List.replicate k 0).foldl CarryParityFactor.next s)
      carry_observation_zero

private theorem layer_append {B P : Nat} (A : DFA B) (M : DFA P)
    {u v z : List (Node B P)} {xs ys : List Nat}
    (h : LayerRun A M u xs v) (h' : LayerRun A M v ys z) :
    LayerRun A M u (xs ++ ys) z := by
  induction h with
  | nil _ => exact h'
  | cons he ht ih => exact LayerRun.cons he (ih h')

private theorem certificate_append {B P : Nat} (A : DFA B) (M : DFA P)
    {xs ys : List Nat} {u v : List (Node B P)}
    (h : PrefixCertificate A M xs u) (h' : LayerRun A M u ys v) :
    PrefixCertificate A M (xs ++ ys) v := by
  obtain ⟨z,hz,hr⟩ := h
  exact ⟨z,hz,layer_append A M hr h'⟩

private theorem separating_zero_run (k : Nat) :
    LayerRun fullBase fullBase fullLayer46
      (List.replicate k 0) fullLayer46 := by
  induction k with
  | zero => exact LayerRun.nil _
  | succ k ih =>
    simpa only [List.replicate_succ] using
      (LayerRun.cons full_move_53 ih)

def separatingLayer : List (Node BaseSize BaseSize) :=
  [.echo ⟨407285738, by decide⟩]

theorem separating_parent_complete_prefix (k : Nat) :
    PrefixCertificate fullBase fullBase
      (separatingParent k).pairs separatingLayer ∧
    PairPath (initial 1) (separatingParent k).pairs (family (4+k)).pairs
      ⟨1,0,0,0,true⟩ := by
  constructor
  · exact certificate_append fullBase fullBase certificate_S (separating_zero_run k)
  · rw [family_tail]
    exact path_append path_S (quiet_path 1 k)

private def phase : Nat → Bool
  | 0 => false
  | k+1 => !(phase k)

private theorem not_not (b : Bool) : !(!b) = b := by
  cases b <;> rfl

private def residueLayer0 : List (Node 11 11) := initialLayer residueObserver residueObserver

private def residueLayer1 : List (Node 11 11) :=
  [.echo 8,
   .live 4 (physical 2),
   .live 6 (physical 19),
   .live 6 (physical 20)]

private def residueLayer2 : List (Node 11 11) :=
  [.echo 0,
   .live 0 (physical 2),
   .live 5 (physical 25),
   .live 5 (physical 26),
   .live 3 (physical 44),
   .done 6 (some 0)]

private def residueLayer3 : List (Node 11 11) :=
  [.echo 1,
   .live 0 (physical 3),
   .live 5 (physical 5),
   .live 7 (physical 5),
   .live 5 (physical 6),
   .live 7 (physical 6),
   .live 7 (physical 27),
   .live 7 (physical 28),
   .done 3 (some 5),
   .done 5 (some 5)]

private def residueLayer4 : List (Node 11 11) :=
  [.echo 2,
   .live 4 (physical 7),
   .live 6 (physical 7),
   .live 4 (physical 8),
   .live 6 (physical 8),
   .live 0 (physical 24),
   .live 6 (physical 29),
   .live 8 (physical 29),
   .live 6 (physical 30),
   .live 8 (physical 30),
   .done 5 (some 1),
   .done 7 (some 1)]

private def residueLayer5 : List (Node 11 11) :=
  [.echo 0,
   .live 10 (physical 24),
   .live 3 (physical 25),
   .live 5 (physical 25),
   .live 7 (physical 25),
   .live 3 (physical 26),
   .live 5 (physical 26),
   .live 7 (physical 26),
   .live 3 (physical 44),
   .live 5 (physical 44),
   .done 4 (some 0),
   .done 6 (some 0),
   .done 8 (some 0)]

private def residueLayer6 : List (Node 11 11) :=
  [.echo 0,
   .live 10 (physical 24),
   .live 4 (physical 25),
   .live 6 (physical 25),
   .live 8 (physical 25),
   .live 4 (physical 26),
   .live 6 (physical 26),
   .live 8 (physical 26),
   .live 4 (physical 44),
   .live 6 (physical 44),
   .done 3 (some 0),
   .done 5 (some 0),
   .done 7 (some 0)]

private def residueLayer7 : List (Node 11 11) :=
  [.echo 2,
   .live 3 (physical 7),
   .live 5 (physical 7),
   .live 7 (physical 7),
   .live 3 (physical 8),
   .live 5 (physical 8),
   .live 7 (physical 8),
   .live 0 (physical 24),
   .live 5 (physical 29),
   .live 7 (physical 29),
   .live 9 (physical 29),
   .live 5 (physical 30),
   .live 7 (physical 30),
   .live 9 (physical 30),
   .done 4 (some 1),
   .done 6 (some 1),
   .done 8 (some 1)]

private def residueLayer8 : List (Node 11 11) :=
  [.echo 1,
   .live 1 (physical 5),
   .live 3 (physical 5),
   .live 5 (physical 5),
   .live 7 (physical 5),
   .live 1 (physical 6),
   .live 3 (physical 6),
   .live 5 (physical 6),
   .live 7 (physical 6),
   .live 0 (physical 23),
   .live 3 (physical 27),
   .live 5 (physical 27),
   .live 7 (physical 27),
   .live 9 (physical 27),
   .live 3 (physical 28),
   .live 5 (physical 28),
   .live 7 (physical 28),
   .live 9 (physical 28),
   .done 3 (some 5),
   .done 5 (some 5),
   .done 7 (some 5),
   .done 9 (some 5)]

private def residueLayer9 : List (Node 11 11) :=
  [.echo 0,
   .live 0 (physical 2),
   .live 2 (physical 25),
   .live 4 (physical 25),
   .live 6 (physical 25),
   .live 8 (physical 25),
   .live 10 (physical 25),
   .live 2 (physical 26),
   .live 4 (physical 26),
   .live 6 (physical 26),
   .live 8 (physical 26),
   .live 10 (physical 26),
   .live 2 (physical 44),
   .live 4 (physical 44),
   .live 6 (physical 44),
   .live 8 (physical 44),
   .done 1 (some 0),
   .done 3 (some 0),
   .done 5 (some 0),
   .done 7 (some 0),
   .done 9 (some 0)]

private def residueLayer10 : List (Node 11 11) :=
  [.echo 8,
   .live 4 (physical 2),
   .live 0 (physical 19),
   .live 2 (physical 19),
   .live 4 (physical 19),
   .live 7 (physical 19),
   .live 9 (physical 19),
   .live 0 (physical 20),
   .live 2 (physical 20),
   .live 4 (physical 20),
   .live 7 (physical 20),
   .live 9 (physical 20),
   .live 0 (physical 41),
   .live 2 (physical 41),
   .live 4 (physical 41),
   .live 6 (physical 41),
   .live 9 (physical 41),
   .live 0 (physical 42),
   .live 2 (physical 42),
   .live 4 (physical 42),
   .live 6 (physical 42),
   .live 9 (physical 42),
   .done 2 (some 4),
   .done 4 (some 4),
   .done 6 (some 4),
   .done 8 (some 4),
   .done 10 (some 4)]

private def residueLayer11 : List (Node 11 11) :=
  [.echo 0,
   .live 0 (physical 2),
   .live 0 (physical 25),
   .live 2 (physical 25),
   .live 4 (physical 25),
   .live 5 (physical 25),
   .live 7 (physical 25),
   .live 9 (physical 25),
   .live 0 (physical 26),
   .live 2 (physical 26),
   .live 4 (physical 26),
   .live 5 (physical 26),
   .live 7 (physical 26),
   .live 9 (physical 26),
   .live 0 (physical 44),
   .live 2 (physical 44),
   .live 5 (physical 44),
   .live 7 (physical 44),
   .live 9 (physical 44),
   .done 0 (some 0),
   .done 2 (some 0),
   .done 4 (some 0),
   .done 6 (some 0),
   .done 7 (some 0),
   .done 9 (some 0)]

private def residueLayer12 : List (Node 11 11) :=
  [.echo 0,
   .live 0 (physical 2),
   .live 0 (physical 25),
   .live 2 (physical 25),
   .live 4 (physical 25),
   .live 6 (physical 25),
   .live 7 (physical 25),
   .live 9 (physical 25),
   .live 0 (physical 26),
   .live 2 (physical 26),
   .live 4 (physical 26),
   .live 6 (physical 26),
   .live 7 (physical 26),
   .live 9 (physical 26),
   .live 0 (physical 44),
   .live 2 (physical 44),
   .live 4 (physical 44),
   .live 7 (physical 44),
   .live 9 (physical 44),
   .done 0 (some 0),
   .done 2 (some 0),
   .done 4 (some 0),
   .done 5 (some 0),
   .done 7 (some 0),
   .done 9 (some 0)]

private def residueLayer13 : List (Node 11 11) :=
  [.echo 8,
   .live 4 (physical 2),
   .live 1 (physical 19),
   .live 3 (physical 19),
   .live 5 (physical 19),
   .live 8 (physical 19),
   .live 10 (physical 19),
   .live 1 (physical 20),
   .live 3 (physical 20),
   .live 5 (physical 20),
   .live 8 (physical 20),
   .live 10 (physical 20),
   .live 9 (physical 23),
   .live 1 (physical 41),
   .live 3 (physical 41),
   .live 5 (physical 41),
   .live 7 (physical 41),
   .live 10 (physical 41),
   .live 1 (physical 42),
   .live 3 (physical 42),
   .live 5 (physical 42),
   .live 7 (physical 42),
   .live 10 (physical 42),
   .done 1 (some 4),
   .done 3 (some 4),
   .done 5 (some 4),
   .done 7 (some 4),
   .done 9 (some 4)]

private def residueLayer14 : List (Node 11 11) :=
  [.echo 0,
   .live 0 (physical 2),
   .live 5 (physical 3),
   .live 1 (physical 25),
   .live 3 (physical 25),
   .live 4 (physical 25),
   .live 6 (physical 25),
   .live 8 (physical 25),
   .live 10 (physical 25),
   .live 1 (physical 26),
   .live 3 (physical 26),
   .live 4 (physical 26),
   .live 6 (physical 26),
   .live 8 (physical 26),
   .live 10 (physical 26),
   .live 1 (physical 44),
   .live 4 (physical 44),
   .live 6 (physical 44),
   .live 8 (physical 44),
   .live 10 (physical 44),
   .done 1 (some 0),
   .done 3 (some 0),
   .done 5 (some 0),
   .done 7 (some 0),
   .done 8 (some 0),
   .done 10 (some 0)]

private def residueLayer15 : List (Node 11 11) :=
  [.echo 0,
   .live 0 (physical 2),
   .live 5 (physical 23),
   .live 1 (physical 25),
   .live 3 (physical 25),
   .live 5 (physical 25),
   .live 7 (physical 25),
   .live 8 (physical 25),
   .live 10 (physical 25),
   .live 1 (physical 26),
   .live 3 (physical 26),
   .live 5 (physical 26),
   .live 7 (physical 26),
   .live 8 (physical 26),
   .live 10 (physical 26),
   .live 1 (physical 44),
   .live 3 (physical 44),
   .live 5 (physical 44),
   .live 8 (physical 44),
   .live 10 (physical 44),
   .done 1 (some 0),
   .done 3 (some 0),
   .done 4 (some 0),
   .done 6 (some 0),
   .done 8 (some 0),
   .done 10 (some 0)]

private def residueLayer16 : List (Node 11 11) :=
  [.echo 0,
   .live 0 (physical 2),
   .live 1 (physical 25),
   .live 3 (physical 25),
   .live 4 (physical 25),
   .live 6 (physical 25),
   .live 8 (physical 25),
   .live 10 (physical 25),
   .live 1 (physical 26),
   .live 3 (physical 26),
   .live 4 (physical 26),
   .live 6 (physical 26),
   .live 8 (physical 26),
   .live 10 (physical 26),
   .live 1 (physical 44),
   .live 4 (physical 44),
   .live 6 (physical 44),
   .live 8 (physical 44),
   .live 10 (physical 44),
   .done 1 (some 0),
   .done 3 (some 0),
   .done 5 (some 0),
   .done 7 (some 0),
   .done 8 (some 0),
   .done 10 (some 0)]

private def residueLayer17 : List (Node 11 11) :=
  [.echo 0,
   .live 0 (physical 2),
   .live 1 (physical 25),
   .live 3 (physical 25),
   .live 5 (physical 25),
   .live 7 (physical 25),
   .live 8 (physical 25),
   .live 10 (physical 25),
   .live 1 (physical 26),
   .live 3 (physical 26),
   .live 5 (physical 26),
   .live 7 (physical 26),
   .live 8 (physical 26),
   .live 10 (physical 26),
   .live 1 (physical 44),
   .live 3 (physical 44),
   .live 5 (physical 44),
   .live 8 (physical 44),
   .live 10 (physical 44),
   .done 1 (some 0),
   .done 3 (some 0),
   .done 4 (some 0),
   .done 6 (some 0),
   .done 8 (some 0),
   .done 10 (some 0)]

private theorem residue_move_0 :
    LayerStep residueObserver residueObserver residueLayer0 8 residueLayer1 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_1 :
    LayerStep residueObserver residueObserver residueLayer1 8 residueLayer2 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_2 :
    LayerStep residueObserver residueObserver residueLayer2 1 residueLayer3 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_3 :
    LayerStep residueObserver residueObserver residueLayer3 3 residueLayer4 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_4 :
    LayerStep residueObserver residueObserver residueLayer4 2 residueLayer5 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_5 :
    LayerStep residueObserver residueObserver residueLayer5 0 residueLayer6 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_6 :
    LayerStep residueObserver residueObserver residueLayer6 0 residueLayer5 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_7 :
    LayerStep residueObserver residueObserver residueLayer6 2 residueLayer7 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_8 :
    LayerStep residueObserver residueObserver residueLayer7 3 residueLayer8 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_9 :
    LayerStep residueObserver residueObserver residueLayer8 1 residueLayer9 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_10 :
    LayerStep residueObserver residueObserver residueLayer9 8 residueLayer10 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_11 :
    LayerStep residueObserver residueObserver residueLayer10 8 residueLayer11 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_12 :
    LayerStep residueObserver residueObserver residueLayer11 0 residueLayer12 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_13 :
    LayerStep residueObserver residueObserver residueLayer12 0 residueLayer11 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_14 :
    LayerStep residueObserver residueObserver residueLayer8 9 residueLayer13 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_15 :
    LayerStep residueObserver residueObserver residueLayer13 8 residueLayer14 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_16 :
    LayerStep residueObserver residueObserver residueLayer14 0 residueLayer15 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_17 :
    LayerStep residueObserver residueObserver residueLayer15 0 residueLayer16 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_18 :
    LayerStep residueObserver residueObserver residueLayer16 0 residueLayer17 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_19 :
    LayerStep residueObserver residueObserver residueLayer17 0 residueLayer16 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_certificate_T :
    PrefixCertificate residueObserver residueObserver wordT.pairs residueLayer11 := by
  refine ⟨residueLayer0, initialLayer_exact residueObserver residueObserver, ?_⟩
  apply LayerRun.cons residue_move_0
  apply LayerRun.cons residue_move_1
  apply LayerRun.cons residue_move_2
  apply LayerRun.cons residue_move_3
  apply LayerRun.cons residue_move_4
  apply LayerRun.cons residue_move_5
  apply LayerRun.cons residue_move_6
  apply LayerRun.cons residue_move_5
  apply LayerRun.cons residue_move_7
  apply LayerRun.cons residue_move_8
  apply LayerRun.cons residue_move_9
  apply LayerRun.cons residue_move_10
  apply LayerRun.cons residue_move_11
  apply LayerRun.cons residue_move_12
  apply LayerRun.cons residue_move_13
  apply LayerRun.cons residue_move_12
  apply LayerRun.cons residue_move_13
  exact LayerRun.nil _

private def phaseLayerT : Bool → List (Node 11 11)
  | false => residueLayer11
  | true => residueLayer12

private theorem zero_runs_T (k : Nat) :
    LayerRun residueObserver residueObserver residueLayer11
      (List.replicate k 0) (phaseLayerT (phase k)) ∧
    LayerRun residueObserver residueObserver residueLayer12
      (List.replicate k 0) (phaseLayerT (!(phase k))) := by
  induction k with
  | zero => exact ⟨LayerRun.nil _,LayerRun.nil _⟩
  | succ k ih =>
    constructor
    · simpa only [List.replicate_succ,phase] using
        (LayerRun.cons residue_move_12 ih.2)
    · simpa only [List.replicate_succ,phase,Bool.not_not] using
        (LayerRun.cons residue_move_13 ih.1)

private theorem padded_residue_certificate_T (k : Nat) :
    PrefixCertificate residueObserver residueObserver
      (withZeros wordT k).pairs (phaseLayerT (phase k)) :=
  certificate_append residueObserver residueObserver
    residue_certificate_T (zero_runs_T k).1

private theorem residue_certificate_V :
    PrefixCertificate residueObserver residueObserver wordV.pairs residueLayer17 := by
  refine ⟨residueLayer0, initialLayer_exact residueObserver residueObserver, ?_⟩
  apply LayerRun.cons residue_move_0
  apply LayerRun.cons residue_move_1
  apply LayerRun.cons residue_move_2
  apply LayerRun.cons residue_move_3
  apply LayerRun.cons residue_move_4
  apply LayerRun.cons residue_move_5
  apply LayerRun.cons residue_move_6
  apply LayerRun.cons residue_move_5
  apply LayerRun.cons residue_move_7
  apply LayerRun.cons residue_move_8
  apply LayerRun.cons residue_move_14
  apply LayerRun.cons residue_move_15
  apply LayerRun.cons residue_move_16
  apply LayerRun.cons residue_move_17
  apply LayerRun.cons residue_move_18
  apply LayerRun.cons residue_move_19
  apply LayerRun.cons residue_move_18
  exact LayerRun.nil _

private def phaseLayerV : Bool → List (Node 11 11)
  | false => residueLayer17
  | true => residueLayer16

private theorem zero_runs_V (k : Nat) :
    LayerRun residueObserver residueObserver residueLayer17
      (List.replicate k 0) (phaseLayerV (phase k)) ∧
    LayerRun residueObserver residueObserver residueLayer16
      (List.replicate k 0) (phaseLayerV (!(phase k))) := by
  induction k with
  | zero => exact ⟨LayerRun.nil _,LayerRun.nil _⟩
  | succ k ih =>
    constructor
    · simpa only [List.replicate_succ,phase] using
        (LayerRun.cons residue_move_19 ih.2)
    · simpa only [List.replicate_succ,phase,Bool.not_not] using
        (LayerRun.cons residue_move_18 ih.1)

private theorem padded_residue_certificate_V (k : Nat) :
    PrefixCertificate residueObserver residueObserver
      (withZeros wordV k).pairs (phaseLayerV (phase k)) :=
  certificate_append residueObserver residueObserver
    residue_certificate_V (zero_runs_V k).1

private def separatingNode : Node 11 11 := .live 0 (physical 25)

private theorem target_residue_member (k : Nat) :
    (prefixObservation residueObserver residueObserver (family (4+k))).1
      separatingNode := by
  rw [family_tail]
  apply (prefixCertificate_path residueObserver residueObserver
    (withZeros wordT k) (phaseLayerT (phase k))
    (padded_residue_certificate_T k) separatingNode).mp
  cases h : phase k <;> decide

private theorem alternative_residue_not_member (k : Nat) :
    ¬ (prefixObservation residueObserver residueObserver (alternative k)).1
      separatingNode := by
  intro h
  have hm := (prefixCertificate_path residueObserver residueObserver
    (alternative k) (phaseLayerV (phase k))
    (padded_residue_certificate_V k) separatingNode).mpr h
  have hn : separatingNode ∉ phaseLayerV (phase k) := by
    cases h : phase k <;> decide
  exact hn hm

theorem raw_signatures_distinct (k : Nat) :
    fullRawSignature (alternative k) ≠ fullRawSignature (family (4+k)) := by
  intro h
  have hk :
      keyedPrefixObservation fullBase inner (decodedLayer fullBase fullBase)
          (alternative k) =
      keyedPrefixObservation fullBase inner (decodedLayer fullBase fullBase)
          (family (4+k)) :=
    congrArg (fun z : Nat × Fin 8 × FullPrefix => z.2.2) h
  have hp := canonical_depth_two_prefix_projection
    fullBase residueObserver residueObserver
    full_base_refines_residue full_base_refines_residue
    (alternative k) (family (4+k)) hk
  have he := congrFun (congrArg Prod.fst hp) separatingNode
  exact alternative_residue_not_member k (Eq.mpr he (target_residue_member k))

theorem original_successors_distinct (k : Nat) :
    alternative k ≠ family (4+k) := by
  intro h
  exact raw_signatures_distinct k (congrArg fullRawSignature h)

/-- Both selected parents match complete inner observations and produce
the SAME alternative successor. The complete raw signature still separates it. -/
theorem all_padding_joint_guard_obstruction (k : Nat) :
    ∃ q r : Word,
      Ready q ∧ Ready r ∧
      q.pairs.length = 17+k ∧ r.pairs.length = 17+k ∧
      observation inner q = observation inner (oddAnchor k) ∧
      observation inner r = observation inner (residueParent (4+k)) ∧
      stepWord q = stepWord r ∧
      observation fullBase (stepWord q) =
        observation fullBase (family (4+k)) ∧
      CarryParityFactor.prefixState (stepWord q) =
        CarryParityFactor.prefixState (family (4+k)) ∧
      stepWord q ≠ family (4+k) ∧
      fullRawSignature (stepWord q) ≠ fullRawSignature (family (4+k)) := by
  have he := original_joint_edges k
  have hn := exact_counts_and_centers k
  have ho := joint_parent_observations k
  have hg := successor_base_and_carry k
  refine ⟨oddAlternative k,evenAlternative k,he.2.1.1,he.2.2.1.1,
    hn.2.1,hn.2.2.1,ho.1,ho.2,?_,?_,?_,?_,?_⟩
  · exact he.2.1.2.trans he.2.2.1.2.symm
  · rw [he.2.1.2]
    exact hg.1
  · rw [he.2.1.2]
    exact hg.2
  · rw [he.2.1.2]
    exact original_successors_distinct k
  · rw [he.2.1.2]
    exact raw_signatures_distinct k

#print axioms original_joint_edges
#print axioms joint_parent_observations
#print axioms exact_counts_and_centers
#print axioms successor_base_and_carry
#print axioms separating_parent_complete_prefix
#print axioms raw_signatures_distinct
#print axioms original_successors_distinct
#print axioms all_padding_joint_guard_obstruction

end P196.OriginalCountObserver.QuietGapJointParentGuardObstruction
