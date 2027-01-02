import P196.OriginalCountObserver.StageThirtyThreeCompactMachine

/-!
A fixed obstruction to extending the single-parent guarded fibre argument
along an arbitrary zero tail. The k=4 words have equal complete decoded
inner observations and equal successor count, center, carry, and fullBase.
Their complete successor raw depth-two signatures differ.
No H10 membership or literal196 membership is claimed for these words.
-/
namespace P196.OriginalCountObserver.QuietGapZeroTailGuardObstruction

open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.CorrelatedPredecessorEquality
open P196.OriginalCountObserver.WeightedPrefixComputation
open P196.OriginalCountObserver.RawPrefixProjection
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.StageThirtyThreeCompactMachine
  (physical residueObserver full_base_refines_residue)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

deriving instance DecidableEq for Node

def paddedParent (k : Nat) : Word :=
  ⟨[4, 4, 0, 11, 10, 9, 9, 9, 10, 11, 0, 4, 4] ++
    List.replicate k 0, some 0⟩

def competingParent : Word := ⟨[4, 4, 0, 11, 10, 9, 9, 9, 10, 11, 2, 4, 2, 0, 0, 0, 0], some 0⟩
def targetWord : Word := ⟨[8, 8, 1, 3, 2, 0, 0, 0, 2, 3, 1, 8, 8, 0, 0, 0, 0], some 0⟩
def competingWord : Word := ⟨[8, 8, 1, 3, 2, 0, 0, 0, 2, 3, 5, 8, 4, 0, 0, 0, 0], some 0⟩
def separatingParent : Word :=
  ⟨[17, 0, 10, 2, 0, 0, 0, 0, 11, 1, 0, 8, 0, 0, 0, 0, 0], none⟩

private def idx (n : Nat) : Fin BaseSize :=
  ⟨n % BaseSize, Nat.mod_lt _ (by decide)⟩

private def sameMembers {α : Type} [DecidableEq α]
    (xs ys : List α) : Bool :=
  xs.all (fun x => decide (x ∈ ys)) &&
    ys.all (fun y => decide (y ∈ xs))

private theorem sameMembers_iff {α : Type} [DecidableEq α]
    (xs ys : List α) :
    sameMembers xs ys = true ↔ ∀ z, z ∈ xs ↔ z ∈ ys := by
  simp only [sameMembers, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hxy, hyx⟩ z
    exact ⟨hxy z, hyx z⟩
  · intro h
    exact ⟨fun z hz => (h z).mp hz, fun z hz => (h z).mpr hz⟩

private def parentLayer_0 : List (Node BaseSize BaseSize) :=
  initialLayer fullBase fullBase

private def parentLayer_1 : List (Node BaseSize BaseSize) :=
  [.echo (idx 17287327),
   .live (idx 13000951) (physical 2),
   .live (idx 55860791) (physical 11),
   .live (idx 55860791) (physical 12)]

private def parentLayer_2 : List (Node BaseSize BaseSize) :=
  [.echo (idx 17293684),
   .live (idx 81579202) (physical 2),
   .live (idx 283010273) (physical 25),
   .live (idx 283010273) (physical 26),
   .live (idx 321589676) (physical 44),
   .done (idx 55860791) (some 0)]

private def parentLayer_3 : List (Node BaseSize BaseSize) :=
  [.echo (idx 17293684),
   .live (idx 8722132) (physical 2),
   .live (idx 283000154) (physical 25),
   .live (idx 283000154) (physical 26),
   .live (idx 321616985) (physical 44),
   .done (idx 283010273) (some 0)]

private def parentLayer_4 : List (Node BaseSize BaseSize) :=
  [.echo (idx 115860625),
   .live (idx 90151990) (physical 3)]

private def parentLayer_5 : List (Node BaseSize BaseSize) :=
  [.echo (idx 115867519),
   .live (idx 124454218) (physical 23)]

private def parentLayer_6 : List (Node BaseSize BaseSize) :=
  [.echo (idx 115882963),
   .live (idx 471625654) (physical 2),
   .live (idx 510194254) (physical 23)]

private def parentLayer_7 : List (Node BaseSize BaseSize) :=
  [.echo (idx 115913257),
   .live (idx 471572788) (physical 2),
   .live (idx 1307323213) (physical 3),
   .live (idx 510209698) (physical 23)]

private def parentLayer_8 : List (Node BaseSize BaseSize) :=
  [.echo (idx 115939987),
   .live (idx 471669313) (physical 2),
   .live (idx 1307295592) (physical 3),
   .live (idx 510242368) (physical 23),
   .live (idx 450219970) (physical 24)]

private def parentLayer_9 : List (Node BaseSize BaseSize) :=
  [.echo (idx 115939990),
   .live (idx 471586303) (physical 2),
   .live (idx 471688618) (physical 3),
   .live (idx 124456447) (physical 23),
   .live (idx 124454218) (physical 24)]

private def parentLayer_10 : List (Node BaseSize BaseSize) :=
  [.echo (idx 115940056),
   .live (idx 471597622) (physical 2),
   .live (idx 471603115) (physical 3),
   .live (idx 124438957) (physical 23),
   .live (idx 124516324) (physical 24)]

private def parentLayer_11 : List (Node BaseSize BaseSize) :=
  [.echo (idx 463067122),
   .live (idx 497307724) (physical 2),
   .live (idx 441612979) (physical 23),
   .live (idx 510188347) (physical 24)]

private def parentLayer_12 : List (Node BaseSize BaseSize) :=
  [.echo (idx 463087165),
   .live (idx 1320178075) (physical 2),
   .live (idx 497315368) (physical 3),
   .live (idx 441638410) (physical 24)]

private def parentLayer_13 : List (Node BaseSize BaseSize) :=
  [.echo (idx 463067089),
   .live (idx 1320180511) (physical 2),
   .live (idx 1251588838) (physical 23),
   .live (idx 441627217) (physical 24)]

private def parentLayer_14 : List (Node BaseSize BaseSize) :=
  [.echo (idx 463099759),
   .live (idx 497289739) (physical 2),
   .live (idx 1268795977) (physical 24)]

private def parentLayer_15 : List (Node BaseSize BaseSize) :=
  [.echo (idx 463082638),
   .live (idx 497324689) (physical 2),
   .live (idx 497285632) (physical 3),
   .live (idx 441600541) (physical 23),
   .live (idx 441638671) (physical 24)]

private def parentLayer_16 : List (Node BaseSize BaseSize) :=
  [.echo (idx 463082473),
   .live (idx 1320180778) (physical 2),
   .live (idx 497341237) (physical 3),
   .live (idx 1251570691) (physical 23),
   .live (idx 441627154) (physical 24)]

private def parentLayer_17 : List (Node BaseSize BaseSize) :=
  [.echo (idx 463082533),
   .live (idx 497324191) (physical 2),
   .live (idx 497285728) (physical 3),
   .live (idx 441589648) (physical 23),
   .live (idx 441627217) (physical 24)]

private def parentLayer_18 : List (Node BaseSize BaseSize) :=
  [.echo (idx 463067089),
   .live (idx 497289739) (physical 2),
   .live (idx 441571531) (physical 23),
   .live (idx 1268795977) (physical 24)]

private theorem parent_move_0 :
    LayerStep fullBase fullBase parentLayer_0 4 parentLayer_1 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem parent_move_1 :
    LayerStep fullBase fullBase parentLayer_1 4 parentLayer_2 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem parent_move_2 :
    LayerStep fullBase fullBase parentLayer_2 0 parentLayer_3 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem parent_move_3 :
    LayerStep fullBase fullBase parentLayer_3 11 parentLayer_4 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem parent_move_4 :
    LayerStep fullBase fullBase parentLayer_4 10 parentLayer_5 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem parent_move_5 :
    LayerStep fullBase fullBase parentLayer_5 9 parentLayer_6 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem parent_move_6 :
    LayerStep fullBase fullBase parentLayer_6 9 parentLayer_7 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem parent_move_7 :
    LayerStep fullBase fullBase parentLayer_7 9 parentLayer_8 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem parent_move_8 :
    LayerStep fullBase fullBase parentLayer_8 10 parentLayer_9 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem parent_move_9 :
    LayerStep fullBase fullBase parentLayer_9 11 parentLayer_10 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem parent_move_10 :
    LayerStep fullBase fullBase parentLayer_10 0 parentLayer_11 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem parent_move_11 :
    LayerStep fullBase fullBase parentLayer_11 4 parentLayer_12 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem parent_move_12 :
    LayerStep fullBase fullBase parentLayer_12 4 parentLayer_13 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem parent_move_13 :
    LayerStep fullBase fullBase parentLayer_13 0 parentLayer_14 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem parent_move_14 :
    LayerStep fullBase fullBase parentLayer_14 0 parentLayer_14 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem parent_move_15 :
    LayerStep fullBase fullBase parentLayer_10 2 parentLayer_15 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem parent_move_16 :
    LayerStep fullBase fullBase parentLayer_15 4 parentLayer_16 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem parent_move_17 :
    LayerStep fullBase fullBase parentLayer_16 2 parentLayer_17 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem parent_move_18 :
    LayerStep fullBase fullBase parentLayer_17 0 parentLayer_18 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem parent_move_19 :
    LayerStep fullBase fullBase parentLayer_18 0 parentLayer_14 := by
  exact advance_exact fullBase fullBase _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem target_parent_certificate :
    PrefixCertificate fullBase fullBase (paddedParent 4).pairs parentLayer_14 := by
  refine ⟨parentLayer_0, initialLayer_exact fullBase fullBase, ?_⟩
  apply LayerRun.cons parent_move_0
  apply LayerRun.cons parent_move_1
  apply LayerRun.cons parent_move_2
  apply LayerRun.cons parent_move_3
  apply LayerRun.cons parent_move_4
  apply LayerRun.cons parent_move_5
  apply LayerRun.cons parent_move_6
  apply LayerRun.cons parent_move_7
  apply LayerRun.cons parent_move_8
  apply LayerRun.cons parent_move_9
  apply LayerRun.cons parent_move_10
  apply LayerRun.cons parent_move_11
  apply LayerRun.cons parent_move_12
  apply LayerRun.cons parent_move_13
  apply LayerRun.cons parent_move_14
  apply LayerRun.cons parent_move_14
  apply LayerRun.cons parent_move_14
  exact LayerRun.nil _

private theorem competing_parent_certificate :
    PrefixCertificate fullBase fullBase competingParent.pairs parentLayer_14 := by
  refine ⟨parentLayer_0, initialLayer_exact fullBase fullBase, ?_⟩
  apply LayerRun.cons parent_move_0
  apply LayerRun.cons parent_move_1
  apply LayerRun.cons parent_move_2
  apply LayerRun.cons parent_move_3
  apply LayerRun.cons parent_move_4
  apply LayerRun.cons parent_move_5
  apply LayerRun.cons parent_move_6
  apply LayerRun.cons parent_move_7
  apply LayerRun.cons parent_move_8
  apply LayerRun.cons parent_move_9
  apply LayerRun.cons parent_move_15
  apply LayerRun.cons parent_move_16
  apply LayerRun.cons parent_move_17
  apply LayerRun.cons parent_move_18
  apply LayerRun.cons parent_move_19
  apply LayerRun.cons parent_move_14
  apply LayerRun.cons parent_move_14
  exact LayerRun.nil _

theorem parents_same_complete_prefix :
    prefixObservation fullBase fullBase competingParent =
      prefixObservation fullBase fullBase (paddedParent 4) :=
  prefix_eq_of_certificates fullBase fullBase competingParent (paddedParent 4)
    parentLayer_14 competing_parent_certificate
      target_parent_certificate rfl

theorem parents_same_inner_observation :
    observation inner competingParent = observation inner (paddedParent 4) := by
  exact counted_prefix_observation_eq fullBase fullBase
    competingParent (paddedParent 4) rfl parents_same_complete_prefix

private theorem base_move_0 :
    fullBase.step (idx 0) 8 = idx 34431499 := by
  decide +kernel

private theorem base_move_1 :
    fullBase.step (idx 34431499) 8 = idx 98722141 := by
  decide +kernel

private theorem base_move_2 :
    fullBase.step (idx 98722141) 1 = idx 98722474 := by
  decide +kernel

private theorem base_move_3 :
    fullBase.step (idx 98722474) 3 = idx 98726140 := by
  decide +kernel

private theorem base_move_4 :
    fullBase.step (idx 98726140) 2 = idx 98725606 := by
  decide +kernel

private theorem base_move_5 :
    fullBase.step (idx 98725606) 0 = idx 98725606 := by
  decide +kernel

private theorem base_move_6 :
    fullBase.step (idx 98725606) 2 = idx 98726272 := by
  decide +kernel

private theorem base_move_7 :
    fullBase.step (idx 98726272) 3 = idx 98725774 := by
  decide +kernel

private theorem base_move_8 :
    fullBase.step (idx 98725774) 1 = idx 98721943 := by
  decide +kernel

private theorem base_move_9 :
    fullBase.step (idx 98721943) 8 = idx 98724310 := by
  decide +kernel

private theorem base_move_10 :
    fullBase.step (idx 98724310) 8 = idx 98722174 := by
  decide +kernel

private theorem base_move_11 :
    fullBase.step (idx 98722174) 0 = idx 98722174 := by
  decide +kernel

private theorem base_move_12 :
    fullBase.step (idx 98725774) 5 = idx 98723275 := by
  decide +kernel

private theorem base_move_13 :
    fullBase.step (idx 98723275) 8 = idx 98723242 := by
  decide +kernel

private theorem base_move_14 :
    fullBase.step (idx 98723242) 4 = idx 98722174 := by
  decide +kernel

private theorem run_targetWord :
    fullBase.run fullBase.start targetWord.pairs = idx 98722174 := by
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

private theorem run_competingWord :
    fullBase.run fullBase.start competingWord.pairs = idx 98722174 := by
  change fullBase.run (idx 0) [8, 8, 1, 3, 2, 0, 0, 0, 2, 3, 5, 8, 4, 0, 0, 0, 0] = _
  change fullBase.run (fullBase.step (idx 0) 8) [8, 1, 3, 2, 0, 0, 0, 2, 3, 5, 8, 4, 0, 0, 0, 0] = _
  rw [base_move_0]
  change fullBase.run (fullBase.step (idx 34431499) 8) [1, 3, 2, 0, 0, 0, 2, 3, 5, 8, 4, 0, 0, 0, 0] = _
  rw [base_move_1]
  change fullBase.run (fullBase.step (idx 98722141) 1) [3, 2, 0, 0, 0, 2, 3, 5, 8, 4, 0, 0, 0, 0] = _
  rw [base_move_2]
  change fullBase.run (fullBase.step (idx 98722474) 3) [2, 0, 0, 0, 2, 3, 5, 8, 4, 0, 0, 0, 0] = _
  rw [base_move_3]
  change fullBase.run (fullBase.step (idx 98726140) 2) [0, 0, 0, 2, 3, 5, 8, 4, 0, 0, 0, 0] = _
  rw [base_move_4]
  change fullBase.run (fullBase.step (idx 98725606) 0) [0, 0, 2, 3, 5, 8, 4, 0, 0, 0, 0] = _
  rw [base_move_5]
  change fullBase.run (fullBase.step (idx 98725606) 0) [0, 2, 3, 5, 8, 4, 0, 0, 0, 0] = _
  rw [base_move_5]
  change fullBase.run (fullBase.step (idx 98725606) 0) [2, 3, 5, 8, 4, 0, 0, 0, 0] = _
  rw [base_move_5]
  change fullBase.run (fullBase.step (idx 98725606) 2) [3, 5, 8, 4, 0, 0, 0, 0] = _
  rw [base_move_6]
  change fullBase.run (fullBase.step (idx 98726272) 3) [5, 8, 4, 0, 0, 0, 0] = _
  rw [base_move_7]
  change fullBase.run (fullBase.step (idx 98725774) 5) [8, 4, 0, 0, 0, 0] = _
  rw [base_move_12]
  change fullBase.run (fullBase.step (idx 98723275) 8) [4, 0, 0, 0, 0] = _
  rw [base_move_13]
  change fullBase.run (fullBase.step (idx 98723242) 4) [0, 0, 0, 0] = _
  rw [base_move_14]
  change fullBase.run (fullBase.step (idx 98722174) 0) [0, 0, 0] = _
  rw [base_move_11]
  change fullBase.run (fullBase.step (idx 98722174) 0) [0, 0] = _
  rw [base_move_11]
  change fullBase.run (fullBase.step (idx 98722174) 0) [0] = _
  rw [base_move_11]
  change fullBase.run (fullBase.step (idx 98722174) 0) [] = _
  rw [base_move_11]
  rfl

theorem parents_ready_and_original_edges :
    Ready (paddedParent 4) ∧ Ready competingParent ∧
      stepWord (paddedParent 4) = targetWord ∧
      stepWord competingParent = competingWord := by
  decide +kernel

theorem parent_and_successor_counts :
    (paddedParent 4).pairs.length = 17 ∧ competingParent.pairs.length = 17 ∧
      targetWord.pairs.length = 17 ∧ competingWord.pairs.length = 17 := by
  decide

theorem successors_same_full_base :
    observation fullBase competingWord = observation fullBase targetWord := by
  change (fullBase.run fullBase.start competingWord.pairs, some 0) =
    (fullBase.run fullBase.start targetWord.pairs, some 0)
  rw [run_competingWord, run_targetWord]

theorem successors_same_carry_and_image :
    CarryParityFactor.prefixState targetWord = 0 ∧
      CarryParityFactor.prefixState competingWord = 0 ∧
      observation imageObserver targetWord = ((26 : Fin 481), some 0) ∧
      observation imageObserver competingWord = ((26 : Fin 481), some 0) := by
  decide +kernel

theorem distinct_original_successors : competingWord ≠ targetWord := by
  decide

theorem separating_original_parent :
    Ready separatingParent ∧ stepWord separatingParent = targetWord ∧
      separatingParent.pairs.length = 17 ∧
      observation residueObserver separatingParent = ((5 : Fin 11), none) := by
  decide +kernel

private def residueLayer_0 : List (Node 11 11) :=
  initialLayer residueObserver residueObserver

private def residueLayer_1 : List (Node 11 11) :=
  [.echo (8 : Fin 11),
   .live (4 : Fin 11) (physical 2),
   .live (6 : Fin 11) (physical 19),
   .live (6 : Fin 11) (physical 20)]

private def residueLayer_2 : List (Node 11 11) :=
  [.echo (0 : Fin 11),
   .live (0 : Fin 11) (physical 2),
   .live (5 : Fin 11) (physical 25),
   .live (5 : Fin 11) (physical 26),
   .live (3 : Fin 11) (physical 44),
   .done (6 : Fin 11) (some 0)]

private def residueLayer_3 : List (Node 11 11) :=
  [.echo (1 : Fin 11),
   .live (0 : Fin 11) (physical 3),
   .live (5 : Fin 11) (physical 5),
   .live (7 : Fin 11) (physical 5),
   .live (5 : Fin 11) (physical 6),
   .live (7 : Fin 11) (physical 6),
   .live (7 : Fin 11) (physical 27),
   .live (7 : Fin 11) (physical 28),
   .done (3 : Fin 11) (some 5),
   .done (5 : Fin 11) (some 5)]

private def residueLayer_4 : List (Node 11 11) :=
  [.echo (2 : Fin 11),
   .live (4 : Fin 11) (physical 7),
   .live (6 : Fin 11) (physical 7),
   .live (4 : Fin 11) (physical 8),
   .live (6 : Fin 11) (physical 8),
   .live (0 : Fin 11) (physical 24),
   .live (6 : Fin 11) (physical 29),
   .live (8 : Fin 11) (physical 29),
   .live (6 : Fin 11) (physical 30),
   .live (8 : Fin 11) (physical 30),
   .done (5 : Fin 11) (some 1),
   .done (7 : Fin 11) (some 1)]

private def residueLayer_5 : List (Node 11 11) :=
  [.echo (0 : Fin 11),
   .live (10 : Fin 11) (physical 24),
   .live (3 : Fin 11) (physical 25),
   .live (5 : Fin 11) (physical 25),
   .live (7 : Fin 11) (physical 25),
   .live (3 : Fin 11) (physical 26),
   .live (5 : Fin 11) (physical 26),
   .live (7 : Fin 11) (physical 26),
   .live (3 : Fin 11) (physical 44),
   .live (5 : Fin 11) (physical 44),
   .done (4 : Fin 11) (some 0),
   .done (6 : Fin 11) (some 0),
   .done (8 : Fin 11) (some 0)]

private def residueLayer_6 : List (Node 11 11) :=
  [.echo (0 : Fin 11),
   .live (10 : Fin 11) (physical 24),
   .live (4 : Fin 11) (physical 25),
   .live (6 : Fin 11) (physical 25),
   .live (8 : Fin 11) (physical 25),
   .live (4 : Fin 11) (physical 26),
   .live (6 : Fin 11) (physical 26),
   .live (8 : Fin 11) (physical 26),
   .live (4 : Fin 11) (physical 44),
   .live (6 : Fin 11) (physical 44),
   .done (3 : Fin 11) (some 0),
   .done (5 : Fin 11) (some 0),
   .done (7 : Fin 11) (some 0)]

private def residueLayer_7 : List (Node 11 11) :=
  [.echo (2 : Fin 11),
   .live (3 : Fin 11) (physical 7),
   .live (5 : Fin 11) (physical 7),
   .live (7 : Fin 11) (physical 7),
   .live (3 : Fin 11) (physical 8),
   .live (5 : Fin 11) (physical 8),
   .live (7 : Fin 11) (physical 8),
   .live (0 : Fin 11) (physical 24),
   .live (5 : Fin 11) (physical 29),
   .live (7 : Fin 11) (physical 29),
   .live (9 : Fin 11) (physical 29),
   .live (5 : Fin 11) (physical 30),
   .live (7 : Fin 11) (physical 30),
   .live (9 : Fin 11) (physical 30),
   .done (4 : Fin 11) (some 1),
   .done (6 : Fin 11) (some 1),
   .done (8 : Fin 11) (some 1)]

private def residueLayer_8 : List (Node 11 11) :=
  [.echo (1 : Fin 11),
   .live (1 : Fin 11) (physical 5),
   .live (3 : Fin 11) (physical 5),
   .live (5 : Fin 11) (physical 5),
   .live (7 : Fin 11) (physical 5),
   .live (1 : Fin 11) (physical 6),
   .live (3 : Fin 11) (physical 6),
   .live (5 : Fin 11) (physical 6),
   .live (7 : Fin 11) (physical 6),
   .live (0 : Fin 11) (physical 23),
   .live (3 : Fin 11) (physical 27),
   .live (5 : Fin 11) (physical 27),
   .live (7 : Fin 11) (physical 27),
   .live (9 : Fin 11) (physical 27),
   .live (3 : Fin 11) (physical 28),
   .live (5 : Fin 11) (physical 28),
   .live (7 : Fin 11) (physical 28),
   .live (9 : Fin 11) (physical 28),
   .done (3 : Fin 11) (some 5),
   .done (5 : Fin 11) (some 5),
   .done (7 : Fin 11) (some 5),
   .done (9 : Fin 11) (some 5)]

private def residueLayer_9 : List (Node 11 11) :=
  [.echo (0 : Fin 11),
   .live (0 : Fin 11) (physical 2),
   .live (2 : Fin 11) (physical 25),
   .live (4 : Fin 11) (physical 25),
   .live (6 : Fin 11) (physical 25),
   .live (8 : Fin 11) (physical 25),
   .live (10 : Fin 11) (physical 25),
   .live (2 : Fin 11) (physical 26),
   .live (4 : Fin 11) (physical 26),
   .live (6 : Fin 11) (physical 26),
   .live (8 : Fin 11) (physical 26),
   .live (10 : Fin 11) (physical 26),
   .live (2 : Fin 11) (physical 44),
   .live (4 : Fin 11) (physical 44),
   .live (6 : Fin 11) (physical 44),
   .live (8 : Fin 11) (physical 44),
   .done (1 : Fin 11) (some 0),
   .done (3 : Fin 11) (some 0),
   .done (5 : Fin 11) (some 0),
   .done (7 : Fin 11) (some 0),
   .done (9 : Fin 11) (some 0)]

private def residueLayer_10 : List (Node 11 11) :=
  [.echo (8 : Fin 11),
   .live (4 : Fin 11) (physical 2),
   .live (0 : Fin 11) (physical 19),
   .live (2 : Fin 11) (physical 19),
   .live (4 : Fin 11) (physical 19),
   .live (7 : Fin 11) (physical 19),
   .live (9 : Fin 11) (physical 19),
   .live (0 : Fin 11) (physical 20),
   .live (2 : Fin 11) (physical 20),
   .live (4 : Fin 11) (physical 20),
   .live (7 : Fin 11) (physical 20),
   .live (9 : Fin 11) (physical 20),
   .live (0 : Fin 11) (physical 41),
   .live (2 : Fin 11) (physical 41),
   .live (4 : Fin 11) (physical 41),
   .live (6 : Fin 11) (physical 41),
   .live (9 : Fin 11) (physical 41),
   .live (0 : Fin 11) (physical 42),
   .live (2 : Fin 11) (physical 42),
   .live (4 : Fin 11) (physical 42),
   .live (6 : Fin 11) (physical 42),
   .live (9 : Fin 11) (physical 42),
   .done (2 : Fin 11) (some 4),
   .done (4 : Fin 11) (some 4),
   .done (6 : Fin 11) (some 4),
   .done (8 : Fin 11) (some 4),
   .done (10 : Fin 11) (some 4)]

private def residueLayer_11 : List (Node 11 11) :=
  [.echo (0 : Fin 11),
   .live (0 : Fin 11) (physical 2),
   .live (0 : Fin 11) (physical 25),
   .live (2 : Fin 11) (physical 25),
   .live (4 : Fin 11) (physical 25),
   .live (5 : Fin 11) (physical 25),
   .live (7 : Fin 11) (physical 25),
   .live (9 : Fin 11) (physical 25),
   .live (0 : Fin 11) (physical 26),
   .live (2 : Fin 11) (physical 26),
   .live (4 : Fin 11) (physical 26),
   .live (5 : Fin 11) (physical 26),
   .live (7 : Fin 11) (physical 26),
   .live (9 : Fin 11) (physical 26),
   .live (0 : Fin 11) (physical 44),
   .live (2 : Fin 11) (physical 44),
   .live (5 : Fin 11) (physical 44),
   .live (7 : Fin 11) (physical 44),
   .live (9 : Fin 11) (physical 44),
   .done (0 : Fin 11) (some 0),
   .done (2 : Fin 11) (some 0),
   .done (4 : Fin 11) (some 0),
   .done (6 : Fin 11) (some 0),
   .done (7 : Fin 11) (some 0),
   .done (9 : Fin 11) (some 0)]

private def residueLayer_12 : List (Node 11 11) :=
  [.echo (0 : Fin 11),
   .live (0 : Fin 11) (physical 2),
   .live (0 : Fin 11) (physical 25),
   .live (2 : Fin 11) (physical 25),
   .live (4 : Fin 11) (physical 25),
   .live (6 : Fin 11) (physical 25),
   .live (7 : Fin 11) (physical 25),
   .live (9 : Fin 11) (physical 25),
   .live (0 : Fin 11) (physical 26),
   .live (2 : Fin 11) (physical 26),
   .live (4 : Fin 11) (physical 26),
   .live (6 : Fin 11) (physical 26),
   .live (7 : Fin 11) (physical 26),
   .live (9 : Fin 11) (physical 26),
   .live (0 : Fin 11) (physical 44),
   .live (2 : Fin 11) (physical 44),
   .live (4 : Fin 11) (physical 44),
   .live (7 : Fin 11) (physical 44),
   .live (9 : Fin 11) (physical 44),
   .done (0 : Fin 11) (some 0),
   .done (2 : Fin 11) (some 0),
   .done (4 : Fin 11) (some 0),
   .done (5 : Fin 11) (some 0),
   .done (7 : Fin 11) (some 0),
   .done (9 : Fin 11) (some 0)]

private def residueLayer_13 : List (Node 11 11) :=
  [.echo (4 : Fin 11),
   .live (2 : Fin 11) (physical 2),
   .live (1 : Fin 11) (physical 11),
   .live (4 : Fin 11) (physical 11),
   .live (6 : Fin 11) (physical 11),
   .live (8 : Fin 11) (physical 11),
   .live (10 : Fin 11) (physical 11),
   .live (1 : Fin 11) (physical 12),
   .live (4 : Fin 11) (physical 12),
   .live (6 : Fin 11) (physical 12),
   .live (8 : Fin 11) (physical 12),
   .live (10 : Fin 11) (physical 12),
   .live (1 : Fin 11) (physical 33),
   .live (3 : Fin 11) (physical 33),
   .live (6 : Fin 11) (physical 33),
   .live (8 : Fin 11) (physical 33),
   .live (10 : Fin 11) (physical 33),
   .live (1 : Fin 11) (physical 34),
   .live (3 : Fin 11) (physical 34),
   .live (6 : Fin 11) (physical 34),
   .live (8 : Fin 11) (physical 34),
   .live (10 : Fin 11) (physical 34),
   .done (1 : Fin 11) (some 2),
   .done (3 : Fin 11) (some 2),
   .done (5 : Fin 11) (some 2),
   .done (7 : Fin 11) (some 2),
   .done (9 : Fin 11) (some 2)]

private def residueLayer_14 : List (Node 11 11) :=
  [.echo (4 : Fin 11),
   .live (2 : Fin 11) (physical 2),
   .live (1 : Fin 11) (physical 11),
   .live (3 : Fin 11) (physical 11),
   .live (5 : Fin 11) (physical 11),
   .live (7 : Fin 11) (physical 11),
   .live (9 : Fin 11) (physical 11),
   .live (10 : Fin 11) (physical 11),
   .live (1 : Fin 11) (physical 12),
   .live (3 : Fin 11) (physical 12),
   .live (5 : Fin 11) (physical 12),
   .live (7 : Fin 11) (physical 12),
   .live (9 : Fin 11) (physical 12),
   .live (10 : Fin 11) (physical 12),
   .live (0 : Fin 11) (physical 33),
   .live (1 : Fin 11) (physical 33),
   .live (3 : Fin 11) (physical 33),
   .live (5 : Fin 11) (physical 33),
   .live (7 : Fin 11) (physical 33),
   .live (9 : Fin 11) (physical 33),
   .live (0 : Fin 11) (physical 34),
   .live (1 : Fin 11) (physical 34),
   .live (3 : Fin 11) (physical 34),
   .live (5 : Fin 11) (physical 34),
   .live (7 : Fin 11) (physical 34),
   .live (9 : Fin 11) (physical 34),
   .done (1 : Fin 11) (some 2),
   .done (3 : Fin 11) (some 2),
   .done (4 : Fin 11) (some 2),
   .done (6 : Fin 11) (some 2),
   .done (8 : Fin 11) (some 2),
   .done (10 : Fin 11) (some 2)]

private def residueLayer_15 : List (Node 11 11) :=
  [.echo (0 : Fin 11),
   .live (0 : Fin 11) (physical 2),
   .live (0 : Fin 11) (physical 25),
   .live (1 : Fin 11) (physical 25),
   .live (2 : Fin 11) (physical 25),
   .live (4 : Fin 11) (physical 25),
   .live (6 : Fin 11) (physical 25),
   .live (8 : Fin 11) (physical 25),
   .live (10 : Fin 11) (physical 25),
   .live (0 : Fin 11) (physical 26),
   .live (1 : Fin 11) (physical 26),
   .live (2 : Fin 11) (physical 26),
   .live (4 : Fin 11) (physical 26),
   .live (6 : Fin 11) (physical 26),
   .live (8 : Fin 11) (physical 26),
   .live (10 : Fin 11) (physical 26),
   .live (0 : Fin 11) (physical 44),
   .live (2 : Fin 11) (physical 44),
   .live (4 : Fin 11) (physical 44),
   .live (6 : Fin 11) (physical 44),
   .live (8 : Fin 11) (physical 44),
   .live (10 : Fin 11) (physical 44),
   .done (0 : Fin 11) (some 0),
   .done (1 : Fin 11) (some 0),
   .done (3 : Fin 11) (some 0),
   .done (5 : Fin 11) (some 0),
   .done (7 : Fin 11) (some 0),
   .done (9 : Fin 11) (some 0),
   .done (10 : Fin 11) (some 0)]

private def residueLayer_16 : List (Node 11 11) :=
  [.echo (0 : Fin 11),
   .live (0 : Fin 11) (physical 2),
   .live (0 : Fin 11) (physical 25),
   .live (1 : Fin 11) (physical 25),
   .live (3 : Fin 11) (physical 25),
   .live (5 : Fin 11) (physical 25),
   .live (7 : Fin 11) (physical 25),
   .live (9 : Fin 11) (physical 25),
   .live (10 : Fin 11) (physical 25),
   .live (0 : Fin 11) (physical 26),
   .live (1 : Fin 11) (physical 26),
   .live (3 : Fin 11) (physical 26),
   .live (5 : Fin 11) (physical 26),
   .live (7 : Fin 11) (physical 26),
   .live (9 : Fin 11) (physical 26),
   .live (10 : Fin 11) (physical 26),
   .live (1 : Fin 11) (physical 44),
   .live (3 : Fin 11) (physical 44),
   .live (5 : Fin 11) (physical 44),
   .live (7 : Fin 11) (physical 44),
   .live (9 : Fin 11) (physical 44),
   .live (10 : Fin 11) (physical 44),
   .done (0 : Fin 11) (some 0),
   .done (1 : Fin 11) (some 0),
   .done (2 : Fin 11) (some 0),
   .done (4 : Fin 11) (some 0),
   .done (6 : Fin 11) (some 0),
   .done (8 : Fin 11) (some 0),
   .done (10 : Fin 11) (some 0)]

private theorem residue_move_0 :
    LayerStep residueObserver residueObserver residueLayer_0 8 residueLayer_1 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_1 :
    LayerStep residueObserver residueObserver residueLayer_1 8 residueLayer_2 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_2 :
    LayerStep residueObserver residueObserver residueLayer_2 1 residueLayer_3 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_3 :
    LayerStep residueObserver residueObserver residueLayer_3 3 residueLayer_4 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_4 :
    LayerStep residueObserver residueObserver residueLayer_4 2 residueLayer_5 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_5 :
    LayerStep residueObserver residueObserver residueLayer_5 0 residueLayer_6 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_6 :
    LayerStep residueObserver residueObserver residueLayer_6 0 residueLayer_5 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_7 :
    LayerStep residueObserver residueObserver residueLayer_6 2 residueLayer_7 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_8 :
    LayerStep residueObserver residueObserver residueLayer_7 3 residueLayer_8 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_9 :
    LayerStep residueObserver residueObserver residueLayer_8 1 residueLayer_9 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_10 :
    LayerStep residueObserver residueObserver residueLayer_9 8 residueLayer_10 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_11 :
    LayerStep residueObserver residueObserver residueLayer_10 8 residueLayer_11 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_12 :
    LayerStep residueObserver residueObserver residueLayer_11 0 residueLayer_12 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_13 :
    LayerStep residueObserver residueObserver residueLayer_12 0 residueLayer_11 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_14 :
    LayerStep residueObserver residueObserver residueLayer_8 5 residueLayer_13 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_15 :
    LayerStep residueObserver residueObserver residueLayer_13 8 residueLayer_14 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_16 :
    LayerStep residueObserver residueObserver residueLayer_14 4 residueLayer_15 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_17 :
    LayerStep residueObserver residueObserver residueLayer_15 0 residueLayer_16 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem residue_move_18 :
    LayerStep residueObserver residueObserver residueLayer_16 0 residueLayer_15 := by
  exact advance_exact residueObserver residueObserver _ _ _
    ((sameMembers_iff _ _).mp (by decide +kernel))

private theorem target_residue_certificate :
    PrefixCertificate residueObserver residueObserver targetWord.pairs residueLayer_11 := by
  refine ⟨residueLayer_0, initialLayer_exact residueObserver residueObserver, ?_⟩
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

private theorem competing_residue_certificate :
    PrefixCertificate residueObserver residueObserver competingWord.pairs residueLayer_15 := by
  refine ⟨residueLayer_0, initialLayer_exact residueObserver residueObserver, ?_⟩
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
  apply LayerRun.cons residue_move_17
  apply LayerRun.cons residue_move_18
  exact LayerRun.nil _

private def separatingNode : Node 11 11 := .live 5 (physical 25)

private theorem target_residue_member :
    (prefixObservation residueObserver residueObserver targetWord).1
      separatingNode :=
  (prefixCertificate_path residueObserver residueObserver targetWord
    residueLayer_11 target_residue_certificate separatingNode).mp
      (by decide)

private theorem competing_residue_not_member :
    ¬ (prefixObservation residueObserver residueObserver competingWord).1
      separatingNode := by
  intro h
  have hm := (prefixCertificate_path residueObserver residueObserver competingWord
    residueLayer_15 competing_residue_certificate separatingNode).mpr h
  exact (by decide : separatingNode ∉ residueLayer_15) hm

theorem successors_raw_signatures_different :
    fullRawSignature competingWord ≠ fullRawSignature targetWord := by
  intro h
  have hk :
      keyedPrefixObservation fullBase inner (decodedLayer fullBase fullBase)
          competingWord =
        keyedPrefixObservation fullBase inner (decodedLayer fullBase fullBase)
          targetWord :=
    congrArg (fun z : Nat × Fin 8 × FullPrefix => z.2.2) h
  have hp := canonical_depth_two_prefix_projection
    fullBase residueObserver residueObserver
    full_base_refines_residue full_base_refines_residue
    competingWord targetWord hk
  have he := congrFun (congrArg Prod.fst hp) separatingNode
  exact competing_residue_not_member (Eq.mpr he target_residue_member)

/-- The universal single-parent guard fails even if it retains the complete
successor base and carry, in addition to count and true center. -/
theorem no_uniform_single_parent_guard :
    ¬ (∀ (k : Nat) (q : Word), Ready q →
      q.pairs.length = (paddedParent k).pairs.length →
      observation inner q = observation inner (paddedParent k) →
      (stepWord q).pairs.length = (stepWord (paddedParent k)).pairs.length →
      observation fullBase (stepWord q) =
        observation fullBase (stepWord (paddedParent k)) →
      CarryParityFactor.prefixState (stepWord q) =
        CarryParityFactor.prefixState (stepWord (paddedParent k)) →
      q = paddedParent k) := by
  intro h
  have hp := parents_ready_and_original_edges
  have hc : (stepWord competingParent).pairs.length =
      (stepWord (paddedParent 4)).pairs.length := by
    rw [hp.2.2.1, hp.2.2.2]
    rfl
  have hb : observation fullBase (stepWord competingParent) =
      observation fullBase (stepWord (paddedParent 4)) := by
    rw [hp.2.2.1, hp.2.2.2]
    exact successors_same_full_base
  have hcarry : CarryParityFactor.prefixState (stepWord competingParent) =
      CarryParityFactor.prefixState (stepWord (paddedParent 4)) := by
    rw [hp.2.2.1, hp.2.2.2,
      successors_same_carry_and_image.1, successors_same_carry_and_image.2.1]
  have he := h 4 competingParent hp.2.1 rfl parents_same_inner_observation
    hc hb hcarry
  exact (by decide : competingParent ≠ paddedParent 4) he

#print axioms parents_same_complete_prefix
#print axioms parents_same_inner_observation
#print axioms parents_ready_and_original_edges
#print axioms parent_and_successor_counts
#print axioms successors_same_full_base
#print axioms successors_same_carry_and_image
#print axioms distinct_original_successors
#print axioms separating_original_parent
#print axioms successors_raw_signatures_different
#print axioms no_uniform_single_parent_guard

end P196.OriginalCountObserver.QuietGapZeroTailGuardObstruction
