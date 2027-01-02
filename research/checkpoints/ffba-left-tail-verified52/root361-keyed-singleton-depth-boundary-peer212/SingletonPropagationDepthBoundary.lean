import P196.OriginalCountObserver.HistoryTenBadSingleton

/-!
A keyed predecessor transfer for the exact original map.
The decoded outer layer preserves a matching parent's pair count and
inner observation. It does not preserve that parent's carry factor,
full raw depth-two observation, or fixed-depth history membership.

A singleton transfer therefore raises the observer level. The two final
theorems consume the explicitly exported base singleton of badTarget;
they do not assert uniform H10 singleton propagation.
-/
namespace P196.OriginalCountObserver.SingletonPropagationDepthBoundary

open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.CorrelatedPredecessorEquality
open P196.OriginalCountObserver.RawPrefixProjection
open P196.OriginalCountObserver.FixedDepthTwoBase
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.HistoryTenBadSingleton

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem endTag_key_transfer {B P : Nat} {K : Type}
    (key : Fin P → K) (s t : Node B P)
    (d : Nat) (a : Fin P) (ci oc : Option Nat)
    (he : nodeKey key s = nodeKey key t)
    (hs : endTag d a ci oc s) :
    ∃ b : Fin P, key b = key a ∧ endTag d b ci oc t := by
  cases s with
  | echo x =>
      exact False.elim hs
  | live x z =>
      rcases hs with ⟨hd, hxa, ht, hx, hc⟩
      subst x
      cases t with
      | echo y => cases he
      | live b z' =>
          change (KeyNode.live (key a) z : KeyNode B K) =
            (KeyNode.live (key b) z' : KeyNode B K) at he
          injection he with hk hz
          subst z'
          exact ⟨b, hk.symm, hd, rfl, ht, hx, hc⟩
      | done b c => cases he
  | done x c =>
      rcases hs with ⟨hd, hxa, hci, hoc⟩
      subst x
      cases t with
      | echo y => cases he
      | live b z => cases he
      | done b c' =>
          change (KeyNode.done (key a) c : KeyNode B K) =
            (KeyNode.done (key b) c' : KeyNode B K) at he
          injection he with hk hc
          subst c'
          exact ⟨b, hk.symm, hd, rfl, hci, hoc⟩

/-- The matched predecessor retains the same growth count, live physical
state or true done center. Its label is compared through the supplied key. -/
theorem keyed_same_count_predecessor {B P : Nat} {K : Type}
    (A : DFA B) (M : DFA P) (key : Fin P → K)
    (v w p : Word)
    (hc : v.pairs.length = w.pairs.length)
    (he : keyedPrefixObservation A M key v =
      keyedPrefixObservation A M key w)
    (hp : Ready p) (hv : v = stepWord p) :
    ∃ q : Word, Ready q ∧ w = stepWord q ∧
      q.pairs.length = p.pairs.length ∧
      key (M.run M.start q.pairs) = key (M.run M.start p.pairs) ∧
      q.center = p.center := by
  let d := v.pairs.length - p.pairs.length
  have hbound := original_pair_count p hp
  rw [← hv] at hbound
  have hd : p.pairs.length + d = v.pairs.length := by
    unfold d
    omega
  have hread : readsPredecessor A M v d
      (M.run M.start p.pairs) p.center :=
    (readsPredecessor_iff A M v d
      (M.run M.start p.pairs) p.center).mpr
      ⟨p, hp, hv, hd, rfl, rfl⟩
  obtain ⟨s, hrs, htag⟩ := hread
  have hset :
      (keyedPrefixObservation A M key v).1 =
        (keyedPrefixObservation A M key w).1 :=
    congrArg (fun z : (KeyNode B K → Prop) × Option Nat => z.1) he
  have hcenter : v.center = w.center :=
    congrArg (fun z : (KeyNode B K → Prop) × Option Nat => z.2) he
  have hmember : (keyedPrefixObservation A M key v).1 (nodeKey key s) :=
    ⟨s, hrs, rfl⟩
  have hmember' : (keyedPrefixObservation A M key w).1 (nodeKey key s) :=
    Eq.mp (congrArg (fun f : KeyNode B K → Prop => f (nodeKey key s)) hset)
      hmember
  obtain ⟨t, hrt, hkey⟩ := hmember'
  have htag' : endTag d (M.run M.start p.pairs) p.center w.center s := by
    simpa only [hcenter] using htag
  obtain ⟨b, hb, htb⟩ :=
    endTag_key_transfer key s t d (M.run M.start p.pairs)
      p.center w.center hkey.symm htag'
  obtain ⟨q, hq, hw, hcount, hrun, hqc⟩ :=
    (readsPredecessor_iff A M w d b p.center).mp ⟨t, hrt, htb⟩
  refine ⟨q, hq, hw, ?_, ?_, hqc⟩
  · omega
  · exact (congrArg key hrun).trans hb

/-- Full raw depth-two equality gives a parent with the same count and
inner observer observation. No parent H10 or carry equality is asserted. -/
theorem full_raw_parent_observation (p v : Word) (hp : Ready p)
    (he : fullRawSignature v = fullRawSignature (stepWord p)) :
    ∃ q : Word, Ready q ∧ v = stepWord q ∧
      q.pairs.length = p.pairs.length ∧
      observation inner q = observation inner p := by
  have hc : (stepWord p).pairs.length = v.pairs.length :=
    (congrArg Prod.fst he).symm
  have hk :
      keyedPrefixObservation fullBase inner (decodedLayer fullBase fullBase)
          (stepWord p) =
        keyedPrefixObservation fullBase inner (decodedLayer fullBase fullBase) v :=
    (congrArg (fun z : Nat × Fin 8 × FullPrefix => z.2.2) he).symm
  obtain ⟨q, hq, hv, hcount, hdecoded, hcenter⟩ :=
    keyed_same_count_predecessor fullBase inner (decodedLayer fullBase fullBase)
      (stepWord p) v p hc hk hp rfl
  have hr :
      (fun s : Node BaseSize BaseSize => reached fullBase fullBase q s) =
        (fun s : Node BaseSize BaseSize => reached fullBase fullBase p s) :=
    hdecoded
  have hpref : prefixObservation fullBase fullBase q =
      prefixObservation fullBase fullBase p := by
    refine Prod.ext ?_ hcenter
    funext s
    apply propext
    constructor
    · intro h
      have hq' := (reached_iff_path fullBase fullBase q s).mpr h
      have hp' : reached fullBase fullBase p s :=
        Eq.mp (congrArg (fun f : Node BaseSize BaseSize → Prop => f s) hr) hq'
      exact (reached_iff_path fullBase fullBase p s).mp hp'
    · intro h
      have hp' := (reached_iff_path fullBase fullBase p s).mpr h
      have hq' : reached fullBase fullBase q s :=
        Eq.mpr (congrArg (fun f : Node BaseSize BaseSize → Prop => f s) hr) hp'
      exact (reached_iff_path fullBase fullBase q s).mp hq'
  refine ⟨q, hq, hv, hcount, ?_⟩
  exact counted_prefix_observation_eq fullBase fullBase q p hcount hpref

/-- Count, true center, and one observer state determine a Ready word. -/
def CountedReadySingleton {N : Nat} (M : DFA N) (w : Word) : Prop :=
  ∀ v : Word, Ready v → v.pairs.length = w.pairs.length →
    observation M v = observation M w → v = w

/-- The observer in the conclusion is one level stronger than the one
in the premise. This is not a fixed-observer closure theorem. -/
theorem counted_singleton_step {B P : Nat}
    (A : DFA B) (M : DFA P) (p : Word)
    (hp : Ready p) (hs : CountedReadySingleton M p) :
    CountedReadySingleton (observer A M) (stepWord p) := by
  intro v hv hc he
  obtain ⟨q, hq, hstep, hcount, hobs⟩ :=
    observer_matches_same_count_predecessor A M (stepWord p) v p
      he.symm hc.symm hp rfl
  have hqp : q = p := hs q hq hcount hobs
  simpa only [hqp] using hstep

private theorem bad_target_base_singleton :
    CountedReadySingleton fullBase badTarget := by
  intro v hv hc he
  exact bad_target_base_fibre_singleton v hv hc he

/-- Direct reuse of the exported count-plus-base singleton proof. -/
theorem bad_first_full_fibre_singleton (v : Word) (hv : Ready v)
    (he : fullRawSignature v = fullRawSignature (stepWord badTarget)) :
    v = stepWord badTarget := by
  have hs := counted_singleton_step fullBase fullBase badTarget
    bad_target_ready bad_target_base_singleton
  have hp := counted_carry_depth_one_projection v (stepWord badTarget) he
  have hc : v.pairs.length = (stepWord badTarget).pairs.length :=
    congrArg Prod.fst hp
  have hprefix : prefixObservation fullBase fullBase v =
      prefixObservation fullBase fullBase (stepWord badTarget) :=
    congrArg (fun z => z.2.2) hp
  exact hs v hv hc
    (counted_prefix_observation_eq fullBase fullBase v (stepWord badTarget)
      hc hprefix)

/-- A second exact transfer is possible because the starting singleton
uses the base observation. The full raw depth-two level is now consumed. -/
theorem bad_second_full_fibre_singleton (v : Word) (hv : Ready v)
    (he : fullRawSignature v =
      fullRawSignature (stepWord (stepWord badTarget))) :
    v = stepWord (stepWord badTarget) := by
  have hr : Ready (stepWord badTarget) :=
    P196.OriginalArithmeticGuard.ready_foldPrefix
      (NormalizationBridge.admissible_next _ _
        (ready_admissible bad_target_ready))
  obtain ⟨q, hq, hstep, hcount, hobs⟩ :=
    full_raw_parent_observation (stepWord badTarget) v hr he
  have hs := counted_singleton_step fullBase fullBase badTarget
    bad_target_ready bad_target_base_singleton
  have hqeq : q = stepWord badTarget := hs q hq hcount hobs
  simpa only [hqeq] using hstep

#print axioms keyed_same_count_predecessor
#print axioms full_raw_parent_observation
#print axioms counted_singleton_step
#print axioms bad_first_full_fibre_singleton
#print axioms bad_second_full_fibre_singleton

end P196.OriginalCountObserver.SingletonPropagationDepthBoundary
