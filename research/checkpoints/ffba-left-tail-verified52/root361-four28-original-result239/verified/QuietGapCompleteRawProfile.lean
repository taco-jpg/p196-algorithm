import P196.OriginalCountObserver.QuietGapRawPhysicalProfile
import P196.OriginalCountObserver.FixedDepthTwoImageProjection
import P196.OriginalCountObserver.WeightedPrefixComputation

/-!
Complete all-positive-padding raw profile of the accepted quiet-gap family.
All child labels are supplied by the SAME original input cap and suffix.
The nonterminal shadow and consumed true-center tags are retained.
No singleton, inverse-depth cutoff, or literal196 reachability follows here.
-/
namespace P196.OriginalCountObserver.QuietGapCompleteRawProfile

open Agent107.FoldedTransducer Agent107.FoldedDFA
open P196.OriginalForwardImage
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.RawPrefixProjection
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.WeightedPrefixComputation
open P196.OriginalCountObserver.FirstHit89QuietGapFamily
open P196.OriginalCountObserver.QuietGapCompleteCaps
open P196.OriginalCountObserver.QuietGapRawPhysicalProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem path_append {S : Type} (M : NFA S)
    {s t u : S} {xs ys : List Nat}
    (hx : NFA.Path M s xs t) (hy : NFA.Path M t ys u) :
    NFA.Path M s (xs ++ ys) u := by
  induction xs generalizing s t with
  | nil =>
    have he := (NFA.path_nil_iff M s t).mp hx
    subst t
    exact hy
  | cons a xs ih =>
    obtain ⟨v, he, hp⟩ := (NFA.path_cons_iff M s t a xs).mp hx
    exact NFA.Path.cons he (ih (s := v) (t := t) hp hy)

private theorem path_from_done {B P : Nat} (A : DFA B) (M : DFA P)
    (a : Fin P) (c : Center) {xs : List Nat} {t : Node B P}
    (hp : NFA.Path (machine A M) (.done a c) xs t) :
    xs = [] ∧ t = .done a c := by
  cases hp with
  | nil s => exact ⟨rfl, rfl⟩
  | cons he hp => exact False.elim he

private theorem path_echo {B P : Nat} (A : DFA B) (M : DFA P)
    (a : Fin B) (xs : List Nat) (t : Node B P) :
    NFA.Path (machine A M) (.echo a) xs t ↔
      t = .echo (A.run a xs) := by
  induction xs generalizing a t with
  | nil =>
    rw [NFA.path_nil_iff, DFA.run_nil]
    exact eq_comm
  | cons o os ih =>
    rw [NFA.path_cons_iff, DFA.run_cons]
    constructor
    · rintro ⟨u, he, hp⟩
      cases u with
      | echo b =>
        change b = A.step a o at he
        subst b
        exact (ih (A.step a o) t).mp hp
      | live b s => exact False.elim he
      | done b c => exact False.elim he
    · intro ht
      refine ⟨.echo (A.step a o), rfl, ?_⟩
      exact (ih (A.step a o) t).mpr ht

private def liveMeaning {B P : Nat} (M : DFA P)
    (a : Fin P) (s : State) (os : List Nat) : Node B P → Prop
  | .echo _ => False
  | .live b t =>
      ∃ xs, PairPath s xs os t.decode ∧ M.run a xs = b
  | .done b c =>
      ∃ xs ys t o, PairPath s xs ys t ∧
        Terminal t (centerValue c) ∧
        terminalExtra t (centerValue c) = some o ∧
        os = ys ++ [o] ∧ M.run a xs = b

private theorem path_live_sound {B P : Nat} (A : DFA B) (M : DFA P)
    (a : Fin P) (s : SmallState) (os : List Nat) (t : Node B P)
    (hp : NFA.Path (machine A M) (.live a s) os t) :
    liveMeaning M a s.decode os t := by
  induction os generalizing a s t with
  | nil =>
    have ht := (NFA.path_nil_iff (machine A M) (.live a s) t).mp hp
    subst t
    exact ⟨[], PairPath.nil _, rfl⟩
  | cons o os ih =>
    obtain ⟨u, he, hp'⟩ :=
      (NFA.path_cons_iff (machine A M) (.live a s) t o os).mp hp
    cases u with
    | echo b => exact False.elim he
    | live b v =>
      obtain ⟨q, hq, ho, hb⟩ := he
      subst b
      have htail := ih (M.step a q) v t hp'
      cases t with
      | echo b => exact htail
      | live b v' =>
        obtain ⟨xs, hpath, hstate⟩ := htail
        refine ⟨q :: xs, ?_, hstate⟩
        rw [ho]
        exact PairPath.cons hq hpath
      | done b c =>
        obtain ⟨xs, ys, u', e, hpath, ht, hx, hout, hstate⟩ := htail
        refine ⟨q :: xs, emit s.decode q v.decode.high :: ys,
          u', e, PairPath.cons hq hpath, ht, hx, ?_, hstate⟩
        rw [ho, hout] <;> rfl
    | done b c =>
      obtain ⟨hb, ht, hx⟩ := he
      obtain ⟨hos, htarget⟩ := path_from_done A M b c hp'
      subst os
      subst t
      exact ⟨[], [], s.decode, o, PairPath.nil _, ht, hx, rfl, hb.symm⟩


private theorem path_live_complete {B P : Nat} (A : DFA B) (M : DFA P)
    {s t : State} {xs ys : List Nat} (hp : PairPath s xs ys t)
    (a : Fin P) (b : SmallState) (hb : b.decode = s) :
    ∃ u : SmallState, u.decode = t ∧
      NFA.Path (machine A M) (.live a b) ys (.live (M.run a xs) u) := by
  induction hp generalizing a b with
  | nil s => exact ⟨b,hb,NFA.Path.nil _⟩
  | @cons s t u q xs ys he hp ih =>
    let q' : Fin 19 := ⟨q,by have hq := he.1; omega⟩
    let h' : Fin 2 := ⟨t.high,by have hh := he.2.2.1; omega⟩
    let c : SmallState := nextSmall b q' h'
    have hc : c.decode = t := by
      dsimp only [c]
      rw [nextSmall_decode,hb]
      exact he.2.2.2.2.symm
    obtain ⟨v,hv,hpath⟩ := ih (M.step a q) c hc
    refine ⟨v,hv,NFA.Path.cons ?_ hpath⟩
    change ∃ q'', Transition b.decode q'' c.decode ∧
      emit s q t.high = emit b.decode q'' c.decode.high ∧
      M.step a q = M.step a q''
    refine ⟨q,?_,?_,rfl⟩
    · simpa only [hb,hc] using he
    · rw [hb,hc]

private theorem initial_small (b : Nat) (hb : b ≤ 1) :
    ∃ s : SmallState, s.decode = initial b := by
  have h : b = 0 ∨ b = 1 := by omega
  rcases h with rfl | rfl
  · exact ⟨initialZero,rfl⟩
  · exact ⟨initialOne,rfl⟩

private theorem reached_live_path {B P : Nat} (A : DFA B) (M : DFA P)
    (w : Word) (a : Fin P) (s : SmallState) :
    reached A M w (.live a s) ↔
      ∃ b xs, b ≤ 1 ∧ PairPath (initial b) xs w.pairs s.decode ∧
        M.run M.start xs = a := by
  rw [reached_iff_path]
  constructor
  · rintro ⟨u,hu,hpath⟩
    cases u with
    | echo c =>
      have hn := (path_echo A M c w.pairs (.live a s)).mp hpath
      cases hn
    | live c t =>
      obtain ⟨hc,b,hb,ht⟩ := hu
      subst c
      obtain ⟨xs,hp,ha⟩ := path_live_sound A M M.start t w.pairs (.live a s) hpath
      exact ⟨b,xs,hb,by simpa only [ht] using hp,ha⟩
    | done c t => exact False.elim hu
  · rintro ⟨b,xs,hb,hp,ha⟩
    obtain ⟨u,hu⟩ := initial_small b hb
    obtain ⟨t,ht,hpath⟩ := path_live_complete A M hp M.start u hu
    have hts : t = s := smallState_decode_injective t s ht
    subst t
    rw [ha] at hpath
    exact ⟨.live M.start u,⟨rfl,b,hb,hu⟩,hpath⟩

private theorem reached_done_path {B P : Nat} (A : DFA B) (M : DFA P)
    (w : Word) (a : Fin P) (c : Center) :
    reached A M w (.done a c) ↔
      ∃ b xs ys t o, b ≤ 1 ∧ PairPath (initial b) xs ys t ∧
        Terminal t (centerValue c) ∧
        terminalExtra t (centerValue c) = some o ∧
        w.pairs = ys ++ [o] ∧ M.run M.start xs = a := by
  rw [reached_iff_path]
  constructor
  · rintro ⟨u,hu,hpath⟩
    cases u with
    | echo b =>
      have hn := (path_echo A M b w.pairs (.done a c)).mp hpath
      cases hn
    | live e s =>
      obtain ⟨he,b,hb,hs⟩ := hu
      subst e
      obtain ⟨xs,ys,t,o,hp,ht,hx,hout,ha⟩ :=
        path_live_sound A M M.start s w.pairs (.done a c) hpath
      exact ⟨b,xs,ys,t,o,hb,by simpa only [hs] using hp,ht,hx,hout,ha⟩
    | done e s => exact False.elim hu
  · rintro ⟨b,xs,ys,t,o,hb,hp,ht,hx,hout,ha⟩
    obtain ⟨s,hs⟩ := initial_small b hb
    obtain ⟨u,hu,hpath⟩ := path_live_complete A M hp M.start s hs
    have he : (machine A M).step (.live (M.run M.start xs) u) o (.done a c) := by
      refine ⟨ha.symm,?_,?_⟩
      · simpa only [hu] using ht
      · simpa only [hu] using hx
    have hlast : NFA.Path (machine A M) (.live (M.run M.start xs) u) [o]
        (.done a c) := NFA.Path.cons he (NFA.Path.nil _)
    refine ⟨.live M.start s,⟨rfl,b,hb,hs⟩,?_⟩
    rw [hout]
    exact path_append (machine A M) hpath hlast

private theorem zeros_snoc (k : Nat) :
    List.replicate (k+1) 0 = List.replicate k 0 ++ [0] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [List.replicate_succ,List.cons_append] using
      congrArg (List.cons 0) ih

private theorem center_zero (c : Center) :
    centerValue c = some 0 ↔ c = some 0 := by
  constructor
  · intro h
    cases c with
    | none => cases h
    | some d =>
      change some (2 * d.val) = some 0 at h
      have hv : d.val = 0 := by have he := Option.some.inj h; omega
      have hd : d = (0 : Fin 10) := Fin.ext hv
      exact congrArg some hd
  · intro h
    subst c
    rfl


def familyNodeProfile {B P : Nat} (A : DFA B) (M : DFA P)
    (k : Nat) : Node B P → Prop
  | .echo a =>
      A.run A.start (outputCap ++ List.replicate (k+1) 0) = a
  | .live a s =>
      (s.decode = zeroState ∧ ∃ front ∈ zeroCaps,
        M.run M.start (front ++ List.replicate (k+1) 0) = a) ∨
      ((s.decode = overflowState ∨ s.decode = shadowState) ∧
        ∃ front ∈ overflowZeroCaps,
          M.run M.start (front ++ List.replicate (k+1) 0) = a) ∨
      (s.decode = nineState ∧ ∃ front ∈ overflowNineCaps,
        M.run M.start (front ++ List.replicate (k+1) 9) = a)
  | .done a c =>
      c = some 0 ∧ ∃ front ∈ overflowZeroCaps,
        M.run M.start (front ++ List.replicate k 0) = a

/-- Complete raw reached-node description for the SAME family word,
including all live endpoints and the true input center of every done tag. -/
theorem family_reached_exact {B P : Nat} (A : DFA B) (M : DFA P)
    (k : Nat) (n : Node B P) :
    reached A M (family (k+1)) n ↔ familyNodeProfile A M k n := by
  cases n with
  | echo a =>
    exact reached_echo A M (family (k+1)) a
  | live a s =>
    rw [reached_live_path]
    constructor
    · rintro ⟨b,xs,hb,hp,ha⟩
      change PairPath (initial b) xs
        (outputCap ++ List.replicate (k+1) 0) s.decode at hp
      rcases (family_live_path_exact k b hb xs s.decode).mp hp with
        ⟨_,front,hm,hxs,ht⟩ | ⟨_,front,hm,hxs,ht⟩ | ⟨_,front,hm,hxs,ht⟩
      · refine Or.inl ⟨ht,front,hm,?_⟩
        simpa only [hxs] using ha
      · refine Or.inr (Or.inl ⟨ht,front,hm,?_⟩)
        simpa only [hxs] using ha
      · refine Or.inr (Or.inr ⟨ht,front,hm,?_⟩)
        simpa only [hxs] using ha
    · rintro (⟨ht,front,hm,ha⟩ | ⟨ht,front,hm,ha⟩ | ⟨ht,front,hm,ha⟩)
      · refine ⟨0,front ++ List.replicate (k+1) 0,by decide,?_,ha⟩
        exact (family_live_path_exact k 0 (by decide) _ s.decode).mpr
          (Or.inl ⟨rfl,front,hm,rfl,ht⟩)
      · refine ⟨1,front ++ List.replicate (k+1) 0,by decide,?_,ha⟩
        exact (family_live_path_exact k 1 (by decide) _ s.decode).mpr
          (Or.inr (Or.inl ⟨rfl,front,hm,rfl,ht⟩))
      · refine ⟨1,front ++ List.replicate (k+1) 9,by decide,?_,ha⟩
        exact (family_live_path_exact k 1 (by decide) _ s.decode).mpr
          (Or.inr (Or.inr ⟨rfl,front,hm,rfl,ht⟩))
  | done a c =>
    rw [reached_done_path]
    constructor
    · rintro ⟨b,xs,ys,t,o,hb,hp,ht,hx,hout,ha⟩
      change outputCap ++ List.replicate (k+1) 0 = ys ++ [o] at hout
      rw [zeros_snoc,← List.append_assoc] at hout
      have parts := List.append_inj' hout (by rfl)
      have hys : ys = outputCap ++ List.replicate k 0 := parts.1.symm
      have ho : o = 0 := (List.cons.inj parts.2).1.symm
      rw [hys] at hp
      rw [ho] at hx
      obtain ⟨_,front,hm,hxs,_,hc⟩ :=
        (family_terminal_extra_exact k b hb xs t (centerValue c)).mp ⟨hp,ht,hx⟩
      refine ⟨(center_zero c).mp hc,front,hm,?_⟩
      simpa only [hxs] using ha
    · rintro ⟨rfl,front,hm,ha⟩
      have h := (family_terminal_extra_exact k 1 (by decide)
        (front ++ List.replicate k 0) overflowState (some 0)).mpr
        ⟨rfl,front,hm,rfl,rfl,rfl⟩
      refine ⟨1,front ++ List.replicate k 0,
        outputCap ++ List.replicate k 0,overflowState,0,
        by decide,h.1,h.2.1,h.2.2,?_,ha⟩
      change outputCap ++ List.replicate (k+1) 0 =
        (outputCap ++ List.replicate k 0) ++ [0]
      rw [zeros_snoc,List.append_assoc]

def familyKeyProfile {B P : Nat} {K : Type}
    (A : DFA B) (M : DFA P) (key : Fin P → K)
    (k : Nat) : KeyNode B K → Prop
  | .echo a =>
      A.run A.start (outputCap ++ List.replicate (k+1) 0) = a
  | .live a s =>
      (s.decode = zeroState ∧ ∃ front ∈ zeroCaps,
        key (M.run M.start (front ++ List.replicate (k+1) 0)) = a) ∨
      ((s.decode = overflowState ∨ s.decode = shadowState) ∧
        ∃ front ∈ overflowZeroCaps,
          key (M.run M.start (front ++ List.replicate (k+1) 0)) = a) ∨
      (s.decode = nineState ∧ ∃ front ∈ overflowNineCaps,
        key (M.run M.start (front ++ List.replicate (k+1) 9)) = a)
  | .done a c =>
      c = some 0 ∧ ∃ front ∈ overflowZeroCaps,
        key (M.run M.start (front ++ List.replicate k 0)) = a

private theorem key_profile_exact {B P : Nat} {K : Type}
    (A : DFA B) (M : DFA P) (key : Fin P → K) (k : Nat) (n : KeyNode B K) :
    (∃ s, familyNodeProfile A M k s ∧ nodeKey key s = n) ↔
      familyKeyProfile A M key k n := by
  cases n with
  | echo a =>
    constructor
    · rintro ⟨s,hs,he⟩
      cases s with
      | echo b =>
        change (KeyNode.echo b : KeyNode B K) = KeyNode.echo a at he
        cases he
        exact hs
      | live b t => cases he
      | done b c => cases he
    · intro h
      exact ⟨.echo a,h,rfl⟩
  | live a t =>
    constructor
    · rintro ⟨s,hs,he⟩
      cases s with
      | echo b => cases he
      | live b u =>
        change (KeyNode.live (key b) u : KeyNode B K) = KeyNode.live a t at he
        cases he
        rcases hs with ⟨ht,front,hm,hv⟩ | ⟨ht,front,hm,hv⟩ | ⟨ht,front,hm,hv⟩
        · exact Or.inl ⟨ht,front,hm,congrArg key hv⟩
        · exact Or.inr (Or.inl ⟨ht,front,hm,congrArg key hv⟩)
        · exact Or.inr (Or.inr ⟨ht,front,hm,congrArg key hv⟩)
      | done b c => cases he
    · rintro (⟨ht,front,hm,hv⟩ | ⟨ht,front,hm,hv⟩ | ⟨ht,front,hm,hv⟩)
      · refine ⟨.live (M.run M.start (front ++ List.replicate (k+1) 0)) t,
          Or.inl ⟨ht,front,hm,rfl⟩,?_⟩
        exact congrArg (fun z : K => (KeyNode.live z t : KeyNode B K)) hv
      · refine ⟨.live (M.run M.start (front ++ List.replicate (k+1) 0)) t,
          Or.inr (Or.inl ⟨ht,front,hm,rfl⟩),?_⟩
        exact congrArg (fun z : K => (KeyNode.live z t : KeyNode B K)) hv
      · refine ⟨.live (M.run M.start (front ++ List.replicate (k+1) 9)) t,
          Or.inr (Or.inr ⟨ht,front,hm,rfl⟩),?_⟩
        exact congrArg (fun z : K => (KeyNode.live z t : KeyNode B K)) hv
  | done a c =>
    constructor
    · rintro ⟨s,hs,he⟩
      cases s with
      | echo b => cases he
      | live b t => cases he
      | done b d =>
        change (KeyNode.done (key b) d : KeyNode B K) = KeyNode.done a c at he
        cases he
        obtain ⟨hc,front,hm,hv⟩ := hs
        exact ⟨hc,front,hm,congrArg key hv⟩
    · rintro ⟨hc,front,hm,hv⟩
      refine ⟨.done (M.run M.start (front ++ List.replicate k 0)) c,
        ⟨hc,front,hm,rfl⟩,?_⟩
      exact congrArg (fun z : K => (KeyNode.done z c : KeyNode B K)) hv

/-- Every key is attached to the SAME listed cap word; equal child keys
may coalesce, but no parent, physical endpoint, or done center is discarded. -/
theorem keyed_family_profile_exact {B P : Nat} {K : Type}
    (A : DFA B) (M : DFA P) (key : Fin P → K) (k : Nat) :
    keyedPrefixObservation A M key (family (k+1)) =
      (familyKeyProfile A M key k,some 0) := by
  apply Prod.ext
  · funext n
    apply propext
    change (∃ s, reached A M (family (k+1)) s ∧ nodeKey key s = n) ↔ _
    simp only [family_reached_exact]
    exact key_profile_exact A M key k n
  · rfl


theorem family_pair_count (k : Nat) :
    (family k).pairs.length = 13 + k := by
  change (outputCap ++ List.replicate k 0).length = 13 + k
  rw [List.length_append,List.length_replicate]
  rfl

private theorem carry_zeros (k : Nat) :
    (List.replicate k 0).foldl CarryParityFactor.next (0 : Fin 8) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (List.replicate k 0).foldl CarryParityFactor.next
      (CarryParityFactor.next 0 0) = 0
    exact ih

theorem family_carry_zero (k : Nat) :
    CarryParityFactor.prefixState (family k) = 0 := by
  change (outputCap ++ List.replicate k 0).foldl
    CarryParityFactor.next (0 : Fin 8) = 0
  rw [List.foldl_append]
  have hcap : outputCap.foldl CarryParityFactor.next (0 : Fin 8) = 0 := by decide
  rw [hcap]
  exact carry_zeros k

/-- The complete actual six-coordinate, depth-two, counted carry signature.
The profile uses decoded inner layers of every SAME cap word. -/
theorem full_raw_family_profile (k : Nat) :
    fullRawSignature (family (k+1)) =
      (13 + (k+1),(0 : Fin 8),
        (familyKeyProfile fullBase inner
          (decodedLayer fullBase fullBase) k,some 0)) := by
  unfold fullRawSignature
  apply Prod.ext
  · exact family_pair_count (k+1)
  · apply Prod.ext
    · exact family_carry_zero (k+1)
    · exact keyed_family_profile_exact fullBase inner
        (decodedLayer fullBase fullBase) k

#print axioms family_reached_exact
#print axioms keyed_family_profile_exact
#print axioms family_pair_count
#print axioms family_carry_zero
#print axioms full_raw_family_profile

end P196.OriginalCountObserver.QuietGapCompleteRawProfile
