import HeadAlias
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedTransducer Agent107.FoldedDFA Fusion196.Forward FoldedDecimal
open FinitePrefixCertificate ProductTest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Every physical output head is one of the 20 possible observations,
    including the empty coefficient list. -/
theorem link_head_bound {u v : Word} (hl : Link u v) {n : Nat}
    (hh : v.pairs.head? = some n) : n < 19 := by
  obtain ⟨L,q,ha,_,rfl⟩ := hl
  have hn := NormalizationBridge.admissible_next q L ha
  obtain ⟨xs,hxs⟩ := List.head?_eq_some_iff.mp hh
  have hm : n ∈ (foldPrefix (nextWidth q L) (nextColumns q L)).pairs := by
    rw [hxs]
    simp
  change n ∈ List.ofFn _ at hm
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hm
  have hb := hn.2.2.1 i.val (by have := i.isLt; omega)
  omega

def decodeHead (k : Fin 20) : Option Nat :=
  if k.val=0 then none else some (k.val-1)

theorem physical_head_code {u v : Word} (hl : Link u v) :
    ∃ k : Fin 20, decodeHead k = v.pairs.head? := by
  cases h : v.pairs.head? with
  | none => exact ⟨0,rfl⟩
  | some n =>
    refine ⟨⟨n+1,by have := link_head_bound hl h; omega⟩,?_⟩
    simp [decodeHead]

def headProbe (j : Option Nat) : DFA 3 where
  positive := by decide
  step a q := if a.val=0 then if some q=j then 1 else 2 else a
  final a _ := if a.val=0 then decide (none ≠ j) else decide (a.val ≠ 1)

theorem probe_sink (j : Option Nat) (a : Fin 3) (ha : a.val ≠ 0) (xs : List Nat) :
    (headProbe j).run a xs = a := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    rw [DFA.run_cons]
    have hs : (headProbe j).step a q = a := by simp [headProbe,ha]
    rwa [hs]

theorem probe_exact (j : Option Nat) (w : Word) :
    (headProbe j).accepts w ↔ w.pairs.head? ≠ j := by
  rcases w with ⟨xs,c⟩
  cases xs with
  | nil => simp [headProbe,DFA.accepts,DFA.start,DFA.run_nil]
  | cons q qs =>
    unfold DFA.accepts
    rw [DFA.run_cons]
    by_cases h : some q = j
    · have hs : (headProbe j).step (headProbe j).start q = 1 := by simp [headProbe,DFA.start,h]
      rw [hs,probe_sink j 1 (by decide)]
      simp [headProbe,h]
    · have hs : (headProbe j).step (headProbe j).start q = 2 := by simp [headProbe,DFA.start,h]
      rw [hs,probe_sink j 2 (by decide)]
      simp [headProbe,h]

def firstProbe (k : Fin 20) : DFA (count 3) := maskFilter (headProbe (decodeHead k))
def secondProbe (k : Fin 20) : DFA (count (count 3)) := maskFilter (firstProbe k)

theorem first_probe_exact (k : Fin 20) (w : Word) :
    (firstProbe k).accepts w ↔ allMask (Heads obs1 w) (fun h => h ≠ decodeHead k) := by
  rw [first_mask_exact]
  unfold firstProbe
  rw [mask_accept_iff]
  exact forall_congr' (fun v => imp_congr_right (fun _ => probe_exact _ v))

theorem second_probe_exact (k : Fin 20) (w : Word) :
    (secondProbe k).accepts w ↔ allMask (Heads obs2 w) (fun h => h ≠ decodeHead k) := by
  rw [second_mask_exact]
  unfold secondProbe
  rw [mask_accept_iff]
  exact forall_congr' (fun v => imp_congr_right (fun _ => (first_probe_exact k v).trans (first_mask_exact v _)))

theorem first_head_coded (w : Word) (h : Option Nat) (hh : h ∈ Heads obs1 w) :
    ∃ k : Fin 20, decodeHead k = h := by
  obtain ⟨v,hv,rfl⟩ := (first_head_exact w h).1 hh
  exact physical_head_code hv

theorem second_head_coded (w : Word) (h : Option Nat) (hh : h ∈ Heads obs2 w) :
    ∃ k : Fin 20, decodeHead k = h := by
  obtain ⟨v,z,_,hz,rfl⟩ := (second_head_exact w h).1 hh
  exact physical_head_code hz

theorem coded_masks_complete (a b : List (Option Nat))
    (ha : ∀ h ∈ a, ∃ k : Fin 20, decodeHead k = h)
    (hb : ∀ h ∈ b, ∃ k : Fin 20, decodeHead k = h)
    (H : ∀ k : Fin 20, allMask a (fun h => h ≠ decodeHead k) ↔
      allMask b (fun h => h ≠ decodeHead k)) : ∀ h, h ∈ a ↔ h ∈ b := by
  apply (singleton_complete a b).1
  intro j
  by_cases hj : ∃ k : Fin 20, decodeHead k = j
  · obtain ⟨k,rfl⟩ := hj
    exact H k
  · have ha' : allMask a (fun h => h ≠ j) := by
      intro h hh he
      obtain ⟨k,hk⟩ := ha h hh
      exact hj ⟨k,hk.trans he⟩
    have hb' : allMask b (fun h => h ≠ j) := by
      intro h hh he
      obtain ⟨k,hk⟩ := hb h hh
      exact hj ⟨k,hk.trans he⟩
    exact ⟨fun _ => hb',fun _ => ha'⟩

/-- A finite, mask-independent carrier for the complete canonical
    observation quotient. Raw machine states may carry redundant details;
    their semantic quotient is exactly simultaneous head residuals. -/
abbrev RawHeadSignature := Fin 20 → Fin (count 3) × Fin (count (count 3))

def rawHeadSignature (xs : List Nat) : RawHeadSignature :=
  fun k => ((firstProbe k).run (firstProbe k).start xs,(secondProbe k).run (secondProbe k).start xs)

theorem raw_sig_first {xs ys : List Nat} (H : rawHeadSignature xs = rawHeadSignature ys) :
    HeadResidual obs1 xs ys := by
  intro tail c
  apply coded_masks_complete _ _ (first_head_coded _) (first_head_coded _)
  intro k
  rw [←first_probe_exact,←first_probe_exact]
  unfold DFA.accepts
  change (firstProbe k).final ((firstProbe k).run (firstProbe k).start (xs++tail)) c = true ↔
    (firstProbe k).final ((firstProbe k).run (firstProbe k).start (ys++tail)) c = true
  rw [DFA.run_append,DFA.run_append]
  have he := congrArg Prod.fst (congrFun H k)
  change (firstProbe k).run (firstProbe k).start xs = (firstProbe k).run (firstProbe k).start ys at he
  rw [he]

theorem raw_sig_second {xs ys : List Nat} (H : rawHeadSignature xs = rawHeadSignature ys) :
    HeadResidual obs2 xs ys := by
  intro tail c
  apply coded_masks_complete _ _ (second_head_coded _) (second_head_coded _)
  intro k
  rw [←second_probe_exact,←second_probe_exact]
  unfold DFA.accepts
  change (secondProbe k).final ((secondProbe k).run (secondProbe k).start (xs++tail)) c = true ↔
    (secondProbe k).final ((secondProbe k).run (secondProbe k).start (ys++tail)) c = true
  rw [DFA.run_append,DFA.run_append]
  have he := congrArg Prod.snd (congrFun H k)
  change (secondProbe k).run (secondProbe k).start xs = (secondProbe k).run (secondProbe k).start ys at he
  rw [he]

/-- Exact canonical equivalence, expressed using only 20 singleton
    complement languages and the two depths, rather than arbitrary masks. -/
theorem canonical_head_signature (xs ys : List Nat) :
    (HeadResidual obs1 xs ys ∧ HeadResidual obs2 xs ys) ↔
    ∀ (tail : List Nat) (c : Option Nat) (k : Fin 20),
      ((firstProbe k).accepts ⟨xs++tail,c⟩ ↔ (firstProbe k).accepts ⟨ys++tail,c⟩) ∧
      ((secondProbe k).accepts ⟨xs++tail,c⟩ ↔ (secondProbe k).accepts ⟨ys++tail,c⟩) := by
  constructor
  · intro H tail c k
    rw [first_probe_exact,first_probe_exact,second_probe_exact,second_probe_exact]
    exact ⟨(mask_complete _ _).2 (H.1 tail c) _,(mask_complete _ _).2 (H.2 tail c) _⟩
  · intro H
    constructor
    · intro tail c
      apply coded_masks_complete _ _ (first_head_coded _) (first_head_coded _)
      intro k
      rw [←first_probe_exact,←first_probe_exact]
      exact (H tail c k).1
    · intro tail c
      apply coded_masks_complete _ _ (second_head_coded _) (second_head_coded _)
      intro k
      rw [←second_probe_exact,←second_probe_exact]
      exact (H tail c k).2

#print axioms link_head_bound
#print axioms physical_head_code
#print axioms probe_sink
#print axioms probe_exact
#print axioms first_probe_exact
#print axioms second_probe_exact
#print axioms first_head_coded
#print axioms second_head_coded
#print axioms coded_masks_complete
#print axioms raw_sig_first
#print axioms raw_sig_second
#print axioms canonical_head_signature
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
