import HC28ActualFlatClock
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 5000000

/-- All literal predecessor prefixes in BOTH original overflow
    modes. No header pruning, no sampled orbit, no omitted mode. -/
def gc28AllPred (ps : List (List Nat)) : List (List Nat) :=
  ps.flatMap (fun p => gc28InvPrefix (initial 0) p ++ gc28InvPrefix (initial 1) p)

def gc28AllBack (ps : List (List Nat)) : Nat → List (List Nat)
  | 0 => ps
  | n+1 => gc28AllBack (gc28AllPred ps) n

theorem gc28AllPred_complete {u v : Word} (hl : Link u v)
    (hu : 4≤u.pairs.length) (hv : 4≤v.pairs.length)
    {ps : List (List Nat)} (hp : v.pairs.take 4∈ps) :
    u.pairs.take 4∈gc28AllPred ps := by
  obtain ⟨k,hk,hw⟩ := (link_iff _ _).mp hl
  have h := gc28Inv_take4 hw hu hv
  have he : k=0 ∨ k=1 := by omega
  refine List.mem_flatMap.mpr ⟨_,hp,?_⟩
  rcases he with rfl|rfl
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

/-- Exact induction on genuine actual predecessor links; all
    actual word prefixes are consumed pairs, because the entire
    time interval has actual width at least four. -/
theorem gc28ActualBack_complete (t n : Nat)
    (hwidth : 4≤(actualWord t).pairs.length)
    (ps : List (List Nat)) (hp : (actualWord (t+n)).pairs.take 4∈ps) :
    (actualWord t).pairs.take 4∈gc28AllBack ps n := by
  induction n generalizing ps with
  | zero => exact hp
  | succ n ih =>
    have ha : 4≤(actualWord (t+n)).pairs.length :=
      Nat.le_trans hwidth (actual_pairs_width_mono t (t+n) (by omega))
    have hb : 4≤(actualWord (t+n+1)).pairs.length :=
      Nat.le_trans ha (link_pairs_mono (actual_link (t+n)))
    have hm := gc28AllPred_complete (actual_link (t+n)) ha hb hp
    exact ih (gc28AllPred ps) hm

/-- Exactly eight backward steps beginning from [3,7,7,5] exhaust
    the entire original inverse tree. Even multiplicities are kept;
    no pruning, deduplication, actual sample or external arithmetic
    oracle is used. -/
theorem gc28AllBack_eight_empty : gc28AllBack [[3,7,7,5]] 8=[] := by decide +kernel

/-- The original six-prefix target is impossible NINE steps later,
    for ANY true origin of width >=6. This excludes flat as well as
    growth, and all possible unknown literal continuations. -/
theorem gc28_actual_nine_prefix_impossible (t : Nat)
    (hwidth : 6≤(actualWord t).pairs.length) (b : Fin 4) (r : List Nat) :
    (actualWord (t+9)).pairs≠[6,14,14,10,14+b.val,10]++r := by
  intro hp
  have he : 6≤(actualWord (t+8)).pairs.length :=
    Nat.le_trans hwidth (actual_pairs_width_mono t (t+8) (by omega))
  obtain ⟨_,h8⟩ := gc28_link_inverse_six (actual_link (t+8)) he b r hp
  have h4 : (actualWord (t+8)).pairs.take 4=[3,7,7,5] := by
    have hh := congrArg (List.take 4) h8
    rw [List.take_take] at hh
    exact hh
  have hm : (actualWord (t+8)).pairs.take 4∈[[3,7,7,5]] := by rw [h4]; simp
  have hh := gc28ActualBack_complete t 8 (by omega) [[3,7,7,5]] hm
  rw [gc28AllBack_eight_empty] at hh
  simp at hh

/-- True actual pair count grows by at most one per original step. -/
theorem gc28_actual_pair_width_upper (t n : Nat) :
    (actualWord (t+n)).pairs.length≤(actualWord t).pairs.length+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := link_pairs_delta (actual_link (t+n))
    have hdelta : linkPairDelta (actualWord (t+n)).center (actualWord (t+n+1)).center≤1 := by
      unfold linkPairDelta
      split <;> omega
    change (actualWord (t+n+1)).pairs.length≤(actualWord t).pairs.length+(n+1)
    omega

/-- Uniform large-word exclusion, with no occurrence assumption:
    the bound on predecessor *time* follows from original width
    growth, not an experimental time window. -/
theorem gc28_actual_large_prefix_impossible (t : Nat)
    (hwidth : 15≤(actualWord t).pairs.length) (b : Fin 4) (r : List Nat) :
    (actualWord t).pairs≠[6,14,14,10,14+b.val,10]++r := by
  have hseed : (actualWord 0).pairs.length=1 := by decide +kernel
  have hstart := gc28_actual_pair_width_upper 0 t
  rw [Nat.zero_add,hseed] at hstart
  let a := t-9
  have hat : a+9=t := by dsimp [a]; omega
  have hprev := gc28_actual_pair_width_upper a 9
  rw [hat] at hprev
  have ha : 6≤(actualWord a).pairs.length := by omega
  intro hp
  exact gc28_actual_nine_prefix_impossible a ha b r (hat.symm ▸ hp)

/-- All nonempty literal gc28 block-family prefixes are excluded
    on every actual word of width >=15, with *either* parity and
    either preceding original overflow mode. Thus neither a flat
    nor an even-word restriction can rescue this specific proposed
    cofinal rejected-prefix supply. -/
theorem gc28_actual_large_family_impossible (t : Nat)
    (hwidth : 15≤(actualWord t).pairs.length)
    (b : Fin 4) (bs : List (Fin 4)) (r : List Nat) :
    (actualWord t).pairs≠gc28Prefix (b::bs)++r := by
  intro hp
  have hp' : (actualWord t).pairs=[6,14,14,10,14+b.val,10]++(gc28Body bs++r) := by rw [hp]; rfl
  exact gc28_actual_large_prefix_impossible t hwidth b _ hp'

/-- This is stronger than excluding genuine growth targets: it
    rules out every cofinal fixed actual literal prefix of the
    nonempty gc28 body family, including even flat targets. -/
theorem gc28_no_cofinal_actual_family (b : Fin 4) (bs : List (Fin 4)) :
    ¬(∀ B, ∃ t : Nat, ∃ r : List Nat, B≤(actualWord t).pairs.length ∧
      (actualWord t).pairs=gc28Prefix (b::bs)++r) := by
  intro h
  obtain ⟨t,r,ht,hw⟩ := h 15
  exact gc28_actual_large_family_impossible t ht b bs r hw

#print axioms gc28AllPred
#print axioms gc28AllBack
#print axioms gc28AllPred_complete
#print axioms gc28ActualBack_complete
#print axioms gc28AllBack_eight_empty
#print axioms gc28_actual_nine_prefix_impossible
#print axioms gc28_actual_pair_width_upper
#print axioms gc28_actual_large_prefix_impossible
#print axioms gc28_actual_large_family_impossible
#print axioms gc28_no_cofinal_actual_family
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
