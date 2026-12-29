import HCActualCofinalPrefixTree
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Literal ORIGINAL transducer row enumeration for a specified emitted
    coefficient. It preserves exact carry states, and does not permit
    terminal-extra output as an ordinary consumed pair. -/
def gc28OutStep (ss : List State) (o : Nat) : List State :=
  ss.flatMap fun s => (List.finRange 19).flatMap fun q =>
    (List.finRange 2).filterMap fun b =>
      if Transition s q.val (nextState s q.val b.val) ∧ emit s q.val b.val=o
      then some (nextState s q.val b.val) else none

def gc28OutPrefix (ss : List State) : List Nat → List State
  | [] => ss
  | a::as => gc28OutPrefix (gc28OutStep ss a) as

theorem gc28OutStep_complete {ss : List State} {s t : State} (hs : s∈ss)
    {q : Nat} (he : Transition s q t) : t∈gc28OutStep ss (emit s q t.high) := by
  have he0 := he
  obtain ⟨hq,_,hb,_,ht⟩ := he
  let i : Fin 19 := ⟨q,by omega⟩
  let j : Fin 2 := ⟨t.high,by omega⟩
  apply List.mem_flatMap.mpr
  refine ⟨s,hs,List.mem_flatMap.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩⟩
  apply List.mem_filterMap.mpr
  refine ⟨j,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩
  have hstate : nextState s i.val j.val=t := ht.symm
  have he' : Transition s i.val t := he0
  rw [hstate]
  simp [he',show emit s i.val j.val=emit s q t.high from rfl]

/-- Any genuine literal output prefix, short enough not to use a
    terminal extra, gives a nonempty reachable carry set in the exact
    output-prefix enumeration. -/
theorem gc28OutPrefix_complete {s : State} {u v : Word} (hw : Walk s u v)
    (ss : List State) (hs : s∈ss) (p r : List Nat)
    (hp : v.pairs=p++r) (hlen : p.length≤u.pairs.length) :
    gc28OutPrefix ss p≠[] := by
  induction hw generalizing ss p r with
  | stop s c ht =>
    have hnil : p=[] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst p
    intro he
    change ss=[] at he
    simp [he] at hs
  | more s t q u v he hw ih =>
    cases p with
    | nil =>
      intro hnil
      change ss=[] at hnil
      simp [hnil] at hs
    | cons a p =>
      have hcons : emit s q t.high::v.pairs=a::(p++r) := hp
      have ha := (List.cons.inj hcons).1
      have hv := (List.cons.inj hcons).2
      have ht : t∈gc28OutStep ss a := by rw [←ha]; exact gc28OutStep_complete hs he
      have hlen' : p.length≤u.pairs.length := by
        change p.length+1≤u.pairs.length+1 at hlen
        omega
      exact ih (gc28OutStep ss a) ht p r hv hlen'

/-- Exact original flat-mode Walk cannot increase folded-pair count. -/
theorem gc28Walk_flat_length {s : State} {u v : Word} (hw : Walk s u v)
    (h0 : s.overflow=0) : v.pairs.length=u.pairs.length := by
  induction hw with
  | stop s c ht => simp [terminalExtra,h0]
  | more s t q u v he hw ih =>
    have ht : t.overflow=0 := by rw [he.2.2.2.2]; exact h0
    have h := ih ht
    simp [push,h]

/-- True growth forces initial overflow 1, not a relaxed union of
    flat and growth paths. -/
theorem gc28Link_growth_walk {u v : Word} (hl : Link u v)
    (hg : u.pairs.length<v.pairs.length) : Walk (initial 1) u v := by
  obtain ⟨b,hb,hw⟩ := (link_iff u v).mp hl
  have h : b=0 ∨ b=1 := by omega
  rcases h with rfl|rfl
  · have hh := gc28Walk_flat_length hw rfl
    omega
  · exact hw

/-- All four initial return blocks of the old true bad gc28 family
    are physically impossible immediately after a genuine growth
    step (once the prefix fits in consumed pairs). -/
theorem gc28_growth_dead_six : ∀ b : Fin 4,
    gc28OutPrefix [initial 1] [6,14,14,10,14+b.val,10]=[] := by
  decide +kernel

theorem gc28_growth_prefix_impossible {u v : Word} (hl : Link u v)
    (hg : u.pairs.length<v.pairs.length) (hlen : 6≤u.pairs.length)
    (b : Fin 4) (r : List Nat) :
    v.pairs≠[6,14,14,10,14+b.val,10]++r := by
  intro hp
  have hw := gc28Link_growth_walk hl hg
  have hne := gc28OutPrefix_complete hw [initial 1] (by simp)
    [6,14,14,10,14+b.val,10] r hp (by simpa using hlen)
  exact hne (gc28_growth_dead_six b)

/-- Consequently the old uniform bad four-block family cannot supply
    even one nonempty block as a COFINAL fixed true growth prefix.
    This is a genuine inverse obstruction, not an actual sample. -/
theorem gc28_nonempty_not_cofinal_growth_prefix (b : Fin 4) (bs : List (Fin 4)) :
    ¬CofinalGrowthPrefix (gc28Prefix (b::bs)) := by
  intro h
  obtain ⟨t,r,hB,hg,hw⟩ := h 6
  have hp : (actualWord (t+1)).pairs=[6,14,14,10,14+b.val,10]++(gc28Body bs++r) := by
    rw [hw]
    rfl
  exact gc28_growth_prefix_impossible (actual_link t) hg hB b _ hp

#print axioms gc28OutStep
#print axioms gc28OutPrefix
#print axioms gc28OutStep_complete
#print axioms gc28OutPrefix_complete
#print axioms gc28Walk_flat_length
#print axioms gc28Link_growth_walk
#print axioms gc28_growth_dead_six
#print axioms gc28_growth_prefix_impossible
#print axioms gc28_nonempty_not_cofinal_growth_prefix
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
