import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! Finite, kernel-checkable tables for complete-prefix inverse coverage.
A table is a superset of necessary prefixes, never an existence assertion. -/
namespace UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixTables
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

inductive DigitTrie where
  | node (finish : Bool) (children : List (Nat × DigitTrie))

def emptyTrie : DigitTrie := .node false []

def trieChild (a : Nat) : List (Nat × DigitTrie) → DigitTrie
  | [] => emptyTrie
  | (b,t)::rest => if a=b then t else trieChild a rest

def trieContains : List Nat → DigitTrie → Bool
  | [], .node finish _ => finish
  | a::xs, .node _ children => trieContains xs (trieChild a children)

def trieWords : Nat → DigitTrie → List (List Nat)
  | 0, .node finish _ => if finish=true then [[]] else []
  | n+1, .node _ children =>
      children.flatMap fun entry => (trieWords n entry.2).map (entry.1::·)

theorem trie_contains_empty (xs : List Nat) : trieContains xs emptyTrie=false := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

private theorem child_contains_member
    (xs : List Nat) (a : Nat) (children : List (Nat × DigitTrie))
    (h : trieContains xs (trieChild a children)=true) :
    ∃ t, (a,t)∈children ∧ trieContains xs t=true := by
  revert h
  induction children with
  | nil =>
    intro h
    have hbad : false=true := (trie_contains_empty xs).symm.trans h
    cases hbad
  | cons entry rest ih =>
    intro h
    obtain ⟨b,t⟩ := entry
    by_cases hab : a=b
    · simp only [trieChild,if_pos hab] at h
      subst b
      exact ⟨t,List.mem_cons_self,h⟩
    · simp only [trieChild,if_neg hab] at h
      obtain ⟨u,hu,hh⟩ := ih h
      exact ⟨u,List.mem_cons_of_mem (b,t) hu,hh⟩

theorem trie_words_cover (xs : List Nat) (tree : DigitTrie)
    (h : trieContains xs tree=true) :
    xs∈trieWords xs.length tree := by
  induction xs generalizing tree with
  | nil =>
    cases tree with
    | node finish children =>
      change finish=true at h
      change []∈(if finish=true then [[]] else [])
      rw [if_pos h]
      exact List.mem_cons_self
  | cons a xs ih =>
    cases tree with
    | node finish children =>
      change trieContains xs (trieChild a children)=true at h
      obtain ⟨t,ht,hcontains⟩ := child_contains_member xs a children h
      simp only [List.length_cons,trieWords]
      apply List.mem_flatMap.mpr
      refine ⟨(a,t),ht,?_⟩
      exact List.mem_map.mpr ⟨xs,ih t hcontains,rfl⟩

structure PrefixConfig where
  sourceInlet : Nat
  residualInlet : Nat
  sourceReverse : Nat
  leadingPad : Nat
  literalLeading : Bool
  seeds : List (List Nat)
  reflectedPorts : List Nat
  prepend : List Nat

def prefixPad (cfg : PrefixConfig) (r : Nat) : Nat :=
  if cfg.literalLeading then cfg.leadingPad else cfg.leadingPad+r

def runPrefix (cfg : PrefixConfig) (target : List Nat) : List (List Nat) :=
  cfg.seeds.flatMap fun seed =>
    cfg.reflectedPorts.flatMap fun r =>
      prefixPreimages (cfg.prepend++target) seed
        cfg.sourceInlet cfg.residualInlet cfg.sourceReverse r (prefixPad cfg r)

def inverseCheck (cfg : PrefixConfig) (targets : List (List Nat))
    (out : DigitTrie) : Bool :=
  targets.all fun target => (runPrefix cfg target).all fun xs => trieContains xs out

theorem inverse_check_append (cfg : PrefixConfig)
    (A B : List (List Nat)) (out : DigitTrie)
    (hA : inverseCheck cfg A out=true)
    (hB : inverseCheck cfg B out=true) :
    inverseCheck cfg (A++B) out=true := by
  simp only [inverseCheck] at hA hB
  change (A++B).all (fun target =>
    (runPrefix cfg target).all (fun xs => trieContains xs out))=true
  rw [List.all_append,hA,hB] <;> rfl

theorem inverse_check_sound (cfg : PrefixConfig)
    (targets : List (List Nat)) (out : DigitTrie)
    (hc : inverseCheck cfg targets out=true)
    (target xs : List Nat) (ht : target∈targets)
    (hx : xs∈runPrefix cfg target) : trieContains xs out=true := by
  have h := List.all_eq_true.mp hc target ht
  exact List.all_eq_true.mp h xs hx

/-- The table input is the actual prefix of the full map. Both reflected
inlets and the terminal pad remain explicit in the supplied whole equality. -/
theorem run_prefix_cover
    (cfg : PrefixConfig) (X seed target Z : List Nat) (h j t : Nat)
    (hX : bounded X)
    (hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned X cfg.sourceInlet h))
    (hl : cfg.sourceInlet≤1) (hh : h≤1)
    (hi : cfg.residualInlet≤1) (hj : j≤1)
    (hlen : (cfg.prepend++target).length≤X.length)
    (hseed : ∃ R, X=seed++R) (hseedmem : seed∈cfg.seeds)
    (hsource : exitCarry X.reverse h=cfg.sourceReverse)
    (hport : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X cfg.sourceInlet h).reverse j
        ∈cfg.reflectedPorts)
    (hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X cfg.sourceInlet h)
      cfg.residualInlet j
      (prefixPad cfg (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X cfg.sourceInlet h).reverse j)) t
        =(cfg.prepend++target)++Z) :
    X.take (cfg.prepend++target).length∈runPrefix cfg target := by
  have hp := prefix_preimages_cover X seed (cfg.prepend++target) Z
    cfg.sourceInlet h cfg.residualInlet j
    (prefixPad cfg (exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X cfg.sourceInlet h).reverse j)) t
    hX hG hl hh hi hj hlen hseed hmap
  rw [hsource] at hp
  apply List.mem_flatMap.mpr
  refine ⟨seed,hseedmem,?_⟩
  apply List.mem_flatMap.mpr
  exact ⟨exitCarry
    (N152CarrySeparation.NeutralRunInverse.aligned X cfg.sourceInlet h).reverse j,hport,hp⟩

theorem checked_prefix_step (cfg : PrefixConfig) (input out : DigitTrie)
    (n : Nat) (target xs : List Nat)
    (hcheck : inverseCheck cfg (trieWords n input) out=true)
    (htarget : trieContains target input=true)
    (hlen : target.length=n) (hpreimage : xs∈runPrefix cfg target) :
    trieContains xs out=true := by
  have ht := trie_words_cover target input htarget
  rw [hlen] at ht
  exact inverse_check_sound cfg (trieWords n input) out hcheck
    target xs ht hpreimage

#print axioms UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixTables.trie_words_cover
#print axioms UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixTables.inverse_check_append
#print axioms UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixTables.inverse_check_sound
#print axioms UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixTables.run_prefix_cover
#print axioms UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixTables.checked_prefix_step
end UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixTables
