import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixTables

/-! Shared-prefix trie certificates for the original complete-prefix inverse
relation. No finite member is asserted to have a physical extension. -/
namespace UniformCapLeftTailDynamics.CompletePrefixTrieChecks
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFourteenThirtySmallOnePrefixTables
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def trieTail (a : Nat) : DigitTrie → DigitTrie
  | .node _ children => trieChild a children

theorem trie_tail_contains (a : Nat) (xs : List Nat) (tree : DigitTrie) :
    trieContains xs (trieTail a tree)=trieContains (a::xs) tree := by
  cases tree
  rfl

def checkPrefixTrie : Nat → DigitTrie → DigitTrie → List Nat →
    Nat → Nat → Nat → Nat → Nat → Bool
  | 0, .node finish _, out, _, _, _, _, _, _ =>
      if finish then trieContains [] out else true
  | n+1, .node _ children, out, seed, l, i, r, s, p =>
      children.all fun entry =>
        (seedHeads seed).all fun a =>
          ([0,1]:List Nat).all fun b =>
            ([0,1]:List Nat).all fun c =>
              let g := (a+l)%10+(a+b)%10
              if (a+b)/10=r ∧ (g+c)/10=s ∧ (g+i)%10+p=entry.1 then
                checkPrefixTrie n entry.2 (trieTail a out) seed.tail
                  ((a+l)/10) ((g+i)/10) b c ((g+c)%10)
              else true

/-- Soundness for the unchanged inverse relation, with the identical actual
reflected ports. Its arbitrary-word cover remains a separate imported theorem. -/
theorem check_prefix_trie_sound
    (n : Nat) (input out : DigitTrie) (seed target xs : List Nat)
    (l i r s p : Nat)
    (hcheck : checkPrefixTrie n input out seed l i r s p=true)
    (htarget : target∈trieWords n input)
    (hpreimage : xs∈prefixPreimages target seed l i r s p) :
    trieContains xs out=true := by
  induction n generalizing input out seed target xs l i r s p with
  | zero =>
    cases input with
    | node finish children =>
      cases finish with
      | false =>
        change target∈([]:List (List Nat)) at htarget
        exact False.elim (List.not_mem_nil htarget)
      | true =>
        have ht : target=[] := by
          simpa only [trieWords,if_pos rfl,List.mem_cons,
            List.not_mem_nil,or_false] using htarget
        subst target
        have hx : xs=[] := by
          simpa only [prefixPreimages,List.mem_cons,
            List.not_mem_nil,or_false] using hpreimage
        subst xs
        exact hcheck
  | succ n ih =>
    cases input with
    | node finish children =>
      change target∈children.flatMap
        (fun entry => (trieWords n entry.2).map (entry.1::·)) at htarget
      obtain ⟨entry,hentry,hword⟩ := List.mem_flatMap.mp htarget
      obtain ⟨ys,hys,ht⟩ := List.mem_map.mp hword
      obtain ⟨y,sub⟩ := entry
      subst target
      simp only [prefixPreimages] at hpreimage
      obtain ⟨a,ha,hpreimage⟩ := List.mem_flatMap.mp hpreimage
      obtain ⟨b,hb,hpreimage⟩ := List.mem_flatMap.mp hpreimage
      obtain ⟨c,hc,hpreimage⟩ := List.mem_flatMap.mp hpreimage
      let g := (a+l)%10+(a+b)%10
      change xs∈(if (a+b)/10=r ∧ (g+c)/10=s ∧ (g+i)%10+p=y then
        (prefixPreimages ys seed.tail ((a+l)/10) ((g+i)/10)
          b c ((g+c)%10)).map (a::·) else []) at hpreimage
      by_cases hcell : (a+b)/10=r ∧ (g+c)/10=s ∧ (g+i)%10+p=y
      · rw [if_pos hcell] at hpreimage
        obtain ⟨zs,hzs,hx⟩ := List.mem_map.mp hpreimage
        subst xs
        simp only [checkPrefixTrie] at hcheck
        have hycheck := List.all_eq_true.mp hcheck (y,sub) hentry
        have hacheck := List.all_eq_true.mp hycheck a ha
        have hbcheck := List.all_eq_true.mp hacheck b hb
        have hccheck := List.all_eq_true.mp hbcheck c hc
        change (if (a+b)/10=r ∧ (g+c)/10=s ∧ (g+i)%10+p=y then
          checkPrefixTrie n sub (trieTail a out) seed.tail
            ((a+l)/10) ((g+i)/10) b c ((g+c)%10)
          else true)=true at hccheck
        rw [if_pos hcell] at hccheck
        have hresult := ih (input := sub) (out := trieTail a out)
          (seed := seed.tail) (target := ys) (xs := zs)
          (l := (a+l)/10) (i := (g+i)/10) (r := b) (s := c)
          (p := (g+c)%10) hccheck hys hzs
        simpa only [trie_tail_contains] using hresult
      · rw [if_neg hcell] at hpreimage
        exact False.elim (List.not_mem_nil hpreimage)

def runTrieCheck (cfg : PrefixConfig) (n : Nat)
    (input out : DigitTrie) : Bool :=
  cfg.seeds.all fun seed =>
    cfg.reflectedPorts.all fun r =>
      checkPrefixTrie n input out seed cfg.sourceInlet cfg.residualInlet
        cfg.sourceReverse r (prefixPad cfg r)

/-- Literal leading cells belong to the checked target trie. The old
configuration's prepend must therefore be empty in this interface. -/
theorem checked_trie_step
    (cfg : PrefixConfig) (n : Nat) (input out : DigitTrie)
    (target xs : List Nat)
    (hprepend : cfg.prepend=[])
    (hcheck : runTrieCheck cfg n input out=true)
    (htarget : trieContains target input=true)
    (hlen : target.length=n)
    (hpreimage : xs∈runPrefix cfg target) :
    trieContains xs out=true := by
  have hwords := trie_words_cover target input htarget
  rw [hlen] at hwords
  simp only [runPrefix,hprepend,List.nil_append] at hpreimage
  obtain ⟨seed,hseed,hpreimage⟩ := List.mem_flatMap.mp hpreimage
  obtain ⟨r,hr,hpreimage⟩ := List.mem_flatMap.mp hpreimage
  change cfg.seeds.all (fun seed =>
    cfg.reflectedPorts.all (fun r =>
      checkPrefixTrie n input out seed cfg.sourceInlet cfg.residualInlet
        cfg.sourceReverse r (prefixPad cfg r)))=true at hcheck
  have hseedcheck := List.all_eq_true.mp hcheck seed hseed
  have hrcheck := List.all_eq_true.mp hseedcheck r hr
  exact check_prefix_trie_sound n input out seed target xs
    cfg.sourceInlet cfg.residualInlet cfg.sourceReverse r (prefixPad cfg r)
    hrcheck hwords hpreimage

def takeTrieCheck (n k : Nat) (input out : DigitTrie) : Bool :=
  (trieWords n input).all fun xs => trieContains (xs.take k) out

theorem checked_take_step
    (n k : Nat) (input out : DigitTrie) (xs : List Nat)
    (hcheck : takeTrieCheck n k input out=true)
    (hinput : trieContains xs input=true) (hlen : xs.length=n) :
    trieContains (xs.take k) out=true := by
  have hwords := trie_words_cover xs input hinput
  rw [hlen] at hwords
  exact List.all_eq_true.mp hcheck xs hwords

#print axioms UniformCapLeftTailDynamics.CompletePrefixTrieChecks.trie_tail_contains
#print axioms UniformCapLeftTailDynamics.CompletePrefixTrieChecks.check_prefix_trie_sound
#print axioms UniformCapLeftTailDynamics.CompletePrefixTrieChecks.checked_trie_step
#print axioms UniformCapLeftTailDynamics.CompletePrefixTrieChecks.checked_take_step
end UniformCapLeftTailDynamics.CompletePrefixTrieChecks
