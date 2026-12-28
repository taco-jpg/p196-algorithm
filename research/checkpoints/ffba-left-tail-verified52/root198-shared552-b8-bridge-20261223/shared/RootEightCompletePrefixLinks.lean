import P196.UniformCapLeftTailDynamics.RootEightCompletePrefixTrieChecks

namespace UniformCapLeftTailDynamics.CompletePrefixLinks
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFourteenThirtySmallOnePrefixTables
open CompletePrefixTrieChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- An entire aligned and padded equation, with its actual source reflected
port, actual aligned reflected port, literal beginning, and terminal suffix. -/
structure CompletePrefixLink (cfg : PrefixConfig) (X Y pre post : List Nat)
    (h j t : Nat) : Prop where
  source_bound : bounded X
  aligned_bound : bounded (N152CarrySeparation.NeutralRunInverse.aligned X cfg.sourceInlet h)
  source_reverse : exitCarry X.reverse h=cfg.sourceReverse
  reflected_port : exitCarry
    (N152CarrySeparation.NeutralRunInverse.aligned X cfg.sourceInlet h).reverse j
      ∈cfg.reflectedPorts
  full_word : paddedScan
    (N152CarrySeparation.NeutralRunInverse.aligned X cfg.sourceInlet h)
    cfg.residualInlet j
    (prefixPad cfg (exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X cfg.sourceInlet h).reverse j)) t
      =(pre++Y)++post

theorem bounded_reflected_port (X : List Nat) (j : Nat)
    (hX : bounded X) (hj : j≤1) :
    exitCarry X.reverse j∈([0,1]:List Nat) := by
  have hb : exitCarry X.reverse j≤1 :=
    exit_bound X.reverse j hj (fun x hx => hX x (List.mem_reverse.mp hx))
  have hcases : exitCarry X.reverse j=0 ∨ exitCarry X.reverse j=1 := by omega
  rcases hcases with h0|h1
  · simpa only [h0] using (List.mem_cons_self : (0:Nat)∈[0,1])
  · simpa only [h1] using
      (List.mem_cons_of_mem 0 (List.mem_cons_self : (1:Nat)∈[1]))

theorem complete_link_length
    (cfg : PrefixConfig) (X Y pre post : List Nat) (h j t : Nat)
    (hlink : CompletePrefixLink cfg X Y pre post h j t) :
    X.length+1=pre.length+Y.length+post.length := by
  have heq := congrArg List.length hlink.full_word
  simpa only [padded_scan_length,aligned_length,List.length_append] using heq

/-- The length guard is on the complete selected prefix, including any literal
leading coefficient. The suffix after the cut includes the original pad. -/
theorem complete_link_prefix_cover
    (cfg : PrefixConfig) (X Y pre post seed : List Nat) (h j t k : Nat)
    (hlink : CompletePrefixLink cfg X Y pre post h j t)
    (hprepend : cfg.prepend=[])
    (hl : cfg.sourceInlet≤1) (hh : h≤1)
    (hi : cfg.residualInlet≤1) (hj : j≤1)
    (hk : k≤Y.length) (hlen : pre.length+k≤X.length)
    (hseed : ∃ R, X=seed++R) (hmem : seed∈cfg.seeds) :
    X.take (pre.length+k)∈runPrefix cfg (pre++Y.take k) := by
  have hlength : (pre++Y.take k).length=pre.length+k := by
    simp only [List.length_append,List.length_take_of_le hk]
  have hsplit : (pre++Y)++post=
      (pre++Y.take k)++(Y.drop k++post) := by
    have hs := congrArg (fun W : List Nat => (pre++W)++post)
      (List.take_append_drop k Y).symm
    simpa only [List.append_assoc] using hs
  have hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X cfg.sourceInlet h)
      cfg.residualInlet j
      (prefixPad cfg (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X cfg.sourceInlet h).reverse j)) t
        =(cfg.prepend++(pre++Y.take k))++(Y.drop k++post) := by
    simpa only [hprepend,List.nil_append] using hlink.full_word.trans hsplit
  have hlen' : (cfg.prepend++(pre++Y.take k)).length≤X.length := by
    simpa only [hprepend,List.nil_append,hlength] using hlen
  have hcover := run_prefix_cover cfg X seed (pre++Y.take k)
    (Y.drop k++post) h j t hlink.source_bound hlink.aligned_bound
    hl hh hi hj hlen' hseed hmem hlink.source_reverse hlink.reflected_port hmap
  simpa only [hprepend,List.nil_append,hlength] using hcover

theorem checked_complete_link
    (cfg : PrefixConfig) (n k : Nat) (input out : DigitTrie)
    (X Y pre post seed : List Nat) (h j t : Nat)
    (hlink : CompletePrefixLink cfg X Y pre post h j t)
    (hprepend : cfg.prepend=[])
    (hl : cfg.sourceInlet≤1) (hh : h≤1)
    (hi : cfg.residualInlet≤1) (hj : j≤1)
    (hk : k≤Y.length) (hn : pre.length+k=n) (hlen : n≤X.length)
    (hseed : ∃ R, X=seed++R) (hmem : seed∈cfg.seeds)
    (hcheck : runTrieCheck cfg n input out=true)
    (htarget : trieContains (pre++Y.take k) input=true) :
    trieContains (X.take n) out=true := by
  have hlen' : pre.length+k≤X.length := by simpa only [hn] using hlen
  have hp := complete_link_prefix_cover cfg X Y pre post seed h j t k
    hlink hprepend hl hh hi hj hk hlen' hseed hmem
  rw [hn] at hp
  have htargetLength : (pre++Y.take k).length=n := by
    simp only [List.length_append,List.length_take_of_le hk,hn]
  exact checked_trie_step cfg n input out (pre++Y.take k) (X.take n)
    hprepend hcheck htarget htargetLength hp

theorem head_seed_pair (X : List Nat) (a b : Nat)
    (ha : 0<a) (hb : 0<b) (hhead : X.headD 0=a ∨ X.headD 0=b) :
    ∃ seed, seed∈([[a],[b]]:List (List Nat)) ∧ ∃ R, X=seed++R := by
  cases X with
  | nil =>
    simp only [List.headD_nil] at hhead
    omega
  | cons x X =>
    simp only [List.headD_cons] at hhead
    rcases hhead with rfl|rfl
    · exact ⟨[a],List.mem_cons_self,X,rfl⟩
    · exact ⟨[b],List.mem_cons_of_mem [a] List.mem_cons_self,X,rfl⟩

#print axioms UniformCapLeftTailDynamics.CompletePrefixLinks.bounded_reflected_port
#print axioms UniformCapLeftTailDynamics.CompletePrefixLinks.complete_link_length
#print axioms UniformCapLeftTailDynamics.CompletePrefixLinks.complete_link_prefix_cover
#print axioms UniformCapLeftTailDynamics.CompletePrefixLinks.checked_complete_link
#print axioms UniformCapLeftTailDynamics.CompletePrefixLinks.head_seed_pair
end UniformCapLeftTailDynamics.CompletePrefixLinks
