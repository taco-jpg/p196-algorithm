import HCAbelianParikh
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000
variable {K N J : Nat}

theorem parikh_block_length_mod (p : Nat) (xs ys qs : List Nat)
    (h : ParikhResidueEq p xs ys) :
    (parikhBlockWord xs qs).length%p=(parikhBlockWord ys qs).length%p := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [parikhBlockWord,List.length_append,List.length_replicate]
    rw [Nat.add_mod (xs.count q) (parikhBlockWord xs qs).length p,
      Nat.add_mod (ys.count q) (parikhBlockWord ys qs).length p,h q,ih]

theorem parikh_length_mod (p : Nat) {xs ys : List Nat}
    (hx : ∀ q∈xs,q<19) (hy : ∀ q∈ys,q<19)
    (hm : ParikhResidueEq p xs ys) : xs.length%p=ys.length%p := by
  rw [(parikh_block_perm xs hx).length_eq,(parikh_block_perm ys hy).length_eq]
  exact parikh_block_length_mod p xs ys _ hm

/-- Preserve BOTH the entire group action and original physical width
    parity, even if an available group exponent is odd. -/
theorem parikh_C_abelian_parity_matching (G : DFA K) (hG : AbelianLetterAction G)
    (B : Nat) (xs : List Nat) (hx : ∀ q∈xs,q<19) :
    ∃ u w : Word, B≤u.pairs.length ∧ u.pairs.length%2=xs.length%2 ∧
      (∀ s, G.run s u.pairs=G.run s xs) ∧ Link u w ∧
      hcProfile.run hcProfile.start u.pairs=parikhCX.1 ∧ u.center=slotCenter parikhCX.2.val ∧
      center2Profile.run center2Profile.start w.pairs=parikhCY.1 ∧ w.center=slotCenter parikhCY.2.val ∧
      ∀ r : Fin 2, hcRankC parikhCY<hcMinRankP parikhCX r := by
  obtain ⟨p,hp,he⟩ := abelian_action_exponent G hG
  have hv : ∀ q, 19≤q → xs.count q%(2*p)=0 := by
    intro q hq
    rw [List.count_eq_zero_of_not_mem (fun h => by have := hx q h; omega),Nat.zero_mod]
  obtain ⟨u,w,hu,hm,hl,hc,hs,hd,ht,hr⟩ := parikh_C_all_letter_matching (2*p) B (by omega) xs hv
  have hm₂ : ParikhResidueEq 2 u.pairs xs := by
    intro q
    rw [←twice_mod_parity (u.pairs.count q) p,←twice_mod_parity (xs.count q) p,hm q]
  have hmₚ : ParikhResidueEq p u.pairs xs := by
    intro q
    rw [←twice_mod_original (u.pairs.count q) p,←twice_mod_original (xs.count q) p,hm q]
  exact ⟨u,w,hu,parikh_length_mod 2 (link_source_alphabet hl) hx hm₂,
    abelian_parikh_action_eq G hG p he (link_source_alphabet hl) hx hmₚ,hl,hc,hs,hd,ht,hr⟩

/-- Fixed finite-group state and physical parity. The word witnesses
    must be genuinely original physically linked words. -/
def CofinalActionPhys (G : DFA K) (x : FinalCell HCStates) (r : Fin 2) (g : Fin K) : Prop :=
  ∀ B, ∃ u : Word, PhysicalAt hcProfile x B u ∧ u.pairs.length%2=r.val ∧ G.run G.start u.pairs=g

def CofinalActionMixed (G : DFA K) (S : DFA N) (x : FinalCell HCStates) (y : FinalCell N)
    (r : Fin 2) (g : Fin K) : Prop :=
  ∀ B, ∃ u v : Word, Link u v ∧ B≤u.pairs.length ∧ B≤v.pairs.length ∧
    hcProfile.run hcProfile.start u.pairs=x.1 ∧ u.center=slotCenter x.2.val ∧
    S.run S.start v.pairs=y.1 ∧ v.center=slotCenter y.2.val ∧
    u.pairs.length%2=r.val ∧ G.run G.start u.pairs=g

/-- The group-state (not just length) version of the checked parity rank
    cover. This is the EXACT ADDITIONAL GLOBAL HYPOTHESIS, not asserted
    to hold. Only cofinally PHYSICAL source fibers are quantified. -/
def HCActionCover (G : DFA K) : Prop :=
  ∀ x : FinalCell HCStates, ∀ r : Fin 2, ∀ g : Fin K, CofinalActionPhys G x r g →
    allowed compact (cellProject hcProjO x)=false ∨
    (∃ b, CofinalActionMixed G fullProfile x b r g ∧
      hcRankHP b (cellParity r x.2 b.2)<hcMinRankP x r) ∨
    (∃ b, CofinalActionMixed G center2Profile x b r g ∧ hcRankC b<hcMinRankP x r)

/-- The full-letter physical cell provides its exact local portion of
    the global group-state cover, for every finite abelian action. -/
theorem parikh_C_abelian_local_cover (G : DFA K) (hG : AbelianLetterAction G)
    (r : Fin 2) (g : Fin K) (hp : CofinalActionPhys G parikhCX r g) :
    CofinalActionMixed G center2Profile parikhCX parikhCY r g ∧
      hcRankC parikhCY<hcMinRankP parikhCX r := by
  obtain ⟨a,⟨_,_,_,v,hl⟩,hr,hg⟩ := hp 0
  refine ⟨?_,parikh_C_lower r⟩
  intro B
  obtain ⟨u,w,hu,hur,hact,hlink,hq,hc,hv,hw,_⟩ :=
    parikh_C_abelian_parity_matching G hG B a.pairs (link_source_alphabet hl)
  exact ⟨u,w,hlink,hu,Nat.le_trans hu (link_pairs_mono hlink),hq,hc,hv,hw,hur.trans hr,(hact G.start).trans hg⟩

#print axioms parikh_block_length_mod
#print axioms parikh_length_mod
#print axioms parikh_C_abelian_parity_matching
#print axioms parikh_C_abelian_local_cover
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
