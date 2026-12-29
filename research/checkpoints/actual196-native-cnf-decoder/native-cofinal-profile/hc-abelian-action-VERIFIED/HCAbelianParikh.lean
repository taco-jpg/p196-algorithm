import HCAbelianPower
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000
variable {K : Nat}

def parikhBlockWord (xs : List Nat) : List Nat → List Nat
  | [] => []
  | q::qs => List.replicate (xs.count q) q ++ parikhBlockWord xs qs

theorem parikh_block_count (xs qs : List Nat) (hn : qs.Nodup) (r : Nat) :
    (parikhBlockWord xs qs).count r=if r∈qs then xs.count r else 0 := by
  induction qs with
  | nil => simp [parikhBlockWord]
  | cons q qs ih =>
    obtain ⟨hq,ht⟩ := List.nodup_cons.mp hn
    rw [parikhBlockWord,List.count_append,ih ht,List.count_replicate]
    by_cases h : r=q
    · subst r
      simp [hq]
    · simp [h,Ne.symm h]

theorem parikh_block_perm (xs : List Nat) (hv : ∀ q∈xs,q<19) :
    xs.Perm (parikhBlockWord xs (List.range 19)) := by
  apply List.perm_iff_count.mpr
  intro q
  rw [parikh_block_count _ _ List.nodup_range]
  by_cases h : q<19
  · simp [List.mem_range,h]
  · simp only [List.mem_range,if_neg h]
    exact List.count_eq_zero_of_not_mem (fun hm => h (hv q hm))

theorem abelian_run_perm (G : DFA K) (hG : AbelianLetterAction G)
    {xs ys : List Nat} (hp : xs.Perm ys) (hv : ∀ q∈xs,q<19) (s : Fin K) :
    G.run s xs=G.run s ys := by
  induction hp generalizing s with
  | nil => rfl
  | cons q hp ih =>
    apply ih
    intro r hr
    exact hv r (by simp [hr])
  | swap q r ws =>
    simp only [DFA.run_cons]
    rw [hG.2 r q (hv r (by simp)) (hv q (by simp)) s]
  | trans hp₁ hp₂ ih₁ ih₂ =>
    exact (ih₁ hv s).trans (ih₂ (fun r hr => hv r (hp₁.mem_iff.mpr hr)) s)

theorem abelian_block_mod_eq (G : DFA K)
    (p : Nat) (he : ∀ q, q<19 → ∀ s, unaryLengthRun (fun z => G.step z q) s p=s)
    (xs ys qs : List Nat) (hm : ParikhResidueEq p xs ys) (hq : ∀ q∈qs,q<19)
    (s : Fin K) :
    G.run s (parikhBlockWord xs qs)=G.run s (parikhBlockWord ys qs) := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    simp only [parikhBlockWord,G.run_append,run_replicate_unary]
    have hq' := hq q (by simp)
    rw [unary_permutation_mod _ s p (he q hq' s) (xs.count q),
      unary_permutation_mod _ s p (he q hq' s) (ys.count q),hm q]
    exact ih (fun r hr => hq r (by simp [hr])) _

/-- Equal counts modulo a common exponent determine the entire
    original-alphabet transition action, not merely the start state. -/
theorem abelian_parikh_action_eq (G : DFA K) (hG : AbelianLetterAction G)
    (p : Nat) (he : ∀ q, q<19 → ∀ s, unaryLengthRun (fun z => G.step z q) s p=s)
    {xs ys : List Nat} (hx : ∀ q∈xs,q<19) (hy : ∀ q∈ys,q<19)
    (hm : ParikhResidueEq p xs ys) : ∀ s, G.run s xs=G.run s ys := by
  intro s
  calc
    G.run s xs=G.run s (parikhBlockWord xs (List.range 19)) :=
      abelian_run_perm G hG (parikh_block_perm xs hx) hx s
    _=G.run s (parikhBlockWord ys (List.range 19)) :=
      abelian_block_mod_eq G p he xs ys _ hm (fun q h => List.mem_range.mp h) s
    _=G.run s ys := (abelian_run_perm G hG (parikh_block_perm ys hy) hy s).symm

/-- Every finite abelian group action on this original 19-letter
    alphabet can be reproduced at the exact selected descending C cell,
    for every input word and arbitrary source length cutoff. -/
theorem parikh_C_abelian_action_matching (G : DFA K) (hG : AbelianLetterAction G)
    (B : Nat) (xs : List Nat) (hx : ∀ q∈xs,q<19) :
    ∃ u w : Word, B≤u.pairs.length ∧ (∀ s, G.run s u.pairs=G.run s xs) ∧ Link u w ∧
      hcProfile.run hcProfile.start u.pairs=parikhCX.1 ∧ u.center=slotCenter parikhCX.2.val ∧
      center2Profile.run center2Profile.start w.pairs=parikhCY.1 ∧ w.center=slotCenter parikhCY.2.val ∧
      ∀ r : Fin 2, hcRankC parikhCY<hcMinRankP parikhCX r := by
  obtain ⟨p,hp,he⟩ := abelian_action_exponent G hG
  have hv : ∀ q, 19≤q → xs.count q%p=0 := by
    intro q hq
    rw [List.count_eq_zero_of_not_mem (fun h => by have := hx q h; omega),Nat.zero_mod]
  obtain ⟨u,w,hu,hm,hl,hc,hs,hd,ht,hr⟩ := parikh_C_all_letter_matching p B hp xs hv
  exact ⟨u,w,hu,abelian_parikh_action_eq G hG p he (link_source_alphabet hl) hx hm,hl,hc,hs,hd,ht,hr⟩

#print axioms parikh_block_count
#print axioms parikh_block_perm
#print axioms abelian_run_perm
#print axioms abelian_block_mod_eq
#print axioms abelian_parikh_action_eq
#print axioms parikh_C_abelian_action_matching
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
