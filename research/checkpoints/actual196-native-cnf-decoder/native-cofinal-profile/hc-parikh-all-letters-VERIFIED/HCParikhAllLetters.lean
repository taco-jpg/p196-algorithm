import HCParikhSymbolLoop
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000

def parikhRepeatWord (w : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => parikhRepeatWord w n ++ w

theorem parikh_repeat_word_count (w : List Nat) (n q : Nat) :
    (parikhRepeatWord w n).count q=n*w.count q := by
  induction n with
  | zero => simp [parikhRepeatWord]
  | succ n ih => simp only [parikhRepeatWord,List.count_append,ih,Nat.succ_mul]

theorem parikh_symbol_count (q r : Nat) (hr : r≠0) :
    (parikhSymbolIn q).count r=if q=r then 1 else 0 := by
  unfold parikhSymbolIn
  split <;> by_cases h : q=r
  · subst q; simp [List.count_cons,hr,Ne.symm hr]
  · simp [List.count_cons,hr,Ne.symm hr,h,Ne.symm h]
  · subst q; simp [List.count_cons,hr,Ne.symm hr]
  · simp [List.count_cons,hr,Ne.symm hr,h,Ne.symm h]

theorem parikh_all_repeat_loop (q : Nat) (hq : 0<q) (h19 : q<19) (n : Nat)
    {xs ys : List Nat}
    (ht : MixedTrace hcProfile center2Profile parikhC2 xs ys) :
    MixedTrace hcProfile center2Profile parikhC2
      (xs++parikhRepeatWord (parikhSymbolIn q) n)
      (ys++parikhRepeatWord (parikhSymbolOut q) n) := by
  induction n with
  | zero => simpa [parikhRepeatWord] using ht
  | succ n ih =>
    simpa only [parikhRepeatWord,List.append_assoc] using parikh_all_symbol_loop q hq h19 ih

theorem parikh_all_zero_loop (n : Nat) {xs ys : List Nat}
    (ht : MixedTrace hcProfile center2Profile parikhC2 xs ys) :
    MixedTrace hcProfile center2Profile parikhC2 (xs++List.replicate n 0) (ys++List.replicate n 0) := by
  induction n with
  | zero => simpa using ht
  | succ n ih =>
    simpa only [List.append_assoc,hidden_replicate_snoc] using
      mixed_trace_more hcProfile center2Profile ih parikh_C_zero_loop

/-- Match the first k nonzero coordinates of an arbitrary source vector,
    preserving exact zero count of every letter outside the alphabet. -/
theorem parikh_match_nonzero (p : Nat) (hp : 0<p) (v : List Nat) (k : Nat) (hk : k≤18) :
    ∃ xs ys, MixedTrace hcProfile center2Profile parikhC2 xs ys ∧
      (∀ q, 0<q → q≤k → xs.count q%p=v.count q%p) ∧
      (∀ q, 19≤q → xs.count q=0) := by
  induction k with
  | zero =>
    refine ⟨[6,1,0],[12,2,0],parikh_zero_trace 0,?_,?_⟩
    · intro q hq h; omega
    · intro q hq
      have h0 : q≠0 := by omega
      have h1 : q≠1 := by omega
      have h6 : q≠6 := by omega
      simp [List.count_cons,h0,h1,h6,Ne.symm h0,Ne.symm h1,Ne.symm h6]
  | succ k ih =>
    obtain ⟨xs,ys,ht,hm,he⟩ := ih (by omega)
    obtain ⟨n,_,hn⟩ := parikh_shift_residue p (xs.count (k+1)) (v.count (k+1)%p) 0 hp (Nat.mod_lt _ hp)
    refine ⟨_,_,parikh_all_repeat_loop (k+1) (by omega) (by omega) n ht,?_,?_⟩
    · intro q hq hqk
      rw [List.count_append,parikh_repeat_word_count,parikh_symbol_count _ _ (by omega)]
      by_cases h : q=k+1
      · subst q; simpa using hn
      · simp only [if_neg (Ne.symm h),Nat.mul_zero,Nat.add_zero]
        exact hm q hq (by omega)
    · intro q hq
      rw [List.count_append,parikh_repeat_word_count,parikh_symbol_count _ _ (by omega)]
      have h : k+1≠q := by omega
      simp [h,he q hq]

/-- Full source Parikh-residue matching at this ONE exact descending
    C fiber. Every legal-alphabet vector admits arbitrarily long witnesses. -/
theorem parikh_C_all_letter_matching (p B : Nat) (hp : 0<p) (v : List Nat)
    (hv : ∀ q, 19≤q → v.count q%p=0) :
    ∃ u w : Word, B≤u.pairs.length ∧ ParikhResidueEq p u.pairs v ∧ Link u w ∧
      hcProfile.run hcProfile.start u.pairs=parikhCX.1 ∧ u.center=slotCenter parikhCX.2.val ∧
      center2Profile.run center2Profile.start w.pairs=parikhCY.1 ∧ w.center=slotCenter parikhCY.2.val ∧
      ∀ r : Fin 2, hcRankC parikhCY<hcMinRankP parikhCX r := by
  obtain ⟨xs,ys,ht,hm,he⟩ := parikh_match_nonzero p hp v 18 (by decide)
  obtain ⟨n,hn,hz⟩ := parikh_shift_residue p (xs.count 0) (v.count 0%p) B hp (Nat.mod_lt _ hp)
  have htr := parikh_all_zero_loop n ht
  let a := xs++List.replicate n 0
  let b := ys++List.replicate n 0
  let u : Word := ⟨a,slotCenter 4⟩
  let w : Word := ⟨b,slotCenter 7⟩
  refine ⟨u,w,?_,?_,?_,htr.2.1,rfl,htr.2.2,rfl,parikh_C_lower⟩
  · dsimp [u,a]
    simp only [List.length_append,List.length_replicate]
    omega
  · intro q
    change a.count q%p=v.count q%p
    dsimp [a]
    rw [List.count_append,List.count_replicate]
    by_cases h0 : q=0
    · subst q; simpa using hz
    · have hq : 0<q := by omega
      have hne : (0==q)=false := by simp [Ne.symm h0]
      simp only [hne,if_false,Nat.add_zero]
      by_cases h : q≤18
      · exact hm q hq h
      · rw [he q (by omega),hv q (by omega)]; simp
  · obtain ⟨_,s,hsv,htf,hExtra,hCenter⟩ :=
      native_finish_rows_sound parikhC2.1.val 4 parikhC2.1.isLt (by decide) parikhCFinish parikh_C_finish
    obtain ⟨k,hk,hw⟩ := trace_backfill rowOnly htr.1 s hsv _ _ (Walk.stop s (slotCenter 4) htf)
    refine (link_iff _ _).2 ⟨k,hk,?_⟩
    have hex : terminalExtra s (slotCenter 4)=none := by simpa only [parikhCFinish] using hExtra.symm
    have hcen : terminalCenter s (slotCenter 4)=slotCenter 7 := by simpa only [parikhCFinish] using hCenter.symm
    simpa only [u,w,hex,hcen,Option.toList,List.append_nil] using hw

#print axioms parikh_repeat_word_count
#print axioms parikh_symbol_count
#print axioms parikh_all_repeat_loop
#print axioms parikh_all_zero_loop
#print axioms parikh_match_nonzero
#print axioms parikh_C_all_letter_matching
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
