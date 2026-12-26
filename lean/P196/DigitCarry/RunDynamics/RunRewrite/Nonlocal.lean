import P196.DigitCarry.RunDynamics.RunRewrite.Memory

/-! Arbitrarily long neutral memory occurs in canonical ordinary decimal
integers. Equal geometric windows, even at equal width and index, do not
determine the next folded coefficient. -/

namespace PaperRunRewrite

open Agent109

def coeff (q : Word) (i : Nat) : Nat := (q[i]?).getD 0

theorem segment_coeff (A C : Word) (m d i : Nat)
    (hlo : A.length≤i) (hhi : i<A.length+m) :
    coeff (A++List.replicate m d++C) i=d := by
  unfold coeff
  rw [List.append_assoc,List.getElem?_append_right hlo,
    List.getElem?_append_left (by simp; omega),
    List.getElem?_replicate_of_lt (by omega)]
  rfl

theorem memory_low_neutral (n m r i : Nat) (hlo : n≤i) (hhi : i<n+m) :
    coeff (stepWord (memoryWord 8 n m r)) i=18 := by
  rw [memory_low_fold]
  have ht:=segment_coeff (List.replicate n 16)
      (List.replicate r 16++List.replicate m 18++List.replicate n 16) m 18 i
      (by simpa) (by simpa)
  simpa only [List.append_assoc] using ht

theorem memory_high_neutral (n m r i : Nat) (hn : 0<n) (hm : 0<m) (hr : 0<r)
    (hlo : n≤i) (hhi : i<n+m) :
    coeff (stepWord (memoryWord 10 n m r)) i=9 := by
  obtain ⟨N,rfl⟩ : ∃ N,n=N+1:=⟨n-1,by omega⟩
  obtain ⟨M,rfl⟩ : ∃ M,m=M+1:=⟨m-1,by omega⟩
  obtain ⟨R,rfl⟩ : ∃ R,r=R+1:=⟨r-1,by omega⟩
  rw [memory_high_fold]
  have ht:=segment_coeff (List.replicate N 16++[17])
      (pair (0::List.replicate R 1)++List.replicate (M+1) 9++[17]++List.replicate N 16)
      (M+1) 9 i (by simp; omega) (by simp; omega)
  simpa only [List.append_assoc] using ht

theorem ordinary_memory_family (n m r : Nat) (hn : 0<n) (hm : 0<m) (hr : 0<r) :
    0<memorySeed 5 n m r ∧ 0<memorySeed 4 n m r ∧
    pairWord (memorySeed 5 n m r)=memoryWord 10 n m r ∧
    pairWord (memorySeed 4 n m r)=memoryWord 8 n m r ∧
    (norm (pairWord (memorySeed 5 n m r)) 0).2=0 ∧
    (norm (pairWord (memorySeed 4 n m r)) 0).2=0 ∧
    ∀ i, n≤i → i<n+m →
      coeff (pairWord (Lychrel196.step (memorySeed 5 n m r))) i=9 ∧
      coeff (pairWord (Lychrel196.step (memorySeed 4 n m r))) i=18 := by
  have h5:=memory_seed_profile 5 n m r (by omega) hn
  have h4:=memory_seed_profile 4 n m r (by omega) hn
  have hc:=memory_no_overflow n m r hn hm hr
  refine ⟨memory_seed_positive 5 n m r (by omega) hn,
    memory_seed_positive 4 n m r (by omega) hn,h5,h4,?_,?_,?_⟩
  · rw [h5]; exact hc.1
  · rw [h4]; exact hc.2
  · intro i hlo hhi
    rw [Agent109.Compat.step_eq,pairWord_step,h5,
      Agent109.Compat.step_eq,pairWord_step,h4]
    exact ⟨memory_high_neutral n m r i hn hm hr hlo hhi,memory_low_neutral n m r i hlo hhi⟩

def window (q : Word) (R i : Nat) : Word := (q.drop (i-R)).take (2*R+1)

theorem memory_window (c R : Nat) :
    window (memoryWord c 1 (2*R+1) 1) R (R+1)=List.replicate (2*R+1) 9 := by
  unfold window memoryWord
  have hi : R+1-R=1 := by omega
  simp only [hi,List.replicate_succ,List.replicate_zero,List.nil_append,
    List.singleton_append,List.cons_append,List.drop_succ_cons,List.drop_zero,List.append_assoc]
  change (List.replicate (2*R+1) 9++_).take (2*R+1)=_
  rw [List.take_append_of_le_length (by simp)]
  simp [List.replicate_succ]

/-- For every radius, two positive ordinary integers have the same width
and the same full radius-window at one interior index, but their next
ordinary folded coefficients at that index are respectively 9 and18. -/
theorem all_radius_counterexample (R : Nat) :
    ∃ x y i, 0<x ∧ 0<y ∧ (pairWord x).length=(pairWord y).length ∧
      R≤i ∧ i+R<(pairWord x).length ∧ i+R<(pairWord y).length ∧
      window (pairWord x) R i=window (pairWord y) R i ∧
      coeff (pairWord (Lychrel196.step x)) i=9 ∧
      coeff (pairWord (Lychrel196.step y)) i=18 := by
  have h:=ordinary_memory_family 1 (2*R+1) 1 (by omega) (by omega) (by omega)
  refine ⟨memorySeed 5 1 (2*R+1) 1,memorySeed 4 1 (2*R+1) 1,R+1,
    h.1,h.2.1,?_,by omega,?_,?_,?_,?_⟩
  · rw [h.2.2.1,h.2.2.2.1,memory_length,memory_length]
  · rw [h.2.2.1,memory_length]; omega
  · rw [h.2.2.2.1,memory_length]; omega
  · rw [h.2.2.1,h.2.2.2.1,memory_window,memory_window]
  · exact h.2.2.2.2.2.2 (R+1) (by omega) (by omega)

/-- Bounded geometric radius fails even if a proposed local rule also
knows the complete input width and the absolute output index. -/
theorem no_bounded_radius_rule (R : Nat) :
    ¬ ∃ F : Nat → Nat → Word → Nat,
      ∀ n i, 0<n → R≤i → i+R<(pairWord n).length →
        coeff (pairWord (Lychrel196.step n)) i=
          F (pairWord n).length i (window (pairWord n) R i) := by
  rintro ⟨F,hF⟩
  obtain ⟨x,y,i,hx,hy,hw,hi,hix,hiy,he,h9,h18⟩:=all_radius_counterexample R
  have hf:=hF x i hx hi hix
  have hg:=hF y i hy hi hiy
  rw [h9,hw,he] at hf
  rw [h18] at hg
  omega

end PaperRunRewrite

#print axioms PaperRunRewrite.memory_high_neutral
#print axioms PaperRunRewrite.memory_low_neutral
#print axioms PaperRunRewrite.ordinary_memory_family
#print axioms PaperRunRewrite.all_radius_counterexample
#print axioms PaperRunRewrite.no_bounded_radius_rule
