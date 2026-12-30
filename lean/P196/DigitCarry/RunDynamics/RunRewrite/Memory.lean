import P196.DigitCarry.RunDynamics.RunRewrite.Ordinary
import P196.DigitCarry.Centres.ThreeRun.Folds

/-! REPORT_205 D2: the complete carry-memory family and its exact ordinary
canonical realizations, for every positive choice of all three lengths. -/

namespace PaperRunRewrite

open Agent109

def memoryWord (c n m r : Nat) : Word :=
  List.replicate n 8 ++ List.replicate m 9 ++ List.replicate r c ++
    List.replicate m 9 ++ List.replicate n 8

def memoryDigits (d n m r : Nat) : Word :=
  List.replicate n 4 ++ List.replicate m 9 ++ List.replicate r d ++
    List.replicate m 0 ++ List.replicate n 4

def memorySeed (d n m r : Nat) : Nat := evalL (memoryDigits d n m r)

theorem memory_length (c n m r : Nat) :
    (memoryWord c n m r).length=2*n+2*m+r := by
  simp only [memoryWord,List.length_append,List.length_replicate]
  omega

theorem memory_symmetric (c n m r : Nat) :
    (memoryWord c n m r).reverse=memoryWord c n m r := by
  simp [memoryWord,List.reverse_append,List.append_assoc]

theorem pair_five_blocks (A B C D E : Word)
    (hAE : A.length=E.length) (hBD : B.length=D.length) :
    pair (A++B++C++D++E)=
      zipAdd A E.reverse++zipAdd B D.reverse++pair C++zipAdd D B.reverse++zipAdd E A.reverse := by
  simpa only [List.append_nil,List.nil_append,zipAdd] using
    PaperThreeRun.pair_seven_blocks A B [] C [] D E hAE hBD rfl

theorem memory_digits_pair (d n m r : Nat) :
    pair (memoryDigits d n m r)=memoryWord (2*d) n m r := by
  rw [memoryDigits,pair_five_blocks _ _ _ _ _ (by simp) (by simp)]
  simp only [List.reverse_replicate,zipAdd_replicate,PaperThreeRun.pair_replicate,
    Nat.add_zero,Nat.zero_add]
  rfl

theorem memory_digits_canonical (d n m r : Nat) (hd : d<10) (hn : 0<n) :
    Canon (memoryDigits d n m r) := by
  apply (canon_iff _).mpr
  constructor
  · intro x hx
    simp only [memoryDigits,List.mem_append,List.mem_replicate] at hx
    rcases hx with (((hx|hx)|hx)|hx)|hx <;> omega
  · intro x hx
    have he : (List.replicate n 4).getLast?=some 4 := by
      obtain ⟨N,rfl⟩ : ∃ N,n=N+1:=⟨n-1,by omega⟩
      rw [List.replicate_succ']
      simp
    simp only [memoryDigits,List.getLast?_append,he,Option.some_or,Option.some.injEq] at hx
    omega

theorem memory_seed_positive (d n m r : Nat) (hd : d<10) (hn : 0<n) :
    0<memorySeed d n m r := by
  have hc:=memory_digits_canonical d n m r hd hn
  obtain ⟨N,he⟩ : ∃ N,n=N+1:=⟨n-1,by omega⟩
  rw [he,memoryDigits,List.replicate_succ,List.cons_append] at hc
  simpa only [memorySeed,he,memoryDigits,List.replicate_succ,List.cons_append] using
    evalL_pos_of_canon 4 _ hc

theorem memory_seed_profile (d n m r : Nat) (hd : d<10) (hn : 0<n) :
    pairWord (memorySeed d n m r)=memoryWord (2*d) n m r := by
  rw [pairWord,memorySeed,digits_evalL _ (memory_digits_canonical d n m r hd hn),
    memory_digits_pair]

theorem memory_low_norm (n m r : Nat) :
    norm (memoryWord 8 n m r) 0=(memoryWord 8 n m r,0) := by
  simp only [memoryWord,norm_append,PaperThreeRun.norm_low 8 n (by omega),
    PaperThreeRun.norm_low 9 m (by omega),PaperThreeRun.norm_low 8 r (by omega)]

theorem memory_high_norm (N M R : Nat) :
    norm (memoryWord 10 (N+1) (M+1) (R+1)) 0=
      (List.replicate (N+1) 8++List.replicate (M+1) 9++
        [0]++List.replicate R 1++List.replicate (M+1) 0++[9]++List.replicate N 8,0) := by
  simp only [memoryWord,norm_append,PaperThreeRun.norm_low 8 (N+1) (by omega),
    PaperThreeRun.norm_low 9 (M+1) (by omega),
    PaperThreeRun.norm_high 1 R 0 (by omega) (by omega) (by omega),
    PaperThreeRun.norm_nine (M+1) 1 (by omega),
    PaperThreeRun.norm_low_reset 8 N (by omega)]
  simp [List.append_assoc]

theorem memory_no_overflow (n m r : Nat) (hn : 0<n) (hm : 0<m) (hr : 0<r) :
    (norm (memoryWord 10 n m r) 0).2=0 ∧
      (norm (memoryWord 8 n m r) 0).2=0 := by
  obtain ⟨N,rfl⟩ : ∃ N,n=N+1:=⟨n-1,by omega⟩
  obtain ⟨M,rfl⟩ : ∃ M,m=M+1:=⟨m-1,by omega⟩
  obtain ⟨R,rfl⟩ : ∃ R,r=R+1:=⟨r-1,by omega⟩
  rw [memory_high_norm,memory_low_norm]
  exact ⟨rfl,rfl⟩

theorem memory_low_fold (n m r : Nat) :
    stepWord (memoryWord 8 n m r)=
      List.replicate n 16++List.replicate m 18++List.replicate r 16++
        List.replicate m 18++List.replicate n 16 := by
  rw [stepWord,normalize_eq_norm,memory_low_norm]
  simp only [carryWord,ite_true,List.append_nil]
  rw [memoryWord,pair_five_blocks _ _ _ _ _ (by simp) (by simp)]
  simp only [List.reverse_replicate,zipAdd_replicate,PaperThreeRun.pair_replicate]

theorem memory_high_fold (N M R : Nat) :
    stepWord (memoryWord 10 (N+1) (M+1) (R+1))=
      List.replicate N 16++[17]++List.replicate (M+1) 9++pair (0::List.replicate R 1)++
        List.replicate (M+1) 9++[17]++List.replicate N 16 := by
  rw [stepWord,normalize_eq_norm,memory_high_norm]
  simp only [carryWord,ite_true,List.append_nil]
  rw [List.replicate_succ' (n:=N) (a:=8)]
  have hp:=PaperThreeRun.pair_seven_blocks (List.replicate N 8) [8]
    (List.replicate (M+1) 9) (0::List.replicate R 1) (List.replicate (M+1) 0)
    [9] (List.replicate N 8) (by simp) (by simp) (by simp)
  simp only [List.append_assoc,List.singleton_append] at hp ⊢
  rw [hp]
  simp only [List.reverse_replicate,List.reverse_cons,List.reverse_nil,List.nil_append,
    zipAdd_replicate,zipAdd,Nat.add_zero,Nat.zero_add]
  rfl

theorem memory_center_fold (R : Nat) :
    pair (0::List.replicate R 1)=
      if R=0 then [0] else [1]++List.replicate (R-1) 2++[1] := by
  have hf:=run_fold ⟨10,R⟩ 0 0 (by omega) (by omega)
  simpa [pair,runDigits,runFold,g,tOf,kOf] using hf

end PaperRunRewrite

#print axioms PaperRunRewrite.memory_seed_positive
#print axioms PaperRunRewrite.memory_seed_profile
#print axioms PaperRunRewrite.memory_no_overflow
#print axioms PaperRunRewrite.memory_low_fold
#print axioms PaperRunRewrite.memory_high_fold
#print axioms PaperRunRewrite.memory_center_fold
