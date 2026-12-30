import P196.Automata.RootLanguages.AdjacentTransferCounts.Counts
import P196.Automata.RootLanguages.AdjacentTransferCounts.MatrixPowers

/-! Unbounded integer formulas for the two actual history counts.
The finite matrix identities are checked; every subsequent exponent is proved. -/
namespace P196.PaperAdjacentTransferCounts

set_option maxRecDepth 32768
set_option maxHeartbeats 400000

theorem total_linear {V : Type} (vs : List V) (f g h z : V → Nat) (a b c : Nat)
    (hp : ∀ v, v ∈ vs → f v+a*g v+b*h v=c*z v) :
    total vs f+a*total vs g+b*total vs h=c*total vs z := by
  calc
    _ = total vs (fun v => f v+a*g v+b*h v) := by
      rw [total_add,total_add,total_mul_left,total_mul_left]
    _ = total vs (fun v => c*z v) := total_congr vs _ _ hp
    _ = _ := total_mul_left vs c z

theorem four_power_relation (k : Nat) (s t : Nat) (hs : s ∈ fourStates) (ht : t ∈ fourStates) :
    matPower fourStates fourMatrix (k+5) s t + 8*matPower fourStates fourMatrix (k+3) s t +
      96*matPower fourStates fourMatrix (k+2) s t = 12*matPower fourStates fourMatrix (k+4) s t := by
  induction k generalizing s with
  | zero => exact four_power_base s t hs ht
  | succ k ih =>
    change total fourStates (fun u => fourMatrix s u*matPower fourStates fourMatrix (k+5) u t) +
      8*total fourStates (fun u => fourMatrix s u*matPower fourStates fourMatrix (k+3) u t) +
      96*total fourStates (fun u => fourMatrix s u*matPower fourStates fourMatrix (k+2) u t) =
      12*total fourStates (fun u => fourMatrix s u*matPower fourStates fourMatrix (k+4) u t)
    apply total_linear fourStates _ _ _ _ 8 96 12
    intro u hu
    have hp := congrArg (fun x => fourMatrix s u*x) (ih u hu)
    simpa only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hp

def fourTrace (k : Nat) : Nat := matrixTrace fourStates (matPower fourStates fourMatrix k)
def fiveTrace (k : Nat) : Nat := matrixTrace fiveStates (matPower fiveStates fiveMatrix k)

theorem four_trace_relation (k : Nat) :
    fourTrace (k+5)+8*fourTrace (k+3)+96*fourTrace (k+2)=12*fourTrace (k+4) :=
  total_linear fourStates (fun s => matPower fourStates fourMatrix (k+5) s s)
    (fun s => matPower fourStates fourMatrix (k+3) s s)
    (fun s => matPower fourStates fourMatrix (k+2) s s)
    (fun s => matPower fourStates fourMatrix (k+4) s s)
    8 96 12 (fun s hs => four_power_relation k s s hs hs)

/-- The integer sequence in the paper, equal to the sum of the two
conjugate quadratic-root powers without requiring real-number primitives. -/
def fourthT : Nat → Nat
  | 0 => 2
  | 1 => 8
  | n+2 => 8*fourthT (n+1)+24*fourthT n

def fourthFormula (k : Nat) : Nat := 4^k+fourthT k

theorem fourthFormula_relation (n : Nat) :
    fourthFormula (n+3)+8*fourthFormula (n+1)+96*fourthFormula n=12*fourthFormula (n+2) := by
  have h2 : fourthT (n+2)=8*fourthT (n+1)+24*fourthT n := rfl
  have h3 : fourthT (n+3)=8*fourthT (n+2)+24*fourthT (n+1) := rfl
  simp only [fourthFormula,Nat.pow_succ]
  omega

theorem four_trace_formula (k : Nat) (hk : 0 < k) : fourTrace k=4^k+fourthT k := by
  revert hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hsmall : k < 5
    · have hc : k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
      change matrixTrace fourStates (matPower fourStates fourMatrix k)=_
      rw [four_trace_cached k (by omega) (by omega)]
      rcases hc with rfl | rfl | rfl | rfl <;> decide +kernel
    · obtain ⟨n,rfl⟩ : ∃ n, k=n+5 := ⟨k-5,by omega⟩
      have h := four_trace_relation n
      rw [ih (n+4) (by omega) (by omega),ih (n+3) (by omega) (by omega),
        ih (n+2) (by omega) (by omega)] at h
      have hf := fourthFormula_relation (n+2)
      simp only [fourthFormula,Nat.add_assoc,Nat.reduceAdd] at hf
      omega

private theorem five_power_check : fiveStates.all (fun s => fiveStates.all (fun t => decide
    (matPower fiveStates fiveMatrix 3 s t=6*fiveMatrix s t)))=true := by decide +kernel

theorem five_power_relation (k : Nat) (s t : Nat × Nat)
    (hs : s ∈ fiveStates) (ht : t ∈ fiveStates) :
    matPower fiveStates fiveMatrix (k+3) s t=6*matPower fiveStates fiveMatrix (k+1) s t := by
  induction k generalizing s with
  | zero =>
    have hc := of_decide_eq_true
      ((List.all_eq_true.mp ((List.all_eq_true.mp five_power_check) s hs)) t ht)
    have hi : matPower fiveStates fiveMatrix 1 s t=fiveMatrix s t := by
      have hc : fiveStates.all (fun s => fiveStates.all (fun t => decide
          (matPower fiveStates fiveMatrix 1 s t=fiveMatrix s t)))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp hc) s hs)) t ht)
    simpa only [Nat.zero_add,hi] using hc
  | succ k ih =>
    change total fiveStates (fun u => fiveMatrix s u*matPower fiveStates fiveMatrix (k+3) u t)=
      6*total fiveStates (fun u => fiveMatrix s u*matPower fiveStates fiveMatrix (k+1) u t)
    rw [← total_mul_left]
    apply total_congr
    intro u hu
    rw [ih u hu]
    simp only [Nat.mul_left_comm]

theorem five_trace_relation (k : Nat) : fiveTrace (k+3)=6*fiveTrace (k+1) := by
  change total fiveStates (fun s => matPower fiveStates fiveMatrix (k+3) s s)=
    6*total fiveStates (fun s => matPower fiveStates fiveMatrix (k+1) s s)
  rw [← total_mul_left]
  exact total_congr fiveStates _ _ (fun s hs => five_power_relation k s s hs hs)

theorem five_trace_odd (j : Nat) : fiveTrace (2*j+1)=0 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have h := five_trace_relation (2*j)
    rw [ih] at h
    simpa only [Nat.mul_zero,show 2*(j+1)+1=2*j+3 by omega] using h

theorem five_trace_even_succ (j : Nat) : fiveTrace (2*(j+1))=2*6^(j+1) := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have h := five_trace_relation (2*j+1)
    have harg : 2*j+1+1=2*(j+1) := by omega
    rw [harg,ih] at h
    rw [show 2*(j+1+1)=2*j+1+3 by omega,h]
    simp only [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem five_trace_even (j : Nat) (hj : 0 < j) : fiveTrace (2*j)=2*6^j := by
  cases j with
  | zero => omega
  | succ j => exact five_trace_even_succ j

theorem four_history_count_formula (k : Nat) (hk : 0 < k) :
    (fourHistories k).length=4^k+fourthT k :=
  (fourHistories_length k).trans (four_trace_formula k hk)

theorem five_history_count_formula (k : Nat) (hk : 0 < k) :
    (fiveHistories k).length=if k%2=0 then 2*6^(k/2) else 0 := by
  rw [fiveHistories_length]
  have hm := Nat.mod_lt k (by decide : 0 < 2)
  have hd := Nat.mod_add_div k 2
  by_cases he : k%2=0
  · rw [if_pos he]
    have hkq : 0 < k/2 := by omega
    have h := five_trace_even (k/2) hkq
    simpa only [show 2*(k/2)=k by omega] using h
  · rw [if_neg he]
    have h := five_trace_odd (k/2)
    simpa only [show 2*(k/2)+1=k by omega] using h

theorem no_five_odd (k : Nat) (hk : 0 < k) (ho : k%2≠0) {h : Five}
    (hh : FiveHistory k h) : False := by
  have hm := (mem_fiveHistories k hk h).mpr hh
  have hl := five_history_count_formula k hk
  rw [if_neg ho] at hl
  have hn := List.length_pos_iff.mpr (List.ne_nil_of_mem hm)
  omega

end P196.PaperAdjacentTransferCounts
