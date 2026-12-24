import P196.Foundations.LychrelDigitSums

/-! Insert a finite zero block into a coefficient function at a cut whose
actual forward carry is zero. All suffix carries and output digits are
transported from the same original coefficient function. No independent
carry sequence or bound on the coefficients is assumed. -/
namespace X07AdaptiveZeros.ZeroInsertion

open DecimalDigits FoldedDecimal

set_option Elab.async false
set_option maxHeartbeats 1000000

def insertZeros (q : Nat → Nat) (k d i : Nat) : Nat :=
  if i < k then q i else if i < k+d then 0 else q (i-d)

theorem carry_before (q : Nat → Nat) (k d i : Nat) (hi : i≤k) :
    carry (insertZeros q k d) i=carry q i := by
  exact carry_congr_upto (insertZeros q k d) q k
    (fun j hj => by simp [insertZeros,hj]) i hi

theorem carry_middle (q : Nat → Nat) (k d i : Nat)
    (hcut : carry q k=0) (hlo : k≤i) (hhi : i≤k+d) :
    carry (insertZeros q k d) i=0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hlo
  have hj : j≤d := by omega
  clear hlo
  induction j with
  | zero => simpa [hcut] using carry_before q k d k (Nat.le_refl k)
  | succ j ih =>
      have hp := ih (by omega) (by omega)
      have hnot : ¬k+j<k := by omega
      have hlt : k+j<k+d := by omega
      change (insertZeros q k d (k+j)+carry (insertZeros q k d) (k+j))/10=0
      simp [insertZeros,hnot,hlt,hp]

theorem carry_after (q : Nat → Nat) (k d j : Nat)
    (hcut : carry q k=0) :
    carry (insertZeros q k d) (k+d+j)=carry q (k+j) := by
  induction j with
  | zero =>
      simpa [hcut] using carry_middle q k d (k+d) hcut (by omega) (Nat.le_refl _)
  | succ j ih =>
      have hnot : ¬k+d+j<k := by omega
      have hnot' : ¬k+d+j<k+d := by omega
      have hidx : k+d+j-d=k+j := by omega
      change (insertZeros q k d (k+d+j)+carry (insertZeros q k d) (k+d+j))/10=
        (q (k+j)+carry q (k+j))/10
      simp only [insertZeros,hnot,hnot',if_false,hidx,ih]

theorem output_before (q : Nat → Nat) (k d i : Nat) (hi : i<k) :
    output (insertZeros q k d) i=output q i := by
  simp only [output,insertZeros,hi,if_true,carry_before q k d i (by omega)]

theorem output_middle (q : Nat → Nat) (k d i : Nat)
    (hcut : carry q k=0) (hlo : k≤i) (hhi : i<k+d) :
    output (insertZeros q k d) i=0 := by
  have hnot : ¬i<k := by omega
  simp [output,insertZeros,hnot,hhi,carry_middle q k d i hcut hlo (by omega)]

theorem output_after (q : Nat → Nat) (k d j : Nat)
    (hcut : carry q k=0) :
    output (insertZeros q k d) (k+d+j)=output q (k+j) := by
  have hnot : ¬k+d+j<k := by omega
  have hnot' : ¬k+d+j<k+d := by omega
  have hidx : k+d+j-d=k+j := by omega
  simp only [output,insertZeros,hnot,hnot',if_false,hidx,carry_after q k d j hcut]

#print axioms carry_before
#print axioms carry_middle
#print axioms carry_after
#print axioms output_before
#print axioms output_middle
#print axioms output_after

end X07AdaptiveZeros.ZeroInsertion
