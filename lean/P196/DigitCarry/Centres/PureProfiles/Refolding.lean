import P196.DigitCarry.Centres.PureProfiles.Actual

/-! REPORT_202 §1: complete arbitrary-base nonneutral refolding, including
the padded no-overflow boundary and both actual overflow endpoints. -/

namespace PaperPureProfiles

open Agent422BaseDigits

def Nonneutral (b L : Nat) (q : Nat → Nat) : Prop := ∀ i, i < L → q i ≠ b-1

def highBit (b : Nat) (q : Nat → Nat) (i : Nat) : Nat := if b ≤ q i then 1 else 0
def beforeBit (b : Nat) (q : Nat → Nat) (i : Nat) : Nat :=
  if i=0 then 0 else highBit b q (i-1)
def afterBit (b : Nat) (q : Nat → Nat) (L i : Nat) : Nat :=
  if i+1<L then highBit b q (i+1) else 0
def reduced (b : Nat) (q : Nat → Nat) (i : Nat) : Nat := q i-(b-1)*highBit b q i

theorem highBit_bound (b : Nat) (q : Nat → Nat) (i : Nat) : highBit b q i ≤ 1 := by
  unfold highBit
  split <;> omega

theorem highBit_symmetric (b L : Nat) (q : Nat → Nat) (ha : Admissible b L q)
    (i : Nat) (hi : i<L) : highBit b q i=highBit b q (L-1-i) := by
  unfold highBit
  rw [ha.2.2.2.1 i hi]

/-- Every nonneutral column determines its outgoing actual quotient carry. -/
theorem outgoing_carry (b L : Nat) (q : Nat → Nat) (hb : 2 ≤ b)
    (ha : Admissible b L q) (hn : Nonneutral b L q) (i : Nat) (hi : i<L) :
    carry b q (i+1)=highBit b q i := by
  have hc := carry_bounded b (by omega) q L ha.2.2.1 i (by omega)
  have hq := ha.2.2.1 i hi
  have hne := hn i hi
  change (q i+carry b q i)/b=highBit b q i
  unfold highBit
  split
  · apply (Nat.div_eq_iff (by omega : 0<b)).2
    constructor <;> simp only [Nat.one_mul] <;> omega
  · apply Nat.div_eq_of_lt
    omega

theorem incoming_carry (b L : Nat) (q : Nat → Nat) (hb : 2 ≤ b)
    (ha : Admissible b L q) (hn : Nonneutral b L q) (i : Nat) (hi : i≤L) :
    carry b q i=beforeBit b q i := by
  by_cases hz : i=0
  · simp [hz,carry,beforeBit]
  · have he : i-1+1=i := by omega
    have h := outgoing_carry b L q hb ha hn (i-1) (by omega)
    simpa only [he,beforeBit,hz,if_false] using h

theorem final_carry (b L : Nat) (q : Nat → Nat) (hb : 2 ≤ b)
    (ha : Admissible b L q) (hn : Nonneutral b L q) :
    carry b q L=highBit b q 0 := by
  have he : L-1+1=L := by have := ha.1; omega
  have h := outgoing_carry b L q hb ha hn (L-1) (by have := ha.1; omega)
  have hs := highBit_symmetric b L q ha 0 ha.1
  simp only [Nat.sub_zero] at hs
  simpa only [he,←hs] using h

theorem output_equation (b L : Nat) (q : Nat → Nat) (hb : 2 ≤ b)
    (ha : Admissible b L q) (hn : Nonneutral b L q) (i : Nat) (hi : i<L) :
    output b q i+b*highBit b q i=q i+beforeBit b q i := by
  have h := column_equation b q i
  rw [outgoing_carry b L q hb ha hn i hi,
    incoming_carry b L q hb ha hn i (by omega)] at h
  exact h

theorem mirror_incoming (b L : Nat) (q : Nat → Nat) (hb : 2 ≤ b)
    (ha : Admissible b L q) (hn : Nonneutral b L q) (i : Nat) (hi : i<L) :
    carry b q (L-1-i)=afterBit b q L i := by
  rw [incoming_carry b L q hb ha hn (L-1-i) (by omega)]
  unfold beforeBit afterBit
  by_cases hj : L-1-i=0
  · simp only [hj,if_true]
    have hlast : ¬i+1<L := by omega
    simp only [hlast,if_false]
  · have hnxt : i+1<L := by omega
    simp only [hj,if_false,hnxt,if_true]
    have hs := highBit_symmetric b L q ha (i+1) hnxt
    have he : L-1-i-1=L-1-(i+1) := by omega
    rw [he]
    exact hs.symm

/-- Equation (4), with the displayed padded neighbors and natural subtraction.
Both ends and width one are included in the quantifier i<L. -/
theorem no_overflow_refolding (b L : Nat) (q : Nat → Nat) (hb : 2 ≤ b)
    (ha : Admissible b L q) (hn : Nonneutral b L q)
    (hz : carry b q L=0) (i : Nat) (hi : i<L) :
    nextColumns b q L i=2*q i-2*(b*highBit b q i)+beforeBit b q i+afterBit b q L i := by
  let j := L-1-i
  have hj : j<L := by dsimp [j]; omega
  have he1 := column_equation b q i
  have he2 := column_equation b q j
  have hs : q j=q i := (ha.2.2.2.1 i hi).symm
  have hbits : highBit b q j=highBit b q i := (highBit_symmetric b L q ha i hi).symm
  rw [outgoing_carry b L q hb ha hn i hi,
    incoming_carry b L q hb ha hn i (by omega)] at he1
  rw [outgoing_carry b L q hb ha hn j hj,hbits,hs] at he2
  have hcj : carry b q j=afterBit b q L i := mirror_incoming b L q hb ha hn i hi
  rw [hcj] at he2
  have hnext : nextColumns b q L i=output b q i+output b q j := by
    simp only [j,nextColumns,columnSum,reflected,nextWidth,hz,Nat.add_zero,extended,
      hi,if_true,show L-1-i<L by omega]
  have hbound : b*highBit b q i ≤ q i := by
    unfold highBit
    split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega
  omega

theorem reduced_equation (b : Nat) (q : Nat → Nat) (i : Nat) :
    reduced b q i+(b-1)*highBit b q i=q i := by
  unfold reduced highBit
  split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

private theorem base_mul (b x : Nat) (hb : 1≤b) : b*x=(b-1)*x+x := by
  calc
    b*x=((b-1)+1)*x := by congr 1; omega
    _ = (b-1)*x+x := by rw [Nat.add_mul,Nat.one_mul]

/-- Equation (5), for both actual endpoints after the width increases. -/
theorem overflow_endpoints (b L : Nat) (q : Nat → Nat) (hb : 2 ≤ b)
    (ha : Admissible b L q) (hn : Nonneutral b L q) (ho : carry b q L=1) :
    nextColumns b q L 0=reduced b q 0 ∧ nextColumns b q L L=reduced b q 0 := by
  have hbit : highBit b q 0=1 := by rw [←final_carry b L q hb ha hn,ho]
  have he := output_equation b L q hb ha hn 0 ha.1
  have hp := reduced_equation b q 0
  simp only [hbit,beforeBit,if_true,Nat.mul_one,Nat.add_zero] at he hp
  have hout : nextColumns b q L 0=output b q 0+1 := by
    simp [nextColumns,columnSum,reflected,nextWidth,ho,extended,ha.1]
  have hsym := columnSum_symmetric (extended b q L) (L+1) 0 (by omega)
  have hright : nextColumns b q L 0=nextColumns b q L L := by
    simpa only [Nat.add_sub_cancel,Nat.sub_zero,nextColumns,nextWidth,ho] using hsym
  constructor <;> omega

/-- Equation (6), at every actual interior index of an overflowing word. -/
theorem overflow_interior (b L : Nat) (q : Nat → Nat) (hb : 2 ≤ b)
    (ha : Admissible b L q) (hn : Nonneutral b L q) (ho : carry b q L=1)
    (i : Nat) (hi : 0<i) (hiL : i<L) :
    nextColumns b q L i=reduced b q i+reduced b q (i-1) := by
  let j := L-i
  have hj : j<L := by dsimp [j]; omega
  have hjpos : 0<j := by dsimp [j]; omega
  have hip : i-1<L := by omega
  have hsym : q j=q (i-1) := by
    have hs := ha.2.2.2.1 (i-1) hip
    have he : L-1-(i-1)=j := by dsimp [j]; omega
    rw [he] at hs
    exact hs.symm
  have hbitj : highBit b q j=highBit b q (i-1) := by unfold highBit; rw [hsym]
  have hcj : carry b q j=highBit b q i := by
    rw [incoming_carry b L q hb ha hn j (by omega)]
    simp only [beforeBit,show j≠0 by omega,if_false]
    have he : j-1=L-1-i := by dsimp [j]; omega
    rw [he]
    exact (highBit_symmetric b L q ha i hiL).symm
  have hci : carry b q i=highBit b q (i-1) := by
    rw [incoming_carry b L q hb ha hn i (by omega)]
    simp only [beforeBit,show i≠0 by omega,if_false]
  have he1 := column_equation b q i
  have he2 := column_equation b q j
  rw [outgoing_carry b L q hb ha hn i hiL,hci] at he1
  rw [outgoing_carry b L q hb ha hn j hj,hbitj,hcj,hsym] at he2
  have hp1 := reduced_equation b q i
  have hp2 := reduced_equation b q (i-1)
  rw [base_mul b (highBit b q i) (by omega)] at he1
  rw [base_mul b (highBit b q (i-1)) (by omega)] at he2
  have hnext : nextColumns b q L i=output b q i+output b q j := by
    simp only [j,nextColumns,columnSum,reflected,nextWidth,ho,Nat.add_sub_cancel,
      extended,hiL,if_true,show L-i<L by omega]
  omega

end PaperPureProfiles
