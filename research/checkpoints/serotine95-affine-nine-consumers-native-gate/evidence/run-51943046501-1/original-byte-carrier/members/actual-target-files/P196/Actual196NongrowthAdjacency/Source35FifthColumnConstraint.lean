import P196.Foundations.LychrelDigitSums

/-!
Source-only draft. No Lean execution or native acceptance is claimed.
Exact conditional fifth-column consequence of the three nongrowing rows
in Manager82 source35, composed with the selected Original81 six-column
prefix. This file does not prove original caller attachment.
-/

namespace P196.Actual196NongrowthAdjacency.Source35FifthColumnConstraint
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

private theorem folded_step
    (a : Nat → Nat) (K j lo hi T : Nat) (ha : Admissible K a)
    (hc : carry a K=0) (hj : j<K)
    (hlo : carry a j=lo) (hhi : carry a (K-j)=hi)
    (ht : nextColumns a K j=T) :
    a j≤18 ∧ carry a (j+1)≤1 ∧ carry a (K-(j+1))≤1 ∧
    carry a (j+1)=(a j+lo)/10 ∧
    hi=(a j+carry a (K-(j+1)))/10 ∧
    T+10*(carry a (j+1)+hi)=2*a j+lo+carry a (K-(j+1)) := by
  have hs := ha.2.2.2.1
  have hb := carry_bounded a K ha.2.2.1
  have hlow : carry a (j+1)=(a j+lo)/10 := by
    change (a j+carry a j)/10=(a j+lo)/10
    rw [hlo]
  have hback := (folded_carry_transition a K j hj hs).2
  have hback' : hi=(a j+carry a (K-(j+1)))/10 := by
    simpa only [hhi,show K-1-j=K-(j+1) by omega] using hback
  have he := next_column_no_overflow a K j hj hs hc
  have he' : T+10*(carry a (j+1)+hi)=2*a j+lo+carry a (K-(j+1)) := by
    simpa only [ht,hlo,hhi,show K-1-j=K-(j+1) by omega] using he
  exact ⟨ha.2.2.1 j hj,hb (j+1) (by omega),
    hb (K-(j+1)) (Nat.sub_le K (j+1)),hlow,hback',he'⟩

private theorem fifth_scalar
    (X Y Z r s t c e : Nat)
    (hr : r ≤ 1) (hs : s ≤ 1) (ht : t ≤ 1) (he : e ≤ 1)
    (hX : X+r ≤ 9) (hY : Y+s ≤ 9) (hZ : Z+t ≤ 9)
    (hXY : Y=2*X+r)
    (hYZ : Z+10*c=2*Y+1+s)
    (hc : c=(Y+1)/10)
    (hZQ : 2*Z+t=2+9*e) :
    X=e ∧ Y=2*e ∧ Z=4*e+1 ∧ r=0 ∧ s=0 ∧ t=e ∧ c=0 := by
  have hXb : X ≤ 9 := Nat.le_trans (by omega : X ≤ X+r) hX
  have hYb : Y ≤ 9 := Nat.le_trans (by omega : Y ≤ Y+s) hY
  have hZb : Z ≤ 9 := Nat.le_trans (by omega : Z ≤ Z+t) hZ
  by_cases he0 : e=0
  · omega
  · have he1 : e=1 := by omega
    omega

private theorem growing_fifth_scalar
    (A J e w H : Nat)
    (hA : A ≤ 18) (hJ : J ≤ 1) (he : e ≤ 1)
    (hw : w ≤ 1) (hH : H ≤ 1)
    (hback : H=(A+J)/10)
    (hemit : (A+w)%10+(9*w+H)%10=e)
    (hwh : w=1 → H=1) :
    A=e+9*H ∧ w≤H ∧ H≤e+w ∧ (e=0 ∧ w=1 → J=1) := by
  by_cases hw0 : w=0
  · by_cases hH0 : H=0 <;> omega
  · have hw1 : w=1 := by omega
    have hH1 : H=1 := hwh hw1
    omega

/-- The SAME three nongrowing successors force their fifth columns and cuts. -/
theorem three_nongrowing_fifth_columns
    (x y z : Nat → Nat) (W e : Nat)
    (hW : 5 ≤ W)
    (hx : Admissible W x) (hy : Admissible W y) (hz : Admissible W z)
    (hxng : carry x W=0) (hyng : carry y W=0) (hzng : carry z W=0)
    (hxl : carry x 4=0) (hxh : carry x (W-4)=0)
    (hyl : carry y 4=1) (hyh : carry y (W-4)=0)
    (hzl : carry z 4=0) (hzh : carry z (W-4)=0)
    (hxy : nextColumns x W 4=y 4)
    (hyz : nextColumns y W 4=z 4)
    (hzq : nextColumns z W 4=2+9*e)
    (he : e ≤ 1) :
    x 4=e ∧ y 4=2*e ∧ z 4=4*e+1 ∧
    carry x (W-5)=0 ∧ carry y (W-5)=0 ∧
    carry z (W-5)=e ∧ carry y 5=0 := by
  have hi : 4<W := by omega
  obtain ⟨hxb,hxc,hr,hxlow,hxback,hxe⟩ :=
    folded_step x W 4 0 0 (y 4) hx hxng hi hxl hxh hxy
  obtain ⟨hyb,hyc,hs,hylow,hyback,hye⟩ :=
    folded_step y W 4 1 0 (z 4) hy hyng hi hyl hyh hyz
  obtain ⟨hzb,hzc,ht,hzlow,hzback,hze⟩ :=
    folded_step z W 4 0 0 (2+9*e) hz hzng hi hzl hzh hzq
  have hfour : 4+1=5 := rfl
  simp only [hfour, Nat.add_zero] at
    hxc hr hxlow hxback hxe hyc hs hylow hyback hye hzc ht hzlow hzback hze
  have hX : x 4+carry x (W-5)≤9 := by omega
  have hY : y 4+carry y (W-5)≤9 := by omega
  have hZ : z 4+carry z (W-5)≤9 := by omega
  have hxc0 : carry x 5=0 := by omega
  have hzc0 : carry z 5=0 := by omega
  have hXY : y 4=2*x 4+carry x (W-5) := by omega
  have hYZ : z 4+10*carry y 5=2*y 4+1+carry y (W-5) := by omega
  have hZQ : 2*z 4+carry z (W-5)=2+9*e := by omega
  exact fifth_scalar (x 4) (y 4) (z 4)
    (carry x (W-5)) (carry y (W-5)) (carry z (W-5))
    (carry y 5) e hr hs ht he hX hY hZ hXY hYZ hylow hZQ

/-- The SAME growing parent has fifth coefficient e+9*H with correlated bits. -/
theorem growing_parent_fifth_column
    (a : Nat → Nat) (L e w H : Nat)
    (hL : 5 ≤ L) (ha : Admissible L a)
    (hg : carry a L=1)
    (ha3 : a 3=9*w)
    (hal : carry a 4=w) (hah : carry a (L-4)=H)
    (hnext : nextColumns a L 4=e)
    (he : e ≤ 1) (hw : w ≤ 1) (hH : H ≤ 1)
    (hwh : w=1 → H=1) :
    a 4=e+9*H ∧ w≤H ∧ H≤e+w ∧
    (e=0 ∧ w=1 → carry a (L-5)=1) := by
  have hi : 4<L := by omega
  have hj : 3<L := by omega
  have hb := carry_bounded a L ha.2.2.1
  have hJ : carry a (L-5)≤1 := hb (L-5) (Nat.sub_le L 5)
  have hback := (folded_carry_transition a L 4 hi ha.2.2.2.1).2
  have hback' : H=(a 4+carry a (L-5))/10 := by
    simpa only [hah,show L-1-4=L-5 by omega] using hback
  have hd := folded_delay_update a L 3 hj ha.2.2.2.1
  have hd' : extended a L (L-4)=(9*w+H)%10 := by
    simpa only [show 3+1=4 from rfl,show L-1-3=L-4 by omega,ha3,hah] using hd
  have hem := folded_emission_overflow a L 4 hi hg
  have hem' : (a 4+w)%10+(9*w+H)%10=e := by
    simpa only [hnext,hal,hd'] using hem.symm
  exact growing_fifth_scalar (a 4) (carry a (L-5)) e w H
    (ha.2.2.1 4 hi) hJ he hw hH hback' hem' hwh

#print axioms P196.Actual196NongrowthAdjacency.Source35FifthColumnConstraint.three_nongrowing_fifth_columns
#print axioms P196.Actual196NongrowthAdjacency.Source35FifthColumnConstraint.growing_parent_fifth_column
end P196.Actual196NongrowthAdjacency.Source35FifthColumnConstraint
