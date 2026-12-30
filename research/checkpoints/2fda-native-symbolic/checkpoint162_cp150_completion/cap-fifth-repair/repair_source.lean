import P196.Actual196C2BOneGrowingRestriction

/-!
Fifth-column coupling for the SAME original C2 b-one predecessor.
The original j,c,n are retained. The growing mode forces the original n=1;
the nongrowing mode retains all original bits and fixes its fifth coefficient
and the adjacent lower/reverse carries. Both old incoming modes remain.
The four private frame utilities are exact zero-credit copies from accepted
b3e6cdb7999add576a7e9cc2e5cdb2c88e19bc73.
This source has not entered native verification.
-/
namespace Actual196C2BOneFifthCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow SevenColumn
open Actual196C2BOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem prefix_four_frame
    (q : Nat → Nat) (a b c d : Nat)
    (hp : wordPrefix q 4 = [a,b,c,d]) :
    q 2 = c ∧ q 3 = d ∧
    DecimalDigits.carry q 3 =
      SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)) ∧
    DecimalDigits.carry q 4 =
      SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0))) := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0 = a at h0
  change q 1 = b at h1
  change q 2 = c at h2
  change q 3 = d at h3
  have hc3 : DecimalDigits.carry q 3 =
      SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)) := by
    change (q 2+(q 1+(q 0+0)/10)/10)/10 = _
    rw [h0,h1,h2]
    rfl
  have hc4 : DecimalDigits.carry q 4 =
      SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0))) := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3) = _
    rw [h3,hc3]
  exact ⟨h2,h3,hc3,hc4⟩

private theorem reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem growing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) (hpos : 0 < i)
    (hg : DecimalDigits.carry q K = 1) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi hg
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he

private theorem nongrowing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

private theorem lower_four_nongrowing (c : Nat) (hc : c<2) :
    SevenColumn.carry (3+5*c) 0=0 := by
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;> rfl

private theorem nongrowing_fourth_reverse (c r : Nat)
    (hc : c<2) (hr : r<2)
    (he : 7+9*c=lowDigit (3+5*c) 0+lowDigit (3+5*c) r) :
    r+c=1 := by
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.lowDigit] at he
  <;> omega

private theorem nongrowing_fifth_coupling (j c n r v A : Nat)
    (hj : j<2) (hc : c<2) (hn : n<2) (hv : v<2) (hA : A<19)
    (hrc : r+c=1) (hreverse : SevenColumn.carry A v=r)
    (he : 2+j+9*n=lowDigit A 0+lowDigit A v) :
    A+10*c=11+4*n+j*n ∧ SevenColumn.carry A 0+c=1 ∧
      v+2*j*n=j+n := by
  have _retained_hA := hA
  rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
  <;> rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  <;> rcases (show n=0 ∨ n=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hreverse he ⊢
  <;> omega

private theorem growing_fifth_coupling (j n r v A : Nat)
    (hj : j<2) (hn : n<2) (hr : r<2) (hv : v<2) (hA : A<19)
    (hreverse : SevenColumn.carry A v=r)
    (he : 2+j+9*n=lowDigit A 1+lowDigit 16 r) :
    n=1 ∧ A=4+j+9*r ∧ SevenColumn.carry A 1=r := by
  change (A+v)/10=r at hreverse
  change 2+j+9*n=(A+1)%10+(16+r)%10 at he
  have htail : (16+r)%10=6+r := by omega
  rw [htail] at he
  have hnOne : n=1 := by omega
  have hAnine : A≠9 := by
    intro h
    rw [h,hnOne] at he
    simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod,Nat.zero_add] at he
    omega
  have hAvalue : A=4+j+9*r := by
    rcases (show r=0 ∨ r=1 by omega) with hrZero | hrOne
    · rw [hrZero] at hreverse
      have hAsmall : A<10 := by omega
      have hsumSmall : A+1<10 := by omega
      have hmod : (A+1)%10=A+1 := Nat.mod_eq_of_lt hsumSmall
      rw [hmod] at he
      omega
    · rw [hrOne] at hreverse
      have hAlarge : 10≤A := by omega
      have hmod : (A+1)%10=A-9 := by omega
      rw [hmod] at he
      omega
  refine ⟨hnOne,hAvalue,?_⟩
  change (A+1)/10=r
  rw [hAvalue]
  rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
  <;> rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
  <;> rfl

def BOneNongrowingFifthFrame (j c n K : Nat) (q : Nat → Nat) : Prop :=
  DecimalDigits.carry q (K-4)+c=1 ∧
    q 4+10*c=11+4*n+j*n ∧
    DecimalDigits.carry q 5+c=1 ∧
    DecimalDigits.carry q (K-5)+2*j*n=j+n

def BOneGrowingFifthFrame (j n K : Nat) (q : Nat → Nat) : Prop :=
  n=1 ∧ ∃ u v, u<2 ∧ v<2 ∧
    q 4=4+j+9*u ∧ DecimalDigits.carry q 5=u ∧
    DecimalDigits.carry q (K-4)=u ∧ DecimalDigits.carry q (K-5)=v ∧
    SevenColumn.carry (q 4) v=u

def BOneFifthHistory (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[5,2,7,3+5*c] ∧
      BOneNongrowingFifthFrame j c n K (columnSum e K)) ∨
     (c=1 ∧ DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[9,14,18,16] ∧
      BOneGrowingFifthFrame j n K (columnSum e K)))

theorem refine_c2_bone_fifth_history
    (t L j c n : Nat) (d : Nat → Nat)
    (hj : j<2) (hc : c<2) (hn : n<2)
    (hp : wordPrefix (columnSum d L) 5=[10,4,14,7+9*c,2+j+9*n])
    (old : BOneIncomingHistory t L c d) :
    BOneFifthHistory t L j c n d := by
  obtain ⟨e,K,he,hK6,ht,hwidth,hcols,hmode⟩ := old
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hcolumns : ∀ i, i<L → nextColumns q K i=columnSum d L i := hcols
  have hW3 : columnSum d L 3=7+9*c :=
    congrArg (fun s : List Nat => s.getD 3 0) hp
  have hW4 : columnSum d L 4=2+j+9*n :=
    congrArg (fun s : List Nat => s.getD 4 0) hp
  have hr4bit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
  have hr5bit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-5) (by omega)
  have hq4bound : q 4<19 := by
    have h := ha.2.2.1 4 (by omega)
    omega
  have hreverse := reverse_frame q K 4 ha (by omega)
  change SevenColumn.carry (q 4) (DecimalDigits.carry q (K-5))=
    DecimalDigits.carry q (K-4) at hreverse
  refine ⟨e,K,he,hK6,ht,hwidth,hcols,?_⟩
  rcases hmode with ⟨hm0,hKL,hprefix⟩ | ⟨hc1,hm1,hKL,hprefix⟩
  · have hf := prefix_four_frame q 5 2 7 (3+5*c) hprefix
    have hq3 : q 3=3+5*c := hf.2.1
    have hql3 : DecimalDigits.carry q 3=0 := hf.2.2.1
    have hql4 : DecimalDigits.carry q 4=0 :=
      hf.2.2.2.trans (lower_four_nongrowing c hc)
    have he3 := nongrowing_emission q K 3 ha (by omega) hm0
    change nextColumns q K 3=
      lowDigit (q 3) (DecimalDigits.carry q 3)+
        lowDigit (q 3) (DecimalDigits.carry q (K-4)) at he3
    rw [hcolumns 3 (by omega),hW3,hq3,hql3] at he3
    have hrc := nongrowing_fourth_reverse c
      (DecimalDigits.carry q (K-4)) hc (by omega) he3
    have he4 := nongrowing_emission q K 4 ha (by omega) hm0
    change nextColumns q K 4=
      lowDigit (q 4) (DecimalDigits.carry q 4)+
        lowDigit (q 4) (DecimalDigits.carry q (K-5)) at he4
    rw [hcolumns 4 (by omega),hW4,hql4] at he4
    have hcoupled := nongrowing_fifth_coupling j c n
      (DecimalDigits.carry q (K-4)) (DecimalDigits.carry q (K-5)) (q 4)
      hj hc hn (by omega) hq4bound hrc hreverse he4
    have hlower5 : DecimalDigits.carry q 5+c=1 := by
      change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)+c=1
      rw [hql4]
      exact hcoupled.2.1
    exact Or.inl ⟨hm0,hKL,hprefix,hrc,hcoupled.1,hlower5,hcoupled.2.2⟩
  · have hf := prefix_four_frame q 9 14 18 16 hprefix
    have hq3 : q 3=16 := hf.2.1
    have hql4 : DecimalDigits.carry q 4=1 := hf.2.2.2
    have he4 := growing_emission q K 4 ha (by omega) (by decide) hm1
    change nextColumns q K 4=
      lowDigit (q 4) (DecimalDigits.carry q 4)+
        lowDigit (q 3) (DecimalDigits.carry q (K-4)) at he4
    rw [hcolumns 4 (by omega),hW4,hq3,hql4] at he4
    have hcoupled := growing_fifth_coupling j n
      (DecimalDigits.carry q (K-4)) (DecimalDigits.carry q (K-5)) (q 4)
      hj hn (by omega) (by omega) hq4bound hreverse he4
    have hlower5 : DecimalDigits.carry q 5=DecimalDigits.carry q (K-4) := by
      change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=_
      rw [hql4]
      exact hcoupled.2.2
    exact Or.inr ⟨hc1,hm1,hKL,hprefix,hcoupled.1,
      DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5),
      by omega,by omega,hcoupled.2.1,hlower5,rfl,rfl,hreverse⟩

theorem bone_fifth_history_preserves_incoming
    (t L j c n : Nat) (d : Nat → Nat)
    (h : BOneFifthHistory t L j c n d) :
    BOneIncomingHistory t L c d := by
  obtain ⟨e,K,he,hK6,ht,hwidth,hcols,hmode⟩ := h
  refine ⟨e,K,he,hK6,ht,hwidth,hcols,?_⟩
  rcases hmode with ⟨hm0,hKL,hprefix,_hfifth⟩ | ⟨hc1,hm1,hKL,hprefix,_hfifth⟩
  · exact Or.inl ⟨hm0,hKL,hprefix⟩
  · exact Or.inr ⟨hc1,hm1,hKL,hprefix⟩

#print axioms refine_c2_bone_fifth_history
#print axioms bone_fifth_history_preserves_incoming

end Actual196C2BOneFifthCoupling
