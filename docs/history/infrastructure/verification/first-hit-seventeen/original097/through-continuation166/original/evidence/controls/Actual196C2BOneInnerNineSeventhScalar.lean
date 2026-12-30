import Std

/-!
New scalar consequences for the SAME inner-sixth-nine return.
The original column and reverse-carry variables remain distinct.
These lemmas are conditional arithmetic statements only; they assert no
actual orbit occurrence and add no identification of returned ports.
-/
namespace Actual196C2BOneInnerNineSeventhScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem outer_small_sixth_next_reverse_one
    (f x y z v d r a b c : Nat)
    (hf : f=1 ∨ f=2) (hd : d<2) (ha : a<2)
    (hb : b<2) (hc : c<2)
    (hfr : (f+d)/10=r)
    (hx : x=f%10+(4+r)%10)
    (_hxr : (x+a)/10=0)
    (hy : y=x%10+(x+a)%10)
    (_hyr : (y+b)/10=1)
    (hz : z=(y+1)%10+(y+b)%10)
    (_hzr : (z+c)/10=0)
    (hv : v=(z+1)%10+(z+c)%10)
    (hraw : v=7 ∨ v=8 ∨ v=9 ∨ v=16 ∨ v=17 ∨ v=18) :
    a=1 := by
  have hr0 : r=0 := by omega
  have hf10 : f<10 := by omega
  have hxlin : x=f+4 := by
    simpa only [hr0,Nat.add_zero,Nat.reduceMod,Nat.mod_eq_of_lt hf10] using hx
  have hxa : x+a<10 := by omega
  have hx10 : x<10 := by omega
  have hylin : y=2*x+a := by
    rw [Nat.mod_eq_of_lt hx10,Nat.mod_eq_of_lt hxa] at hy
    omega
  have hy1lo : 10≤y+1 := by omega
  have hy1hi : y+1<20 := by omega
  have hyblo : 10≤y+b := by omega
  have hybhi : y+b<20 := by omega
  have hym1 : (y+1)%10=y+1-10 := by omega
  have hymb : (y+b)%10=y+b-10 := by omega
  have hzlin : z+20=2*y+1+b := by
    rw [hym1,hymb] at hz
    omega
  have hz1 : z+1<10 := by omega
  have hzc : z+c<10 := by omega
  have hvlin : v=2*z+1+c := by
    rw [Nat.mod_eq_of_lt hz1,Nat.mod_eq_of_lt hzc] at hv
    omega
  omega

theorem nine_sixth_parent_seventh_bound
    (A B s w x y X : Nat)
    (_hA : A≤18) (hB : B≤18)
    (hs : s<2) (hw : w<2) (hx : x<2) (hy : y<2)
    (hbackA : (A+x)/10=w)
    (hfive : 9=(A+s)%10+(4+9*s+w)%10)
    (hbackB : (B+y)/10=x)
    (hseven : X=(B+(A+s)/10)%10+(A+x)%10) :
    A=5+9*w ∧ X≤15 ∧
    (X=15 → w=0 ∧ A=5 ∧ x=1 ∧ B=9 ∧ y=1 ∧
      (B+(A+s)/10)/10=0) := by
  have hsCases : s=0 ∨ s=1 := by omega
  have hwCases : w=0 ∨ w=1 := by omega
  have hxCases : x=0 ∨ x=1 := by omega
  have hAshape : A=5+9*w := by
    rcases hsCases with rfl | rfl
    all_goals rcases hwCases with rfl | rfl
    all_goals rcases hxCases with rfl | rfl
    all_goals
      simp only [Nat.zero_add,Nat.add_zero,Nat.reduceAdd,
        Nat.reduceMul,Nat.reduceMod,Nat.reduceDiv] at *
      omega
  have hlow : (A+s)/10=w := by
    rw [hAshape]
    rcases hsCases with rfl | rfl
    all_goals rcases hwCases with rfl | rfl
    all_goals decide
  have hdelay : (A+x)%10+w=5+x := by
    rw [hAshape]
    rcases hwCases with rfl | rfl
    all_goals rcases hxCases with rfl | rfl
    all_goals decide
  rw [hlow] at hseven
  have hmod : (B+w)%10<10 := Nat.mod_lt _ (by decide)
  have hXbound : X≤15 := by omega
  refine ⟨hAshape,hXbound,?_⟩
  intro hX15
  have hw0 : w=0 := by omega
  have hx1 : x=1 := by omega
  have hA5 : A=5 := by
    simpa only [hw0,Nat.mul_zero,Nat.add_zero] using hAshape
  have hmod9 : B%10=9 := by
    rw [hw0,Nat.add_zero] at hseven hmod
    omega
  have hB9 : B=9 := by omega
  have hy1 : y=1 := by
    rw [hB9,hx1] at hbackB
    omega
  refine ⟨hw0,hA5,hx1,hB9,hy1,?_⟩
  rw [hA5,hB9]
  rcases hsCases with rfl | rfl <;> decide

private theorem nine_seventh_front_columns
    (w y z p a b : Nat)
    (hwlo : 9≤w) (hwhi : w≤15)
    (ha : a<2) (hb : b<2)
    (hy : y=w%10) (hya : (y+a)/10=0)
    (hz : z=(y+1)%10+(y+a)%10)
    (hzb : (z+b)/10=1)
    (hp : p=(z+1)%10+(z+b)%10) :
    p≤6 ∧ (p=4 → w=15 ∧ y=5 ∧ a=0 ∧ z=11 ∧ b=1) := by
  have hwCases : w=9 ∨ w=10 ∨ w=11 ∨ w=12 ∨ w=13 ∨ w=14 ∨ w=15 := by omega
  rcases hwCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;>
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  all_goals
    simp only [Nat.reduceMod] at hy
    subst y
    simp only [Nat.reduceAdd,Nat.reduceMod] at hz
    subst z
    simp only [Nat.reduceAdd,Nat.reduceMod] at hp
    subst p
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at * <;>
      first | decide +kernel | omega

private theorem nine_seventh_return_columns
    (p k f r A c d e : Nat)
    (hp : p≤6) (hc : c<2) (hd : d<2) (he : e<2)
    (hk : k=(p+c)/10)
    (hf : f=p%10+(p+c)%10)
    (hr : r=(f+d)/10)
    (hA : A=f%10+(1+k+r)%10)
    (hAe : (A+e)/10=1) :
    p=4 ∧ k=0 ∧ f=8+c ∧ r=c*d ∧
      A=9+c+c*d ∧ A/10=c ∧ (c=0 → e=1) := by
  have hk0 : k=0 := by omega
  have hp10 : p<10 := by omega
  have hpc10 : p+c<10 := by omega
  have hflinear : f=2*p+c := by
    rw [Nat.mod_eq_of_lt hp10,Nat.mod_eq_of_lt hpc10] at hf
    omega
  have hpCases : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 := by omega
  subst k
  rcases hpCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;>
  rcases (show d=0 ∨ d=1 by omega) with rfl | rfl <;>
  rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceMul] at hflinear
    subst f
    simp only [Nat.reduceAdd,Nat.reduceDiv] at hr
    subst r
    simp only [Nat.reduceAdd,Nat.reduceMod] at hA
    subst A
    simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod,Nat.reduceDiv] at * <;>
      first | decide +kernel | omega

theorem nine_seventh_coupled_columns
    (w y z p k f r A a b c d e : Nat)
    (hwlo : 9≤w) (hwhi : w≤15)
    (ha : a<2) (hb : b<2) (hc : c<2) (hd : d<2) (he : e<2)
    (hy : y=w%10)
    (hya : (y+a)/10=0)
    (hz : z=(y+1)%10+(y+a)%10)
    (hzb : (z+b)/10=1)
    (hp : p=(z+1)%10+(z+b)%10)
    (hk : k=(p+c)/10)
    (hf : f=p%10+(p+c)%10)
    (hr : r=(f+d)/10)
    (hA : A=f%10+(1+k+r)%10)
    (hAe : (A+e)/10=1) :
    w=15 ∧ y=5 ∧ a=0 ∧ z=11 ∧ b=1 ∧ p=4 ∧ k=0 ∧
    f=8+c ∧ r=c*d ∧ A=9+c+c*d ∧ A/10=c ∧ (c=0 → e=1) := by
  have hfront := nine_seventh_front_columns w y z p a b
    hwlo hwhi ha hb hy hya hz hzb hp
  have hreturn := nine_seventh_return_columns p k f r A c d e
    hfront.1 hc hd he hk hf hr hA hAe
  rcases hreturn with ⟨hp4,hk0,hfshape,hrshape,hAshape,hquot,hboundary⟩
  rcases hfront.2 hp4 with ⟨hw15,hy5,ha0,hz11,hb1⟩
  exact ⟨hw15,hy5,ha0,hz11,hb1,hp4,hk0,hfshape,hrshape,hAshape,hquot,hboundary⟩

theorem nine_seventh_next_eighth_cases
    (w u a : Nat) (hw : w≤9) (_ha : a<2)
    (hu : u=(w+1)%10+5)
    (hr : (u+a)/10=0) :
    (w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=9) ∧ 5≤u ∧ u≤9 := by
  have hu9 : u≤9 := by omega
  by_cases hw9 : w=9
  · subst w
    simp only [Nat.reduceAdd,Nat.reduceMod] at hu
    omega
  · have hw1 : w+1<10 := by omega
    rw [Nat.mod_eq_of_lt hw1] at hu
    omega

#print axioms outer_small_sixth_next_reverse_one
#print axioms nine_sixth_parent_seventh_bound
#print axioms nine_seventh_coupled_columns
#print axioms nine_seventh_next_eighth_cases

end Actual196C2BOneInnerNineSeventhScalar
