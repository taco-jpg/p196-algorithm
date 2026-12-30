import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEarlier
import P196.GrowingOneReverseNineTailObstruction

/-!
The genuine growing alternative of the SAME C2 terminal row is restricted
using its complete R -> S, A -> R, B -> A, and D -> B maps.
The j=u=0 branch uses the lower-zero / two reverse-one whole-word theorem.
The separate j=u=1 branch is retained; its source has lower carry one,
source reverse zero, and target reverse one at index six.
The three renamed private frame utilities are attributed exact copies from
2b3290b3666cc8465956eacbfddc98491baf2893, with zero new credit.
All new scalar proofs use the supplied arithmetic frames directly.
No finite predecessor table or new axiom is used.
-/
namespace Actual196C2BZeroGrowingTerminalRestriction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow SevenColumn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSixths
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

private theorem c2g_reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem c2g_growing_emission (q : Nat → Nat) (K i : Nat)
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

private theorem c2g_nongrowing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

private theorem fifth_cases
    (j u A B ar br : Nat)
    (hj : j<2) (hu : u<2) (har : ar<2) (hbr : br<2)
    (hAlo : 12≤A) (hAhi : A≤17) (hBlo : 5≤B) (hBhi : B≤8)
    (hRA : 4+j+9*u=lowDigit A 0+lowDigit A ar)
    (hAB : A=lowDigit B 1+lowDigit B br) :
    (j=0 ∧ u=0 ∧ A=12 ∧ ar=0 ∧ B=5 ∧ br=1) ∨
    (j=1 ∧ u=0 ∧ A=12 ∧ ar=1 ∧ B=5 ∧ br=1) ∨
    (j=0 ∧ u=1 ∧ A=16 ∧ ar=1 ∧ B=7 ∧ br=1) ∨
    (j=1 ∧ u=1 ∧ A=17 ∧ ar=0 ∧ B=8 ∧ br=0) := by
  have hjb : j=0 ∨ j=1 := by omega
  have hub : u=0 ∨ u=1 := by omega
  rcases hjb with rfl | rfl <;> rcases hub with rfl | rfl <;>
    simp only [SevenColumn.lowDigit] at * <;> omega

private theorem sixth_zero_zero
    (x R A B rr rn an bn : Nat)
    (hx : x=7 ∨ x=8) (hR : R≤18) (hA : A≤18) (hB : B≤18)
    (hrr : rr<2) (hrn : rn<2) (han : an<2) (hbn : bn<2)
    (hRr : SevenColumn.carry R rn=rr)
    (hRX : x=lowDigit R 0+lowDigit 4 rr)
    (hAr : SevenColumn.carry A an=0)
    (hAR : R=lowDigit A 1+lowDigit A an)
    (hBr : SevenColumn.carry B bn=1)
    (hBA : A=lowDigit B 0+lowDigit B bn) :
    10≤B ∧ (B=10 → bn=1) := by
  have hrrb : rr=0 ∨ rr=1 := by omega
  have hrnb : rn=0 ∨ rn=1 := by omega
  have hanb : an=0 ∨ an=1 := by omega
  have hbnb : bn=0 ∨ bn=1 := by omega
  rcases hrrb with rfl | rfl <;> rcases hrnb with rfl | rfl <;>
    rcases hanb with rfl | rfl <;> rcases hbnb with rfl | rfl
  all_goals
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
    constructor
    · omega
    · intro h
      omega

private theorem sixth_one_one
    (R A B rr rn an bn : Nat)
    (hR : R≤18) (hA : A≤18) (hB : B≤18)
    (hrr : rr<2) (hrn : rn<2) (han : an<2) (hbn : bn<2)
    (hRr : SevenColumn.carry R rn=rr)
    (hRX : 8=lowDigit R 1+lowDigit 14 rr)
    (hAr : SevenColumn.carry A an=0)
    (hAR : R=lowDigit A 1+lowDigit A an)
    (hBr : SevenColumn.carry B bn=0)
    (hBA : A=lowDigit B 0+lowDigit B bn) :
    (R=3 ∧ A=1 ∧ B=0 ∧ bn=1) ∨
    (R=12 ∧ A=5 ∧ B=2 ∧ bn=1) := by
  have hrrb : rr=0 ∨ rr=1 := by omega
  have hrnb : rn=0 ∨ rn=1 := by omega
  have hanb : an=0 ∨ an=1 := by omega
  have hbnb : bn=0 ∨ bn=1 := by omega
  rcases hrrb with rfl | rfl <;> rcases hrnb with rfl | rfl <;>
    rcases hanb with rfl | rfl <;> rcases hbnb with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem sixth_one_zero
    (R A B rr rn an bn : Nat)
    (hR : R≤18) (hA : A≤18) (hB : B≤18)
    (hrr : rr<2) (hrn : rn<2) (han : an<2) (hbn : bn<2)
    (hRr : SevenColumn.carry R rn=rr)
    (hRX : 8=lowDigit R 0+lowDigit 5 rr)
    (hAr : SevenColumn.carry A an=1)
    (hAR : R=lowDigit A 1+lowDigit A an)
    (hBr : SevenColumn.carry B bn=1)
    (hBA : A=lowDigit B 0+lowDigit B bn) :
    15≤B := by
  have hrrb : rr=0 ∨ rr=1 := by omega
  have hrnb : rn=0 ∨ rn=1 := by omega
  have hanb : an=0 ∨ an=1 := by omega
  have hbnb : bn=0 ∨ bn=1 := by omega
  rcases hrrb with rfl | rfl <;> rcases hrnb with rfl | rfl <;>
    rcases hanb with rfl | rfl <;> rcases hbnb with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem sixth_zero_one
    (x R A B rr rn an bn : Nat)
    (hx : x=7 ∨ x=8) (hR : R≤18) (hA : A≤18) (hB : B≤18)
    (hrr : rr<2) (hrn : rn<2) (han : an<2) (hbn : bn<2)
    (hRr : SevenColumn.carry R rn=rr)
    (hRX : x=lowDigit R 1+lowDigit 13 rr)
    (hAr : SevenColumn.carry A an=1)
    (hAR : R=lowDigit A 1+lowDigit A an)
    (hBr : SevenColumn.carry B bn=1)
    (hBA : A=lowDigit B 0+lowDigit B bn) :
    15≤B := by
  have hrrb : rr=0 ∨ rr=1 := by omega
  have hrnb : rn=0 ∨ rn=1 := by omega
  have hanb : an=0 ∨ an=1 := by omega
  have hbnb : bn=0 ∨ bn=1 := by omega
  rcases hrrb with rfl | rfl <;> rcases hrnb with rfl | rfl <;>
    rcases hanb with rfl | rfl <;> rcases hbnb with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem zero_difference_sources
    (c F r n : Nat) (hc : c<2) (hF : F≤18) (hr : r<2) (hn : n<2)
    (hprev : SevenColumn.carry (5+9*c) r=c)
    (hem : 5=lowDigit F c+lowDigit (5+9*c) r)
    (hrev : SevenColumn.carry F n=r) :
    (F=0 ∧ SevenColumn.carry F c=0) ∨
    (F=9 ∧ c=1 ∧ n=1 ∧ SevenColumn.carry F c=1) := by
  have hcb : c=0 ∨ c=1 := by omega
  have hrb : r=0 ∨ r=1 := by omega
  have hnb : n=0 ∨ n=1 := by omega
  rcases hcb with rfl | rfl <;> rcases hrb with rfl | rfl <;>
    rcases hnb with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem zero_difference_high_sixth
    (c F V B r n m : Nat)
    (hc : c<2) (hF : F≤18) (hV : V≤18)
    (hr : r<2) (hn : n<2) (hm : m<2)
    (hprev : SevenColumn.carry (5+9*c) r=c)
    (hfifth : 5=lowDigit F c+lowDigit (5+9*c) r)
    (hFrev : SevenColumn.carry F n=r)
    (hsixth : B=lowDigit V (SevenColumn.carry F c)+lowDigit F n)
    (hVrev : SevenColumn.carry V m=n)
    (hB : 10≤B) :
    F=0 ∧ V=9 ∧ SevenColumn.carry F c=0 ∧ n=1 ∧ m=1 ∧ B=10 := by
  have hcases := zero_difference_sources c F r n hc hF hr hn hprev hfifth hFrev
  rcases hcases with ⟨hF0,hlo⟩ | ⟨hF9,hc1,hn1,hlo⟩
  · rw [hlo,hF0] at hsixth
    simp only [SevenColumn.lowDigit,SevenColumn.carry] at hsixth hVrev
    have hV9 : V=9 := by omega
    exact ⟨hF0,hV9,hlo,by omega,by omega,by omega⟩
  · have _source_lower_bit := hc1
    rw [hlo,hF9,hn1] at hsixth
    simp only [SevenColumn.lowDigit] at hsixth
    omega

private theorem three_difference_minimum
    (r V n m : Nat)
    (hr : r<2) (hV : V≤18) (hn : n<2) (hm : m<2)
    (hprev : SevenColumn.carry (3+9*r) n=r)
    (hem : 2=lowDigit V r+lowDigit (3+9*r) n)
    (hrev : SevenColumn.carry V m=n) :
    r=1 ∧ V=9 ∧ n=0 ∧ m=0 := by
  have hrb : r=0 ∨ r=1 := by omega
  have hnb : n=0 ∨ n=1 := by omega
  have hmb : m=0 ∨ m=1 := by omega
  rcases hrb with rfl | rfl <;> rcases hnb with rfl | rfl <;>
    rcases hmb with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem prefix_six (q : Nat → Nat) :
    wordPrefix q 6=[q 0,q 1,q 2,q 3,q 4,q 5] := by rfl

def CoupledGrowingResidual
    (K H j u : Nat) (S R A B D : Nat → Nat) : Prop :=
  j=1 ∧ u=1 ∧ S 5=8 ∧
  wordPrefix R 6=[9,14,9,16,14,12] ∧
  wordPrefix A 6=[4,17,9,7,17,5] ∧
  wordPrefix B 6=[2,8,14,13,8,2] ∧
  ∃ a b c, a<2 ∧ b<2 ∧ c<2 ∧
    wordPrefix D 6=[11,6+9*a,8+9*b,5+9*c,12,9] ∧
    DecimalDigits.carry D 6=1 ∧
    DecimalDigits.carry D (H-5)=0 ∧
    DecimalDigits.carry D (H-6)=0 ∧
    DecimalDigits.carry B (K-6)=1

private theorem growing_terminal_shape
    (K H : Nat) (B D : Nat → Nat)
    (hwidth : H+1=K) (hH : 4≤H)
    (hD : Admissible H D)
    (hmap : ∀ i, i<K → nextColumns D H i=B i)
    (hg : DecimalDigits.carry D H=1)
    (hp : wordPrefix B 4=[2,8,14,13]) :
    ∃ a b c, a<2 ∧ b<2 ∧ c<2 ∧
      wordPrefix D 4=[11,6+9*a,8+9*b,5+9*c] ∧
      DecimalDigits.carry D 4=c ∧
      DecimalDigits.carry D (H-1)=a ∧
      DecimalDigits.carry D (H-2)=b ∧
      DecimalDigits.carry D (H-3)=c := by
  have hB1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have hB2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have hB3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change B 1=8 at hB1
  change B 2=14 at hB2
  change B 3=13 at hB3
  have hpnext : wordPrefix (nextColumns D H) 4=[2,8,14,13] := by
    change [nextColumns D H 0,nextColumns D H 1,
      nextColumns D H 2,nextColumns D H 3]=_
    rw [hmap 0 (by omega),hmap 1 (by omega),
      hmap 2 (by omega),hmap 3 (by omega)]
    exact hp
  have hhead := Actual196FourteenSourceEighteenZeroReturn.growing_four_frame
    2 8 14 13 (by decide) (by decide) D H hD hH hg hpnext
  have h0 : D 0=11 := hhead.1
  let a := DecimalDigits.carry D (H-1)
  let b := DecimalDigits.carry D (H-2)
  let c := DecimalDigits.carry D (H-3)
  let d := DecimalDigits.carry D (H-4)
  have ha : a<2 := DecimalDigits.carry_bounded D H hD.2.2.1 (H-1) (by omega)
  have hb : b<2 := DecimalDigits.carry_bounded D H hD.2.2.1 (H-2) (by omega)
  have hc : c<2 := DecimalDigits.carry_bounded D H hD.2.2.1 (H-3) (by omega)
  have hd : d<2 := DecimalDigits.carry_bounded D H hD.2.2.1 (H-4) (by omega)
  have hlow1 : DecimalDigits.carry D 1=1 := by
    change (D 0+0)/10=1
    rw [h0]
  have hr0 := c2g_reverse_frame D H 0 hD (by omega)
  have hr1 := c2g_reverse_frame D H 1 hD (by omega)
  have hr2 := c2g_reverse_frame D H 2 hD (by omega)
  have hr3 := c2g_reverse_frame D H 3 hD (by omega)
  change SevenColumn.carry (D 0) a=DecimalDigits.carry D H at hr0
  change SevenColumn.carry (D 1) b=a at hr1
  change SevenColumn.carry (D 2) c=b at hr2
  change SevenColumn.carry (D 3) d=c at hr3
  rw [h0,hg] at hr0
  have he1 := c2g_growing_emission D H 1 hD (by omega) (by decide) hg
  rw [hmap 1 (by omega),hB1,hlow1] at he1
  change 8=lowDigit (D 1) 1+lowDigit (D 0) a at he1
  rw [h0] at he1
  obtain ⟨h1,hcarry1⟩ := growing_source_balance 2 6 1 (D 1) a b
    (by decide) (by decide) (by decide)
    (by have h := hD.2.2.1 1 (by omega); omega) ha hb hr0 he1 hr1
  have hlow2 : DecimalDigits.carry D 2=a := by
    change SevenColumn.carry (D 1) (DecimalDigits.carry D 1)=a
    rw [hlow1]
    exact hcarry1
  have he2 := c2g_growing_emission D H 2 hD (by omega) (by decide) hg
  rw [hmap 2 (by omega),hB2,hlow2] at he2
  change 14=lowDigit (D 2) a+lowDigit (D 1) b at he2
  rw [h1] at he2 hr1
  obtain ⟨h2,hcarry2⟩ := growing_source_balance 6 8 a (D 2) b c
    (by decide) (by decide) ha
    (by have h := hD.2.2.1 2 (by omega); omega) hb hc hr1 he2 hr2
  have hlow3 : DecimalDigits.carry D 3=b := by
    change SevenColumn.carry (D 2) (DecimalDigits.carry D 2)=b
    rw [hlow2]
    exact hcarry2
  have he3 := c2g_growing_emission D H 3 hD (by omega) (by decide) hg
  rw [hmap 3 (by omega),hB3,hlow3] at he3
  change 13=lowDigit (D 3) b+lowDigit (D 2) c at he3
  rw [h2] at he3 hr2
  obtain ⟨h3,hcarry3⟩ := growing_source_balance 8 5 b (D 3) c d
    (by decide) (by decide) hb
    (by have h := hD.2.2.1 3 (by omega); omega) hc hd hr2 he3 hr3
  have hlow4 : DecimalDigits.carry D 4=c := by
    change SevenColumn.carry (D 3) (DecimalDigits.carry D 3)=c
    rw [hlow3]
    exact hcarry3
  refine ⟨a,b,c,ha,hb,hc,?_,hlow4,rfl,rfl,rfl⟩
  change [D 0,D 1,D 2,D 3]=_
  rw [h0,h1,h2,h3]

theorem coupled_bzero_growing_terminal
    (K H j u : Nat) (S R A B D : Nat → Nat)
    (hK : 8≤K) (hwidth : H+1=K)
    (hj : j<2) (hu : u<2)
    (hR : Admissible K R) (hA : Admissible K A)
    (hB : Admissible K B) (hD : Admissible H D)
    (hRS : ∀ i, i<K+1 → nextColumns R K i=S i)
    (hAR : ∀ i, i<K → nextColumns A K i=R i)
    (hBA : ∀ i, i<K → nextColumns B K i=A i)
    (hDB : ∀ i, i<K → nextColumns D H i=B i)
    (hRg : DecimalDigits.carry R K=1)
    (hAn : DecimalDigits.carry A K=0)
    (hBn : DecimalDigits.carry B K=0)
    (hDg : DecimalDigits.carry D H=1)
    (hRp : wordPrefix R 5=[9,14,9,16,4+j+9*u])
    (hAp : wordPrefix A 4=[4,17,9,7])
    (hBp : wordPrefix B 4=[2,8,14,13])
    (hAlo : 12≤A 4) (hAhi : A 4≤17)
    (hBlo : 5≤B 4) (hBhi : B 4≤8)
    (hSsix : BZeroSixthCases j (S 5)) :
    CoupledGrowingResidual K H j u S R A B D := by
  have hH : 7≤H := by omega
  have hR0 := congrArg (fun s : List Nat => s.getD 0 0) hRp
  have hR1 := congrArg (fun s : List Nat => s.getD 1 0) hRp
  have hR2 := congrArg (fun s : List Nat => s.getD 2 0) hRp
  have hR3 := congrArg (fun s : List Nat => s.getD 3 0) hRp
  have hR4 := congrArg (fun s : List Nat => s.getD 4 0) hRp
  change R 0=9 at hR0
  change R 1=14 at hR1
  change R 2=9 at hR2
  change R 3=16 at hR3
  change R 4=4+j+9*u at hR4
  have hA0 := congrArg (fun s : List Nat => s.getD 0 0) hAp
  have hA1 := congrArg (fun s : List Nat => s.getD 1 0) hAp
  have hA2 := congrArg (fun s : List Nat => s.getD 2 0) hAp
  have hA3 := congrArg (fun s : List Nat => s.getD 3 0) hAp
  change A 0=4 at hA0
  change A 1=17 at hA1
  change A 2=9 at hA2
  change A 3=7 at hA3
  have hB0 := congrArg (fun s : List Nat => s.getD 0 0) hBp
  have hB1 := congrArg (fun s : List Nat => s.getD 1 0) hBp
  have hB2 := congrArg (fun s : List Nat => s.getD 2 0) hBp
  have hB3 := congrArg (fun s : List Nat => s.getD 3 0) hBp
  change B 0=2 at hB0
  change B 1=8 at hB1
  change B 2=14 at hB2
  change B 3=13 at hB3
  have hRlow4 : DecimalDigits.carry R 4=1 := by
    change (R 3+(R 2+(R 1+(R 0+0)/10)/10)/10)/10=1
    rw [hR0,hR1,hR2,hR3]
  have hAlow4 : DecimalDigits.carry A 4=0 := by
    change (A 3+(A 2+(A 1+(A 0+0)/10)/10)/10)/10=0
    rw [hA0,hA1,hA2,hA3]
  have hBlow4 : DecimalDigits.carry B 4=1 := by
    change (B 3+(B 2+(B 1+(B 0+0)/10)/10)/10)/10=1
    rw [hB0,hB1,hB2,hB3]
  have hRlow5 : DecimalDigits.carry R 5=u := by
    change SevenColumn.carry (R 4) (DecimalDigits.carry R 4)=u
    rw [hR4,hRlow4]
    change (4+j+9*u+1)/10=u
    omega
  have hAlow5 : DecimalDigits.carry A 5=1 := by
    change SevenColumn.carry (A 4) (DecimalDigits.carry A 4)=1
    rw [hAlow4]
    change (A 4+0)/10=1
    omega
  have hBlow5 : DecimalDigits.carry B 5=0 := by
    change SevenColumn.carry (B 4) (DecimalDigits.carry B 4)=0
    rw [hBlow4]
    change (B 4+1)/10=0
    omega
  let rr := DecimalDigits.carry R (K-5)
  let rn := DecimalDigits.carry R (K-6)
  let ar := DecimalDigits.carry A (K-5)
  let an := DecimalDigits.carry A (K-6)
  let br := DecimalDigits.carry B (K-5)
  let bn := DecimalDigits.carry B (K-6)
  have hrr : rr<2 := DecimalDigits.carry_bounded R K hR.2.2.1 (K-5) (by omega)
  have hrn : rn<2 := DecimalDigits.carry_bounded R K hR.2.2.1 (K-6) (by omega)
  have har : ar<2 := DecimalDigits.carry_bounded A K hA.2.2.1 (K-5) (by omega)
  have han : an<2 := DecimalDigits.carry_bounded A K hA.2.2.1 (K-6) (by omega)
  have hbr : br<2 := DecimalDigits.carry_bounded B K hB.2.2.1 (K-5) (by omega)
  have hbn : bn<2 := DecimalDigits.carry_bounded B K hB.2.2.1 (K-6) (by omega)
  have hR5bound := hR.2.2.1 5 (by omega)
  have hA5bound := hA.2.2.1 5 (by omega)
  have hB5bound := hB.2.2.1 5 (by omega)
  have hAfifth := c2g_nongrowing_emission A K 4 hA (by omega) hAn
  rw [hAR 4 (by omega),hR4,hAlow4] at hAfifth
  change 4+j+9*u=lowDigit (A 4) 0+lowDigit (A 4) ar at hAfifth
  have hBfifth := c2g_nongrowing_emission B K 4 hB (by omega) hBn
  rw [hBA 4 (by omega),hBlow4] at hBfifth
  change A 4=lowDigit (B 4) 1+lowDigit (B 4) br at hBfifth
  have hRsixth := c2g_growing_emission R K 5 hR (by omega) (by decide) hRg
  rw [hRS 5 (by omega),hRlow5] at hRsixth
  change S 5=lowDigit (R 5) u+lowDigit (R 4) rr at hRsixth
  rw [hR4] at hRsixth
  have hAsixth := c2g_nongrowing_emission A K 5 hA (by omega) hAn
  rw [hAR 5 (by omega),hAlow5] at hAsixth
  change R 5=lowDigit (A 5) 1+lowDigit (A 5) an at hAsixth
  have hBsixth := c2g_nongrowing_emission B K 5 hB (by omega) hBn
  rw [hBA 5 (by omega),hBlow5] at hBsixth
  change A 5=lowDigit (B 5) 0+lowDigit (B 5) bn at hBsixth
  have hRreverse := c2g_reverse_frame R K 5 hR (by omega)
  have hAreverse := c2g_reverse_frame A K 5 hA (by omega)
  have hBreverse := c2g_reverse_frame B K 5 hB (by omega)
  change SevenColumn.carry (R 5) rn=rr at hRreverse
  change SevenColumn.carry (A 5) an=ar at hAreverse
  change SevenColumn.carry (B 5) bn=br at hBreverse
  obtain ⟨a,b,c,ha,hb,hc,hDp,hDlow4,_hDrev1,_hDrev2,hDrev3⟩ :=
    growing_terminal_shape K H B D hwidth (by omega) hD hDB hDg hBp
  have hD0 := congrArg (fun s : List Nat => s.getD 0 0) hDp
  have hD1 := congrArg (fun s : List Nat => s.getD 1 0) hDp
  have hD2 := congrArg (fun s : List Nat => s.getD 2 0) hDp
  have hD3 := congrArg (fun s : List Nat => s.getD 3 0) hDp
  change D 0=11 at hD0
  change D 1=6+9*a at hD1
  change D 2=8+9*b at hD2
  change D 3=5+9*c at hD3
  let dr := DecimalDigits.carry D (H-4)
  let dn := DecimalDigits.carry D (H-5)
  let dm := DecimalDigits.carry D (H-6)
  have hdr : dr<2 := DecimalDigits.carry_bounded D H hD.2.2.1 (H-4) (by omega)
  have hdn : dn<2 := DecimalDigits.carry_bounded D H hD.2.2.1 (H-5) (by omega)
  have hdm : dm<2 := DecimalDigits.carry_bounded D H hD.2.2.1 (H-6) (by omega)
  have hD4bound := hD.2.2.1 4 (by omega)
  have hD5bound := hD.2.2.1 5 (by omega)
  have hDprevious := c2g_reverse_frame D H 3 hD (by omega)
  rw [hD3,hDrev3] at hDprevious
  change SevenColumn.carry (5+9*c) dr=c at hDprevious
  have hDfourthreverse := c2g_reverse_frame D H 4 hD (by omega)
  change SevenColumn.carry (D 4) dn=dr at hDfourthreverse
  have hDfifthreverse := c2g_reverse_frame D H 5 hD (by omega)
  change SevenColumn.carry (D 5) dm=dn at hDfifthreverse
  have hDfifth := c2g_growing_emission D H 4 hD (by omega) (by decide) hDg
  rw [hDB 4 (by omega),hDlow4] at hDfifth
  change B 4=lowDigit (D 4) c+lowDigit (D 3) dr at hDfifth
  rw [hD3] at hDfifth
  have hDlow5 : DecimalDigits.carry D 5=SevenColumn.carry (D 4) c := by
    change SevenColumn.carry (D 4) (DecimalDigits.carry D 4)=_
    rw [hDlow4]
  have hDsixth := c2g_growing_emission D H 5 hD (by omega) (by decide) hDg
  rw [hDB 5 (by omega),hDlow5] at hDsixth
  change B 5=lowDigit (D 5) (SevenColumn.carry (D 4) c)+
    lowDigit (D 4) dn at hDsixth
  have hcases := fifth_cases j u (A 4) (B 4) ar br
    hj hu har hbr hAlo hAhi hBlo hBhi hAfifth hBfifth

  have hSzero : j=0 → S 5=7 ∨ S 5=8 := by
    intro hj0
    rcases hSsix with ⟨_hj0,hx⟩ | ⟨hj1,_hx⟩
    · exact hx
    · omega
  have hSone : j=1 → S 5=8 := by
    intro hj1
    rcases hSsix with ⟨hj0,_hx⟩ | ⟨_hj1,hx⟩
    · omega
    · exact hx
  rcases hcases with
    ⟨hj0,hu0,_hA4,har0,hB4,hbr1⟩ |
    ⟨hj1,hu0,_hA4,har1,hB4,hbr1⟩ |
    ⟨hj0,hu1,_hA4,har1,hB4,hbr1⟩ |
    ⟨hj1,hu1,hA4,har0,hB4,hbr0⟩
  · rw [hj0,hu0] at hRsixth
    rw [har0] at hAreverse
    rw [hbr1] at hBreverse
    obtain ⟨hB10,hbn10⟩ := sixth_zero_zero (S 5) (R 5) (A 5) (B 5)
      rr rn an bn (hSzero hj0) hR5bound hA5bound hB5bound
      hrr hrn han hbn hRreverse hRsixth hAreverse hAsixth hBreverse hBsixth
    rw [hB4] at hDfifth
    obtain ⟨_hD40,hD59,hDcarry5,_hdn1,hdm1,hB510⟩ :=
      zero_difference_high_sixth c (D 4) (D 5) (B 5) dr dn dm
        hc hD4bound hD5bound hdr hdn hdm hDprevious hDfifth
        hDfourthreverse hDsixth hDfifthreverse hB10
    have hDlow6 : DecimalDigits.carry D 6=0 := by
      change SevenColumn.carry (D 5) (DecimalDigits.carry D 5)=0
      rw [hDlow5,hDcarry5,hD59]
    exact (GrowingOneReverseNineTail.growing_one_reverse_nine_tail_impossible
      D B H K 6 hD hB hwidth hDB hDg (by decide) (by omega)
      hD59 hDlow6 hdm1 (hbn10 hB510)).elim
  · rw [hj1,hu0,hSone hj1] at hRsixth
    rw [har1] at hAreverse
    rw [hbr1] at hBreverse
    have hB15 := sixth_one_zero (R 5) (A 5) (B 5)
      rr rn an bn hR5bound hA5bound hB5bound hrr hrn han hbn
      hRreverse hRsixth hAreverse hAsixth hBreverse hBsixth
    rw [hB4] at hDfifth
    have hB10 := zero_difference_high_sixth c (D 4) (D 5) (B 5) dr dn dm
      hc hD4bound hD5bound hdr hdn hdm hDprevious hDfifth
      hDfourthreverse hDsixth hDfifthreverse (by omega)
    have hB510 := hB10.2.2.2.2.2
    omega
  · rw [hj0,hu1] at hRsixth
    rw [har1] at hAreverse
    rw [hbr1] at hBreverse
    have hB15 := sixth_zero_one (S 5) (R 5) (A 5) (B 5)
      rr rn an bn (hSzero hj0) hR5bound hA5bound hB5bound
      hrr hrn han hbn hRreverse hRsixth hAreverse hAsixth hBreverse hBsixth
    rw [hB4] at hDfifth
    obtain ⟨hD4,hDcarry5⟩ := growing_source_balance 5 2 c (D 4) dr dn
      (by decide) (by decide) hc (by omega) hdr hdn
      hDprevious hDfifth hDfourthreverse
    rw [hDcarry5,hD4] at hDsixth
    rw [hD4] at hDfourthreverse
    have hbound := growing_output_bounds 2 dr (B 5) (D 5) dn
      hdr hdn hDfourthreverse hDsixth
    omega
  · rw [hj1,hu1,hSone hj1] at hRsixth
    rw [har0] at hAreverse
    rw [hbr0] at hBreverse
    have hlast := sixth_one_one (R 5) (A 5) (B 5)
      rr rn an bn hR5bound hA5bound hB5bound hrr hrn han hbn
      hRreverse hRsixth hAreverse hAsixth hBreverse hBsixth
    rw [hB4] at hDfifth
    obtain ⟨hD4shape,hDcarry5⟩ := growing_source_balance 5 3 c (D 4) dr dn
      (by decide) (by decide) hc (by omega) hdr hdn
      hDprevious hDfifth hDfourthreverse
    rw [hDcarry5,hD4shape] at hDsixth
    rw [hD4shape] at hDfourthreverse
    have hbound := growing_output_bounds 3 dr (B 5) (D 5) dn
      hdr hdn hDfourthreverse hDsixth
    rcases hlast with ⟨_hR3,_hA1,hB50,_hbn1⟩ | ⟨hR512,hA55,hB52,hbn1⟩
    · omega
    · rw [hB52] at hDsixth
      obtain ⟨hdr1,hD59,hdn0,hdm0⟩ :=
        three_difference_minimum dr (D 5) dn dm
          hdr hD5bound hdn hdm hDfourthreverse hDsixth hDfifthreverse
      have hD412 : D 4=12 := by
        rw [hdr1] at hD4shape
        exact hD4shape
      have hDlow6 : DecimalDigits.carry D 6=1 := by
        change SevenColumn.carry (D 5) (DecimalDigits.carry D 5)=1
        rw [hDlow5,hDcarry5,hdr1,hD59]
      refine ⟨hj1,hu1,hSone hj1,?_,?_,?_,a,b,c,ha,hb,hc,?_,
        hDlow6,hdn0,hdm0,hbn1⟩
      · rw [prefix_six,hR0,hR1,hR2,hR3,hR4,hR512,hj1,hu1]
      · rw [prefix_six,hA0,hA1,hA2,hA3,hA4,hA55]
      · rw [prefix_six,hB0,hB1,hB2,hB3,hB4,hB52]
      · rw [prefix_six,hD0,hD1,hD2,hD3,hD412,hD59]

#print axioms coupled_bzero_growing_terminal

end Actual196C2BZeroGrowingTerminalRestriction




