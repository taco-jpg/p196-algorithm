import Lean.PrivateName
import P196.Actual196TwoFourteenPZeroAOneTenNineOne

/-!
Continue the SAME actual [8,4,9,10+b] family through three nongrowing
predecessors and one growing predecessor. The fourth earlier row is
[10,9,1,2+9*r]. Both r values remain; when r=1 its SAME incoming mode
must grow, and its actual source is [9,9,11,18].
All maps, widths, ages, and terminal ports refer to the retained witnesses.

The fixed nongrowing cells specialize accepted nongrowing_inverse_unique
and nine_zero_ports. The two-one mode proof reuses the first-two-cell
pattern of accepted SixteenNine.two_one_two_growing_impossible; no new
generic mode credit is claimed. Accepted TenNineOne supplies the exact
head-ten frame, the two-twelve mode guard, and the five-four-ten high
guard. No inverse enumeration or source execution is used.
-/
namespace Actual196EightFourNineTenBitHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TwoFourteenPZeroAOne

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "eightNineAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoFourteenPZeroAOneSixteenNine
    (`Actual196TwoFourteenPZeroAOne ++ n.getId)))

macro "eightNineTenPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoFourteenPZeroAOneTenNineOne
    (`Actual196TwoFourteenPZeroAOne ++ n.getId)))

private theorem two_twelve_four_seventeen_source
    (s : List Nat) (h : NoOverflow [2,12,4,17] s 0 0) :
    s=[1,6,2,8] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=1 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 2 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=6 ∧ z=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 12 B 0 0 z
      (by decide) (by decide) (by decide) hB (by decide) hz hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=2 ∧ c=0 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 4 C 0 0 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=8 ∧ n=1 ∧ SevenColumn.carry D 0=0 := by
    simpa using nongrowing_inverse_unique 17 D 0 0 n
      (by decide) (by decide) (by decide) hD (by decide) hn hy3 he3
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1,h3.1]

private theorem actual_two_twelve_four_seventeen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,12,4,17]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[2,12,4,17] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    apply short_forward_nongrowing 2 [12,4,17] (by decide) (by decide)
      (q:=q) (K:=K) (ha:=ha) (hK:=by change 4≤K; exact hK) (hp:=hip)
    exact (eightNineTenPrior% two_twelve_growing_impossible) [4,17]
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 2 12 4 17 d hL hd hp hmode
  have hs := two_twelve_four_seventeen_source _ hno
  have h0 := congrArg (fun v : List Nat => v.getD 0 0) hs
  have h1 := congrArg (fun v : List Nat => v.getD 1 0) hs
  have h2 := congrArg (fun v : List Nat => v.getD 2 0) hs
  change columnSum e K 0=1 at h0
  change columnSum e K 1=6 at h1
  change columnSum e K 2=2 at h2
  have hp3 : wordPrefix (columnSum e K) 3=[1,6,2] := by
    rw [prefix_three,h0,h1,h2]
  exact actual_one_six_two_impossible (t-1) K e (by omega) he hp3

private theorem five_four_ten_fifteen_source
    (s : List Nat) (h : NoOverflow [5,4,10,15] s 0 0) :
    s=[2,12,4,17] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=2 ∧ a=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 5 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=12 ∧ z=0 ∧ SevenColumn.carry B 0=1 := by
    simpa using nongrowing_inverse_unique 4 B 0 1 z
      (by decide) (by decide) (by decide) hB (by decide) hz hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=4 ∧ c=1 ∧ SevenColumn.carry C 1=0 := by
    simpa using nongrowing_inverse_unique 10 C 1 0 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=17 ∧ n=1 ∧ SevenColumn.carry D 0=1 := by
    simpa using nongrowing_inverse_unique 15 D 0 1 n
      (by decide) (by decide) (by decide) hD (by decide) hn hy3 he3
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1,h3.1]

private theorem actual_five_four_ten_fifteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,4,10,15]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[5,4,10,15] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 5 [4,10,15] (by decide) (by decide)
      (five_four_ten_high_growing_impossible 15 (by decide))
      q K ha (by change 4≤K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 5 4 10 15 d hL hd hp hmode
  exact actual_two_twelve_four_seventeen_impossible (t-1) K e (by omega) he
    (five_four_ten_fifteen_source _ hno)

private theorem ten_nine_one_eleven_source
    (s : List Nat) (h : NoOverflow [10,9,1,11] s 0 0) :
    s=[5,4,10,15] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=5 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 10 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=4 ∧ z=1 ∧ SevenColumn.carry B 0=0 := by
    exact nine_zero_ports B z hB hz hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=10 ∧ c=1 ∧ SevenColumn.carry C 0=1 := by
    simpa using nongrowing_inverse_unique 1 C 0 1 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=15 ∧ n=0 ∧ SevenColumn.carry D 1=1 := by
    simpa using nongrowing_inverse_unique 11 D 1 1 n
      (by decide) (by decide) (by decide) hD (by decide) hn hy3 he3
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1,h3.1]

private theorem ten_nine_one_eleven_growing_source
    (s : List Nat) (h : OverflowTail [9,1,11] s 9 0 1) :
    ∃ n, n<2 ∧ s=[9,11,18] ∧ SevenColumn.carry 18 n=1 := by
  obtain ⟨A,p,s1,hs0,hA,hp,hy0,he0,tail0⟩ := overflow_uncons h
  change (9+p)/10=1 at hy0
  have hp1 : p=1 := by omega
  change 9=A%10+(9+p)%10 at he0
  have hdivA := Nat.mod_add_div A 10
  have hA9 : A=9 := by omega
  obtain ⟨B,q,s2,hs1,hB,hq,hy1,he1,tail1⟩ := overflow_uncons tail0
  change (A+q)/10=p at hy1
  have hq1 : q=1 := by omega
  rw [hA9,hq1] at he1
  change 1=B%10 at he1
  obtain ⟨C,r,s3,hs2,hC,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  change (B+r)/10=q at hy2
  have hdivB := Nat.mod_add_div B 10
  have hB11 : B=11 := by omega
  rw [hA9,hB11] at he2
  change 11=(C+1)%10+(11+r)%10 at he2
  have hmod : (11+r)%10=1+r := by omega
  rw [hmod] at he2
  have hbound := Nat.mod_lt (C+1) (by decide : 0<10)
  have hr1 : r=1 := by omega
  obtain ⟨n,hn,hterminal⟩ := tail2.outer_carry
  change (C+n)/10=r at hterminal
  have hdivC := Nat.mod_add_div (C+1) 10
  have hC18 : C=18 := by omega
  have hnil : s3=[] := by cases tail2; rfl
  refine ⟨n,hn,?_,?_⟩
  · rw [hs0,hs1,hs2,hnil,hA9,hB11,hC18]
  · change (18+n)/10=1
    omega

private theorem nine_nine_eleven_eighteen_width
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 4≤K)
    (hp : wordPrefix q 4=[9,9,11,18]) : 7≤K := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0=9 at h0
  change q 1=9 at h1
  change q 2=11 at h2
  change q 3=18 at h3
  by_cases hwide : 7≤K
  · exact hwide
  · exfalso
    have hcases : K=4 ∨ K=5 ∨ K=6 := by omega
    rcases hcases with hfour | hfive | hsix
    · have hsym := ha.2.2.2.1 0 (by omega)
      have heq : q 0=q 3 := by simpa only [hfour] using hsym
      omega
    · have hsym := ha.2.2.2.1 1 (by omega)
      have heq : q 1=q 3 := by simpa only [hfive] using hsym
      omega
    · have hsym := ha.2.2.2.1 2 (by omega)
      have heq : q 2=q 3 := by simpa only [hsix] using hsym
      omega

def TenNineOneElevenGrowingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  0<t ∧ 8≤L ∧ ∃ (e : Nat → Nat) (K n : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 7≤K ∧ n<2 ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 4=[9,9,11,18] ∧
    OverflowTail [9,1,11] (segment (columnSum e K) 1 3) 9 0 1 ∧
    SevenColumn.carry 18 n=1

theorem actual_ten_nine_one_eleven_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[10,9,1,11]) :
    TenNineOneElevenGrowingHistory t L d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have hK : 4≤K := by omega
  have hip := (image_four q K L d (by omega) hmap).trans hp
  have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
  have ho : DecimalDigits.carry q K=1 := by
    by_cases hz : DecimalDigits.carry q K=0
    · have hKL : K=L := by simpa [nextWidth,hz] using hw
      have hno := nongrowing_prefix q K 4 [10,9,1,11] ha hK hz hip
      have hs := ten_nine_one_eleven_source _ hno
      exact False.elim (actual_five_four_ten_fifteen_impossible
        (t-1) K e (by omega) he hs)
    · omega
  have hKL : K+1=L := by simpa [nextWidth,ho] using hw
  obtain ⟨hzero,htail⟩ :=
    (eightNineTenPrior% ten_head_growing_four_frame) 9 1 11 q K ha hK ho hip
  obtain ⟨n,hn,hs,hterminal⟩ := ten_nine_one_eleven_growing_source _ htail
  have h1 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h3 := congrArg (fun s : List Nat => s.getD 2 0) hs
  change q 1=9 at h1
  change q 2=11 at h2
  change q 3=18 at h3
  have hpq : wordPrefix q 4=[9,9,11,18] := by
    rw [prefix_four,hzero,h1,h2,h3]
  have hK7 := nine_nine_eleven_eighteen_width q K ha hK hpq
  exact ⟨ht,by omega,e,K,n,he,hKL,hK7,hn,hw,hmap,ho,hpq,htail,hterminal⟩

private theorem eight_four_nine_ten_bit_source
    (b : Nat) (hb : b<2) (s : List Nat)
    (h : NoOverflow [8,4,9,10+b] s 0 0) : s=[4,2,4,15] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=4 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 8 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=2 ∧ z=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 4 B 0 0 z
      (by decide) (by decide) (by decide) hB (by decide) hz hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := nine_zero_ports C c hC hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 := nongrowing_inverse_unique (10+b) D 0 1 n
    (by omega) (by omega) (by omega) hD (by decide) hn hy3 he3
  have hD15 : D=15 := by omega
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1,hD15]

private theorem four_two_four_fifteen_source
    (s : List Nat) (h : NoOverflow [4,2,4,15] s 0 0) :
    s=[2,1,2,7] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=2 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 4 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=1 ∧ z=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 2 B 0 0 z
      (by decide) (by decide) (by decide) hB (by decide) hz hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=2 ∧ c=0 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 4 C 0 0 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=7 ∧ n=1 ∧ SevenColumn.carry D 0=0 := by
    simpa using nongrowing_inverse_unique 15 D 0 0 n
      (by decide) (by decide) (by decide) hD (by decide) hn hy3 he3
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1,h3.1]

private theorem two_one_two_seven_growing_false
    (s : List Nat) (h : OverflowTail [1,2,7] s 11 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,_s2,_hs1,_hB,hq,hy1,he1,_tail1⟩ := overflow_uncons tail0
  have hdivA := Nat.mod_add_div (A+1) 10
  change 1=(A+1)%10+(11+p)%10 at he0
  have hp0 : p=0 := by omega
  have hA9 : A=9 := by omega
  change (A+q)/10=p at hy1
  have hq0 : q=0 := by omega
  rw [hA9,hq0] at he1
  change 2=(B+1)%10+9 at he1
  omega

private theorem two_one_two_seven_source
    (s : List Nat) (h : NoOverflow [2,1,2,7] s 0 0) :
    s=[1,0,11,3] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=1 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 2 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z,s2,hs1,hB,hz,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=0 ∧ z=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 1 B 0 0 z
      (by decide) (by decide) (by decide) hB (by decide) hz hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=11 ∧ c=0 ∧ SevenColumn.carry C 0=1 := by
    simpa using nongrowing_inverse_unique 2 C 0 1 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,n,s4,hs3,hD,hn,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=3 ∧ n=0 ∧ SevenColumn.carry D 1=0 := by
    simpa using nongrowing_inverse_unique 7 D 1 0 n
      (by decide) (by decide) (by decide) hD (by decide) hn hy3 he3
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1,h3.1]

private theorem one_zero_eleven_three_growing_source
    (s : List Nat) (h : OverflowTail [0,11,3] s 10 1 1) :
    ∃ r n, r<2 ∧ n<2 ∧ s=[9,1,2+9*r] ∧
      SevenColumn.carry (2+9*r) 0=r ∧
      SevenColumn.carry (2+9*r) n=r := by
  obtain ⟨A,p,s1,hs0,hA,hp,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,s2,hs1,_hB,hq,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hdivA := Nat.mod_add_div (A+1) 10
  change 0=(A+1)%10+(10+p)%10 at he0
  have hp0 : p=0 := by omega
  have hA9 : A=9 := by omega
  change (A+q)/10=p at hy1
  have hq0 : q=0 := by omega
  rw [hA9,hq0] at he1 tail1
  change 11=(B+1)%10+9 at he1
  obtain ⟨C,r,s3,hs2,hC,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  change (B+r)/10=0 at hy2
  have hdivB := Nat.mod_add_div (B+1) 10
  have hB1 : B=1 := by omega
  rw [hB1] at he2
  change 3=SevenColumn.lowDigit C 0+SevenColumn.lowDigit 1 r at he2
  have hy : SevenColumn.carry 1 r=0 := by
    change (1+r)/10=0
    omega
  obtain ⟨n,hn,hterminal⟩ := tail2.outer_carry
  obtain ⟨hCval,hClow⟩ := growing_source_balance 1 2 0 C r n
    (by decide) (by decide) (by decide) hC hr hn hy he2 hterminal
  have hnil : s3=[] := by cases tail2; rfl
  refine ⟨r,n,hr,hn,?_,?_,?_⟩
  · rw [hs0,hs1,hs2,hnil,hA9,hB1,hCval]
  · simpa only [hCval] using hClow
  · simpa only [hCval] using hterminal

private theorem ten_nine_one_bit_width
    (q : Nat → Nat) (K r : Nat) (ha : Admissible K q) (hK : 4≤K)
    (_hr : r<2) (hp : wordPrefix q 4=[10,9,1,2+9*r]) : 7≤K := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0=10 at h0
  change q 1=9 at h1
  change q 2=1 at h2
  change q 3=2+9*r at h3
  by_cases hwide : 7≤K
  · exact hwide
  · exfalso
    have hcases : K=4 ∨ K=5 ∨ K=6 := by omega
    rcases hcases with hfour | hfive | hsix
    · have hsym := ha.2.2.2.1 0 (by omega)
      have heq : q 0=q 3 := by simpa only [hfour] using hsym
      omega
    · have hsym := ha.2.2.2.1 1 (by omega)
      have heq : q 1=q 3 := by simpa only [hfive] using hsym
      omega
    · have hsym := ha.2.2.2.1 2 (by omega)
      have heq : q 2=q 3 := by simpa only [hsix] using hsym
      omega

def EightFourNineTenBitHistory
    (t L b : Nat) (d : Nat → Nat) : Prop :=
  4≤t ∧ 8≤L ∧ ∃ (e f g q : Nat → Nat) (E F G K r n : Nat),
    SameNongrowingFourStep t L d e E [8,4,9,10+b] [4,2,4,15] ∧
    SameNongrowingFourStep (t-1) E e f F [4,2,4,15] [2,1,2,7] ∧
    SameNongrowingFourStep ((t-1)-1) F f g G [2,1,2,7] [1,0,11,3] ∧
    Canonical (orbit 196 ((((t-1)-1)-1)-1)) q K ∧
    K+1=G ∧ 7≤K ∧ r<2 ∧ n<2 ∧
    nextWidth (columnSum q K) K=G ∧
    (∀ j, j<G → nextColumns (columnSum q K) K j=columnSum g G j) ∧
    DecimalDigits.carry (columnSum q K) K=1 ∧
    wordPrefix (columnSum q K) 4=[10,9,1,2+9*r] ∧
    OverflowTail [0,11,3] (segment (columnSum q K) 1 3) 10 1 1 ∧
    SevenColumn.carry (2+9*r) 0=r ∧
    SevenColumn.carry (2+9*r) n=r ∧
    (r=1 → TenNineOneElevenGrowingHistory ((((t-1)-1)-1)-1) K q)

theorem actual_eight_four_nine_ten_bit_history
    (t L b : Nat) (d : Nat → Nat) (hL : 6≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[8,4,9,10+b]) :
    EightFourNineTenBitHistory t L b d := by
  have hmode0 : ∀ v N, Admissible N v → 4≤N →
      wordPrefix (nextColumns v N) 4=[8,4,9,10+b] →
      DecimalDigits.carry v N=0 := by
    intro v N ha hN hip
    apply short_forward_nongrowing 8 [4,9,10+b] (by decide) (by decide)
      (q:=v) (K:=N) (ha:=ha) (hK:=by change 4≤N; exact hN) (hp:=hip)
    intro z hz
    exact (eightNineAccepted% growing_second_below_head_impossible)
      8 4 [9,10+b] z (by decide) (by decide) (by decide) hz
  obtain ⟨e,E,he,hEL,hwe,hme,hne,hnoe⟩ :=
    actual_nongrowing_four_relation t L 8 4 9 (10+b) d (by omega) hd hp hmode0
  have hep := eight_four_nine_ten_bit_source b hb _ hnoe
  have hstep0 : SameNongrowingFourStep t L d e E
      [8,4,9,10+b] [4,2,4,15] :=
    ⟨he,hEL,hwe,hme,hne,hp,hep,hnoe⟩
  have hmode1 : ∀ v N, Admissible N v → 4≤N →
      wordPrefix (nextColumns v N) 4=[4,2,4,15] →
      DecimalDigits.carry v N=0 := by
    intro v N ha hN hip
    apply short_forward_nongrowing 4 [2,4,15] (by decide) (by decide)
      (q:=v) (K:=N) (ha:=ha) (hK:=by change 4≤N; exact hN) (hp:=hip)
    intro z hz
    exact (eightNineAccepted% growing_second_below_head_impossible)
      4 2 [4,15] z (by decide) (by decide) (by decide) hz
  obtain ⟨f,F,hf,hFE,hwf,hmf,hnf,hnof⟩ :=
    actual_nongrowing_four_relation (t-1) E 4 2 4 15 e
      (by omega) he hep hmode1
  have hfp := four_two_four_fifteen_source _ hnof
  have hstep1 : SameNongrowingFourStep (t-1) E e f F
      [4,2,4,15] [2,1,2,7] :=
    ⟨hf,hFE,hwf,hmf,hnf,hep,hfp,hnof⟩
  have hmode2 : ∀ v N, Admissible N v → 4≤N →
      wordPrefix (nextColumns v N) 4=[2,1,2,7] →
      DecimalDigits.carry v N=0 := by
    intro v N ha hN hip
    exact short_forward_nongrowing 2 [1,2,7] (by decide) (by decide)
      two_one_two_seven_growing_false v N ha (by change 4≤N; exact hN) hip
  obtain ⟨g,G,hg,hGF,hwg,hmg,hng,hnog⟩ :=
    actual_nongrowing_four_relation ((t-1)-1) F 2 1 2 7 f
      (by omega) hf hfp hmode2
  have hgp := two_one_two_seven_source _ hnog
  have hstep2 : SameNongrowingFourStep ((t-1)-1) F f g G
      [2,1,2,7] [1,0,11,3] :=
    ⟨hg,hGF,hwg,hmg,hng,hfp,hgp,hnog⟩
  have ht3 := actual_width_four_positive (((t-1)-1)-1) G g (by omega) hg
  have hhead := congrArg (fun z : List Nat => z.getD 0 0) hgp
  change columnSum g G 0=1 at hhead
  obtain ⟨q,K,hq,hwq,hmq,hoq⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      (((t-1)-1)-1) G g ht3 (by omega) hg hhead
  let a := columnSum q K
  have ha : Admissible K a := canonical_admissible _ _ _ hq
  change nextWidth a K=G at hwq
  change DecimalDigits.carry a K=1 at hoq
  have hKG : K+1=G := by simpa [nextWidth,hoq] using hwq
  have hK4 : 4≤K := by omega
  have hip := (image_four a K G g (by omega) hmq).trans hgp
  obtain ⟨hzero,htail⟩ := growing_four_frame 1 0 11 3
    (by decide) (by decide) a K ha hK4 hoq hip
  obtain ⟨r,n,hr,hn,hs,hlow,hterminal⟩ :=
    one_zero_eleven_three_growing_source _ htail
  have h1 := congrArg (fun z : List Nat => z.getD 0 0) hs
  have h2 := congrArg (fun z : List Nat => z.getD 1 0) hs
  have h3 := congrArg (fun z : List Nat => z.getD 2 0) hs
  change a 1=9 at h1
  change a 2=1 at h2
  change a 3=2+9*r at h3
  have hqp : wordPrefix a 4=[10,9,1,2+9*r] := by
    rw [prefix_four,hzero,h1,h2,h3]
  have hK7 := ten_nine_one_bit_width a K r ha hK4 hr hqp
  refine ⟨by omega,by omega,e,f,g,q,E,F,G,K,r,n,hstep0,hstep1,hstep2,
    hq,hKG,hK7,hr,hn,hwq,hmq,hoq,hqp,htail,hlow,hterminal,?_⟩
  intro hr1
  have hp11 : wordPrefix a 4=[10,9,1,11] := by
    simpa only [hr1] using hqp
  exact actual_ten_nine_one_eleven_growing_history
    ((((t-1)-1)-1)-1) K q (by omega) hq hp11

end Actual196EightFourNineTenBitHistory

#print axioms Actual196EightFourNineTenBitHistory.actual_ten_nine_one_eleven_growing_history
#print axioms Actual196EightFourNineTenBitHistory.actual_eight_four_nine_ten_bit_history
