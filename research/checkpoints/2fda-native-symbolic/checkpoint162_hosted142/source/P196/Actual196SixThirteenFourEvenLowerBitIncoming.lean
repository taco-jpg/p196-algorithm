import Lean
import P196.Actual196TwelveTwelveUpperFifthSixthObstruction
import P196.Actual196SixThirteenNineSevenSelectedSeventh
import P196.Actual196TwelveThreeLowFifthObstruction

/-!
Actual two-step attachment of the upper-bit obstruction.
The original word and both canonical predecessor words remain fixed throughout.
Existing prefix and tail transport are reused with zero framework credit.
-/
namespace Actual196SixThirteenFourEvenLowerBitIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveLowFifthRestriction
open Actual196TwelveThreeLowFifthObstruction
open Actual196TwelveTwelveUpperFifthSixthObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "fourEvenSelected%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SixThirteenNineSevenSelectedSeventh
    (`Actual196SixThirteenNineSevenSelectedSeventh ++ n.getId)))

private theorem prefix_six (q : Nat → Nat) :
    wordPrefix q 6=[q 0,q 1,q 2,q 3,q 4,q 5] := by
  rfl

private theorem image_six (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 6≤L)
    (hcols : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
  rw [prefix_six,prefix_six,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega),
    hcols 5 (by omega)]

private theorem four_even_nongrowing_tail
    (b C : Nat) (hb : b<2) (s : List Nat)
    (h : NoOverflow [4,2+4*b,C] s 1 1) :
    ∃ Z, s=[11,10+2*b,Z] := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=11 ∧ z=1 ∧ SevenColumn.carry A 1=1 := by
    simpa using nongrowing_inverse_unique 4 A 1 1 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=10+2*b ∧ w=1 ∧ SevenColumn.carry B 1=1 := by
    have hb01 : b=0 ∨ b=1 := by omega
    rcases hb01 with rfl|rfl
    · simpa using nongrowing_inverse_unique 2 B 1 1 w
        (by decide) (by decide) (by decide) hB (by decide) hw hy1 he1
    · simpa using nongrowing_inverse_unique 6 B 1 1 w
        (by decide) (by decide) (by decide) hB (by decide) hw hy1 he1
  obtain ⟨Z,_v,s3,hs2,_hZ,_hv,_hy2,_he2,tail2⟩ := nongrowing_uncons tail1
  have hs3 : s3=[] := by cases tail2 <;> rfl
  refine ⟨Z,?_⟩
  rw [hs0,hs1,hs2,hs3,h0.1,h1.1]

private theorem three_six_growing_six_tail
    (b K : Nat) (q : Nat → Nat) (ha : Admissible K q)
    (hK : 6≤K) (ho : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 6=[3,6,9,13,11,10+2*b]) :
    OverflowTail [6,9,13,11,10+2*b] (segment q 1 5) 12 1 1 := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (nextColumns q K) 4=[3,6,9,13] at hp4
  have hzero := (growing_four_frame 3 6 9 13 (by decide) (by decide)
    q K ha (by omega) ho hp4).1
  have htail := actual_overflowTail q K 1 5 ha (by decide) hK ho
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 5) (segment q 1 5)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 5=[6,9,13,11,10+2*b] at hrest
  have hlow : SevenColumn.carry 12 0=1 := by decide
  rw [hrest,hzero,hlow] at htail
  exact htail

private theorem three_six_eleven_even_source
    (b : Nat) (hb : b<2) (s : List Nat)
    (h : OverflowTail [6,9,13,11,10+2*b] s 12 1 1) :
    ∃ a u v g n, a<2 ∧ u<2 ∧ v<2 ∧ g<2 ∧ n<2 ∧
      s=[3+9*a,6+9*u,7+9*v,4+9*g,6+2*b+9*n] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,u,s2,hs1,hB,hu,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hfirst := growing_source_balance 3 3 1 A a u
    (by decide) (by decide) (by decide) hA ha hu hy0 he0 hy1
  rw [hfirst.2,hfirst.1] at he1
  rw [hfirst.1] at hy1
  rw [hfirst.2] at tail1
  obtain ⟨C,v,s3,hs2,hC,hv,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hsecond := growing_source_balance 3 6 a B u v
    (by decide) (by decide) ha hB hu hv hy1 he1 hy2
  rw [hsecond.2,hsecond.1] at he2
  rw [hsecond.1] at hy2
  rw [hsecond.2] at tail2
  obtain ⟨D,g,s4,hs3,hD,hg,hy3,he3,tail3⟩ := overflow_uncons tail2
  have hthird := growing_source_balance 6 7 u C v g
    (by decide) (by decide) hu hC hv hg hy2 he2 hy3
  rw [hthird.2,hthird.1] at he3
  rw [hthird.1] at hy3
  rw [hthird.2] at tail3
  obtain ⟨E,n,s5,hs4,hE,hn,hy4,he4,tail4⟩ := overflow_uncons tail3
  have hfourth := growing_source_balance 7 4 v D g n
    (by decide) (by decide) hv hD hg hn hy3 he3 hy4
  rw [hfourth.2,hfourth.1] at he4
  rw [hfourth.1] at hy4
  have he4' : 4+(6+2*b)=
      SevenColumn.lowDigit E g+SevenColumn.lowDigit (4+9*g) n := by omega
  have hs5 : s5=[] := by cases tail4 <;> rfl
  have hterminal : ∃ z, z<2 ∧ SevenColumn.carry E z=n := by
    cases tail4 with
    | nil hterm => exact hterm
  obtain ⟨z,hz,hy5⟩ := hterminal
  have hlast := growing_source_balance 4 (6+2*b) g E n z
    (by omega) (by omega) hg hE hn hz hy4 he4' hy5
  refine ⟨a,u,v,g,n,ha,hu,hv,hg,hn,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hfirst.1,hsecond.1,
    hthird.1,hfourth.1,hlast.1]

private theorem actual_three_six_eleven_even_incoming
    (t L b : Nat) (d : Nat → Nat) (hL : 8≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[3,6,9,13,11,10+2*b]) :
    ∃ e K g n, Canonical (orbit 196 (t-1)) e K ∧
      K+1=L ∧ 7≤K ∧ nextWidth (columnSum e K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧ g<2 ∧ n<2 ∧
      wordPrefix (columnSum e K) 6=[12,12,15,7,4+9*g,6+2*b+9*n] ∧
      t-1<t := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (columnSum d L) 4=[3,6,9,13] at hp4
  obtain ⟨e,K,he,_hK,hKL,hw,hcols,hgrow,hage⟩ :=
    (fourEvenSelected% actual_three_six_growing_predecessor)
      t L d (by omega) hd hp4
  let q := columnSum e K
  have hqa : Admissible K q := canonical_admissible _ _ _ he
  have hK : 7≤K := by omega
  have hip := (image_six q K L d (by omega) hcols).trans hp
  have htail := three_six_growing_six_tail b K q hqa (by omega) hgrow hip
  obtain ⟨a,u,v,g,n,ha,hu,hv,hg,hn,htailp⟩ :=
    three_six_eleven_even_source b hb (segment q 1 5) htail
  have hhead := (growing_four_frame 3 6 9 13 (by decide) (by decide)
    q K hqa (by omega) hgrow
    (by
      have hh := congrArg (fun xs : List Nat => xs.take 4) hip
      exact hh)).1
  have hprefix : wordPrefix q 6=
      [12,3+9*a,6+9*u,7+9*v,4+9*g,6+2*b+9*n] := by
    change q 0::segment q 1 5=_
    rw [hhead,htailp]
  have hfive := congrArg (fun xs : List Nat => xs.take 5) hprefix
  change wordPrefix q 5=[12,3+9*a,6+9*u,7+9*v,4+9*g] at hfive
  have ha1 : a=1 := by
    by_cases ha0 : a=0
    · have hpzero : wordPrefix q 5=[12,3,6+9*u,7+9*v,4+9*g] := by
        simpa only [ha0,Nat.mul_zero,Nat.add_zero] using hfive
      exact False.elim (actual_twelve_three_low_fifth_impossible
        (t-1) K u v (4+9*g) e (by omega) hu hv
        (by omega) (by omega) he hpzero)
    · omega
  have hp12 : wordPrefix q 5=[12,12,6+9*u,7+9*v,4+9*g] := by
    simpa only [ha1,Nat.mul_one] using hfive
  have hcases := actual_twelve_twelve_low_fifth_restriction
    (t-1) K u v (4+9*g) e (by omega) hu hv
    (by omega) (by omega) he hp12
  have huv : u=1 ∧ v=0 := by
    rcases hcases with ⟨hu0,hv1,hglarge⟩ | ⟨hu1,hv0,_hgsmall⟩
    · have hg1 : g=1 := by omega
      have hpupper : wordPrefix q 6=[12,12,6,16,13,6+2*b+9*n] := by
        simpa only [ha1,hu0,hv1,hg1,Nat.mul_zero,Nat.mul_one,
          Nat.add_zero] using hprefix
      exact False.elim (actual_twelve_twelve_upper_fifth_sixth_impossible
        (t-1) K (6+2*b+9*n) e hK (by omega) (by omega) he hpupper)
    · exact ⟨hu1,hv0⟩
  refine ⟨e,K,g,n,he,hKL,hK,hw,hcols,hgrow,hg,hn,?_,hage⟩
  simpa only [ha1,huv.1,huv.2,Nat.mul_zero,Nat.mul_one,
    Nat.add_zero] using hprefix

def FourFifthEvenLowerBitActualHistory
    (t L b : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 9≤L ∧ b<2 ∧
  wordPrefix (columnSum d L) 6=[6,13,9,7,4,2+4*b] ∧
  ∃ u K e J g n,
    Canonical (orbit 196 (t-1)) u K ∧
    Canonical (orbit 196 ((t-1)-1)) e J ∧
    K=L ∧ J+1=K ∧ 8≤J ∧
    nextWidth (columnSum u K) K=L ∧
    nextWidth (columnSum e J) J=K ∧
    (∀ j, j<L → nextColumns (columnSum u K) K j=columnSum d L j) ∧
    (∀ j, j<K → nextColumns (columnSum e J) J j=columnSum u K j) ∧
    DecimalDigits.carry (columnSum u K) K=0 ∧
    DecimalDigits.carry (columnSum e J) J=1 ∧ g<2 ∧ n<2 ∧
    wordPrefix (columnSum u K) 6=[3,6,9,13,11,10+2*b] ∧
    wordPrefix (columnSum e J) 6=[12,12,15,7,4+9*g,6+2*b+9*n] ∧
    t-1<t ∧ (t-1)-1<t-1

theorem actual_six_thirteen_four_even_lower_bit_incoming
    (t L b : Nat) (d : Nat → Nat) (hL : 9≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[6,13,9,7,4,2+4*b]) :
    FourFifthEvenLowerBitActualHistory t L b d := by
  have hp7 := congrArg (fun xs : List Nat => xs++[columnSum d L 6]) hp
  change wordPrefix (columnSum d L) 7=
    [6,13,9,7,4,2+4*b,columnSum d L 6] at hp7
  obtain ⟨u,K,hu,hKL,hng,hcols,hno,hprefix4,hage⟩ :=
    (fourEvenSelected% actual_low_fifth_nongrowing_seven)
      t L 4 (2+4*b) (columnSum d L 6) d
      (by omega) (by decide) hd hp7
  let q := columnSum u K
  obtain ⟨rest,hs,htail⟩ :=
    (fourEvenSelected% selected_nongrowing_tail)
      q [4,2+4*b,columnSum d L 6] hno hprefix4
  obtain ⟨_Z,hrest⟩ := four_even_nongrowing_tail
    b (columnSum d L 6) hb rest htail
  rw [hrest] at hs
  have hp6 := congrArg (fun xs : List Nat => xs.take 6) hs
  change wordPrefix (columnSum u K) 6=[3,6,9,13,11,10+2*b] at hp6
  obtain ⟨e,J,g,n,he,hJK,_hJ,hw2,hcols2,hgrow,hg,hn,heprefix,hage2⟩ :=
    actual_three_six_eleven_even_incoming (t-1) K b u
      (by omega) hb hu hp6
  have hw1 : nextWidth (columnSum u K) K=L := by
    simpa [nextWidth,hng] using hKL
  exact ⟨hd,hL,hb,hp,u,K,e,J,g,n,hu,he,hKL,hJK,
    (by omega),hw1,hw2,hcols,hcols2,hng,hgrow,hg,hn,hp6,heprefix,hage,hage2⟩

end Actual196SixThirteenFourEvenLowerBitIncoming

#print axioms Actual196SixThirteenFourEvenLowerBitIncoming.actual_six_thirteen_four_even_lower_bit_incoming
