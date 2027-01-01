import P196.Actual196HighFourthEighteenGenuineEarlier
import P196.Actual196TwelveGrowingAncestryObstructions
import P196.Actual196BSecondNongrowingRootOneLowReturnObstruction

namespace Actual196HighFourthEighteenGenuineTwelveSixThirteen

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196HighFourthEighteenGenuineEarlier
open Actual196TwelveGrowingAncestryObstructions

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem growing_three_nine_ten_four_front
    (v s : List Nat)
    (h : OverflowTail (9::10::4::v) s 12 1 1) :
    ∃ a b c tail, a<2 ∧ b<2 ∧ c<2 ∧ c≤b ∧
      s=(6+9*a)::(4+9*b)::(9*c)::tail ∧
      OverflowTail v tail (9*c) c c := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 3 6 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [h0.2] at he1 tail1
  rw [h0.1] at hy1 he1
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  have h1 := growing_source_balance 6 4 a B b c
    (by decide) (by decide) ha hB hb hc hy1 he1 hy2
  rw [h1.2] at he2 tail2
  rw [h1.1] at hy2 he2
  obtain ⟨w,hw,hreverse⟩ := tail2.outer_carry
  have h2 := growing_zero_balance 4 b C c w hb hC hc hw hy2 he2 hreverse
  have hCeq : C=9*c := by simpa using h2.1
  have hcb : c≤b := by
    have hh := h2.2
    rw [hCeq] at hh
    simp only [SevenColumn.carry] at hh
    omega
  rw [h2.2,hCeq] at tail2
  rw [hs1,hs2,h0.1,h1.1,hCeq] at hs0
  exact ⟨a,b,c,s3,ha,hb,hc,hcb,hs0,tail2⟩

private theorem growing_three_nine_ten_four_width
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 5≤K)
    (ho : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 4=[3,9,10,4]) : 6≤K := by
  obtain ⟨_hhead,htail⟩ := growing_four_frame 3 9 10 4
    (by decide) (by decide) q K ha (by omega) ho hp
  obtain ⟨a,b,c,tail,ha2,_hb2,hc2,_hcb,hs,ht⟩ :=
    growing_three_nine_ten_four_front [] _ htail
  have hnil : tail=[] := by cases ht <;> rfl
  rw [hnil] at hs
  have hq1 : q 1=6+9*a :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hs
  have hq3 : q 3=9*c :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hs
  by_cases hK5 : K=5
  · have hsym := ha.2.2.2.1 1 (by omega)
    rw [hK5] at hsym
    change q 1=q 3 at hsym
    omega
  · omega

private theorem growing_three_nine_ten_four_six_source
    (p r : Nat) (hp : p<2) (hr : r<2) (s : List Nat)
    (h : OverflowTail [9,10,4,1+2*p,2+5*p+2*r] s 12 1 1) :
    ∃ a b c u v, a<2 ∧ b<2 ∧ c<2 ∧ u<2 ∧ v<2 ∧ c≤b ∧ c≤u ∧
      s=[6+9*a,4+9*b,9*c,1+2*p+9*u,1+3*p+2*r+9*v] := by
  obtain ⟨a,b,c,s3,ha,hb,hc,hcb,hs,tail2⟩ :=
    growing_three_nine_ten_four_front [1+2*p,2+5*p+2*r] s h
  obtain ⟨D,u,s4,hs3,hD,hu,hy3,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨E,v,s5,hs4,hE,hv,hy4,he4,tail4⟩ := overflow_uncons tail3
  have hcu : c≤u := by
    simp only [SevenColumn.carry] at hy3
    omega
  have h3 := growing_source_balance 0 (1+2*p) c D u v
    (by omega) (by omega) hc hD hu hv
    (by simpa only [Nat.zero_add] using hy3)
    (by simpa only [Nat.zero_add] using he3) hy4
  rw [h3.2] at he4 tail4
  rw [h3.1] at hy4 he4
  obtain ⟨w,hw,hreverse⟩ := tail4.outer_carry
  have he4' : (1+2*p)+(1+3*p+2*r)=
      SevenColumn.lowDigit E u+SevenColumn.lowDigit (1+2*p+9*u) v := by
    omega
  have h4 := growing_source_balance (1+2*p) (1+3*p+2*r) u E v w
    (by omega) (by omega) hu hE hv hw hy4 he4' hreverse
  have hnil : s5=[] := by cases tail4 <;> rfl
  rw [hs3,hs4,hnil,h3.1,h4.1] at hs
  exact ⟨a,b,c,u,v,ha,hb,hc,hu,hv,hcb,hcu,hs⟩

private theorem growing_three_nine_ten_four_six_prefix
    (q : Nat → Nat) (K p r : Nat)
    (ha : Admissible K q) (hK : 5≤K) (hp : p<2) (hr : r<2)
    (ho : DecimalDigits.carry q K=1)
    (hip : wordPrefix (nextColumns q K) 6=
      [3,9,10,4,1+2*p,2+5*p+2*r]) :
    6≤K ∧ ∃ a b c u v, a<2 ∧ b<2 ∧ c<2 ∧ u<2 ∧ v<2 ∧ c≤b ∧ c≤u ∧
      wordPrefix q 6=
        [12,6+9*a,4+9*b,9*c,1+2*p+9*u,1+3*p+2*r+9*v] := by
  have hip4 : wordPrefix (nextColumns q K) 4=[3,9,10,4] := by
    exact congrArg (fun xs : List Nat => xs.take 4) hip
  have hK6 := growing_three_nine_ten_four_width q K ha hK ho hip4
  have hhead : q 0=12 :=
    (growing_four_frame 3 9 10 4
      (by decide) (by decide) q K ha (by omega) ho hip4).1
  have htail := actual_overflowTail q K 1 5 ha (by decide) (by omega) ho
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 5) (segment q 1 5)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hip
  change segment (nextColumns q K) 1 5=[9,10,4,1+2*p,2+5*p+2*r] at hrest
  rw [hrest,hhead] at htail
  change OverflowTail [9,10,4,1+2*p,2+5*p+2*r] (segment q 1 5) 12 1 1 at htail
  obtain ⟨a,b,c,u,v,ha2,hb2,hc2,hu2,hv2,hcb,hcu,hs⟩ :=
    growing_three_nine_ten_four_six_source p r hp hr _ htail
  have hq : wordPrefix q 6=
      [12,6+9*a,4+9*b,9*c,1+2*p+9*u,1+3*p+2*r+9*v] := by
    change q 0::segment q 1 5=_
    rw [hhead,hs]
  exact ⟨hK6,a,b,c,u,v,ha2,hb2,hc2,hu2,hv2,hcb,hcu,hq⟩

private theorem same_actual_three_nine_ten_four_growing_prefix
    (t K p r : Nat) (q : Nat → Nat) (hK : 5≤K)
    (hp : p<2) (hr : r<2) (hq : Canonical (orbit 196 t) q K)
    (ho : DecimalDigits.carry (columnSum q K) K=1)
    (hip : wordPrefix (nextColumns (columnSum q K) K) 6=
      [3,9,10,4,1+2*p,2+5*p+2*r]) :
    6≤K ∧ ∃ c u v, c<2 ∧ u<2 ∧ v<2 ∧ c≤u ∧
      wordPrefix (columnSum q K) 6=
        [12,6,13,9*c,1+2*p+9*u,1+3*p+2*r+9*v] := by
  have ha := canonical_admissible _ _ _ hq
  obtain ⟨hK6,a,b,c,u,v,ha2,hb2,hc2,hu2,hv2,hcb,hcu,hprefix⟩ :=
    growing_three_nine_ten_four_six_prefix (columnSum q K) K p r
      ha hK hp hr ho hip
  have hfour : wordPrefix (columnSum q K) 4=[12,6+9*a,4+9*b,9*c] := by
    exact congrArg (fun xs : List Nat => xs.take 4) hprefix
  have hab : a=0 ∧ b=1 := by
    have habits : a=0 ∨ a=1 := by omega
    have hbbits : b=0 ∨ b=1 := by omega
    rcases hbbits with hb0 | hb1
    · have hc0 : c=0 := by omega
      rcases habits with ha0 | ha1
      · have hbad : wordPrefix (columnSum q K) 4=[12,6,4,0] := by
          simpa [ha0,hb0,hc0] using hfour
        exact False.elim (actual_twelve_six_four_zero_impossible
          t K q (by omega) hq hbad)
      · have hbad : wordPrefix (columnSum q K) 4=[12,15,4,0] := by
          simpa [ha1,hb0,hc0] using hfour
        exact False.elim (actual_twelve_fifteen_four_zero_impossible
          t K q (by omega) hq hbad)
    · rcases habits with ha0 | ha1
      · exact ⟨ha0,hb1⟩
      · have hbad : wordPrefix (columnSum q K) 4=[12,15,13,9*c] := by
          simpa [ha1,hb1] using hfour
        exact False.elim (actual_twelve_fifteen_thirteen_impossible
          t K (9*c) q (by omega) hq hbad)
  refine ⟨hK6,c,u,v,hc2,hu2,hv2,hcu,?_⟩
  simpa [hab.1,hab.2] using hprefix

theorem actual_fourteen_eighteen_genuine_twelve_six_thirteen_predecessor
    (t L p r : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hpbit : p<2) (hrbit : r<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[14,18,0,18,4+9*p,8+9*r]) :
    3≤t ∧ ∃ (e f q : Nat → Nat) (K c u v : Nat),
      Canonical (orbit 196 (t-1)) e L ∧
      Canonical (orbit 196 ((t-1)-1)) f L ∧
      Canonical (orbit 196 (((t-1)-1)-1)) q K ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      nextWidth (columnSum f L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum f L) L j=columnSum e L j) ∧
      DecimalDigits.carry (columnSum f L) L=0 ∧
      K+1=L ∧ nextWidth (columnSum q K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum q K) K j=columnSum f L j) ∧
      DecimalDigits.carry (columnSum q K) K=1 ∧
      wordPrefix (columnSum e L) 6=[7,9,0,9,2+4*p,4+10*p+4*r] ∧
      wordPrefix (columnSum f L) 6=[3,9,10,4,1+2*p,2+5*p+2*r] ∧
      6≤K ∧ c<2 ∧ u<2 ∧ v<2 ∧ c≤u ∧
      wordPrefix (columnSum q K) 6=
        [12,6,13,9*c,1+2*p+9*u,1+3*p+2*r+9*v] := by
  obtain ⟨ht,e,f,q,K,he,hf,hq,hwe,hme,hne,hwf,hmf,hnf,hKL,hwq,hmq,hg,hep,hfp⟩ :=
    actual_fourteen_eighteen_genuine_three_predecessors
      t L p r d hL hpbit hrbit hd hp
  have hip := (upperThirdPrior% image_six) (columnSum q K) K L f hL hmq
  rw [hfp] at hip
  obtain ⟨hK6,c,u,v,hc,hu,hv,hcu,hqp⟩ :=
    same_actual_three_nine_ten_four_growing_prefix (((t-1)-1)-1) K p r q
      (by omega) hpbit hrbit hq hg hip
  exact ⟨ht,e,f,q,K,c,u,v,he,hf,hq,hwe,hme,hne,hwf,hmf,hnf,hKL,hwq,hmq,hg,
    hep,hfp,hK6,hc,hu,hv,hcu,hqp⟩

end Actual196HighFourthEighteenGenuineTwelveSixThirteen

#print axioms Actual196HighFourthEighteenGenuineTwelveSixThirteen.actual_fourteen_eighteen_genuine_twelve_six_thirteen_predecessor
