import Lean
import P196.Actual196OneOneZeroTenFourRefinement
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction
import P196.Actual196CommonSourceHeadEighteenGrowingFrame

/-!
Refine the SAME OneOne predecessor chain at its sixth column.
The two complete earlier records, maps, modes, widths and strict ages remain.
The terminal witness in OverflowTail distinguishes the final source-nine arm.
The direct [11,9,10,9,0,10] branch is outside this refinement.
The six-column tail projection and constructor view carry no new arithmetic
credit; the source-balance and maximal-output lemmas are exact accepted reuse.
-/
namespace CapActualOneOneZeroTenFourTenSixthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TenZeroZeroNineIncomingHistory
open Actual196OneOneZeroTenFourRefinement

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "capOneOneSixthHead%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196CommonSourceHeadEighteenGrowingFrame
    (`Actual196CommonSourceHeadEighteenGrowingFrame ++ n.getId)))

private theorem fixed_overflow_cons
    {v a prev x y : Nat} {p s : List Nat}
    (h : OverflowTail (v::p) (a::s) prev x y) :
    ∃ z, a<19 ∧ z<2 ∧ SevenColumn.carry prev z=y ∧
      v=SevenColumn.lowDigit a x+SevenColumn.lowDigit prev z ∧
      OverflowTail p s a (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,ha,hz,hy,hv,tail⟩

private theorem same_growing_six_tail
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (a b : Nat) (p s : List Nat)
    (ha : Admissible K q) (hK : 6≤K) (hL : 6≤L)
    (hm : DecimalDigits.carry q K=1)
    (hmap : ∀ i, i<L → nextColumns q K i=columnSum d L i)
    (hp : wordPrefix (columnSum d L) 6=a::p)
    (hs : wordPrefix q 6=b::s) :
    OverflowTail p s b (SevenColumn.carry b 0) 1 := by
  have hcols : wordPrefix (nextColumns q K) 6=
      wordPrefix (columnSum d L) 6 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
       columnSum d L 3,columnSum d L 4,columnSum d L 5]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega)]
  have hhead : q 0=b := congrArg (fun xs : List Nat => xs.headD 0) hs
  have hsource : segment q 1 5=s := congrArg List.tail hs
  have htarget : segment (nextColumns q K) 1 5=p :=
    congrArg List.tail (hcols.trans hp)
  have htail := actual_overflowTail q K 1 5 ha (by decide) (by omega) hm
  have hindex : K-1+1=K := by omega
  rw [Nat.sub_self,hindex,hm] at htail
  change OverflowTail (segment (nextColumns q K) 1 5)
    (segment q 1 5) (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  rw [htarget,hsource,hhead] at htail
  exact htail

private theorem one_one_sixth_source
    (Z : Nat)
    (h : OverflowTail [1,0,10,4,10] [0,0,9,14,Z] 10 1 1) :
    ∃ r s, r<2 ∧ s<2 ∧ Z=5+9*r ∧
      SevenColumn.carry Z 1=r ∧ SevenColumn.carry Z s=r := by
  obtain ⟨a,_h0,ha,_hy0,he0,tail0⟩ := fixed_overflow_cons h
  have ha0 : a=0 := by
    unfold SevenColumn.lowDigit at he0
    omega
  rw [ha0] at tail0
  change OverflowTail [0,10,4,10] [0,9,14,Z] 0 0 0 at tail0
  obtain ⟨b,_h1,hb,_hy1,he1,tail1⟩ := fixed_overflow_cons tail0
  have hb0 : b=0 := by
    unfold SevenColumn.lowDigit at he1
    omega
  rw [hb0] at tail1
  change OverflowTail [10,4,10] [9,14,Z] 0 0 0 at tail1
  obtain ⟨c,_h2,hc,_hy2,he2,tail2⟩ := fixed_overflow_cons tail1
  have hc1 : c=1 := by
    unfold SevenColumn.lowDigit at he2
    omega
  rw [hc1] at tail2
  change OverflowTail [4,10] [14,Z] 9 0 1 at tail2
  obtain ⟨d,_h3,hd,hy3,_he3,tail3⟩ := fixed_overflow_cons tail2
  have hd1 : d=1 := by
    unfold SevenColumn.carry at hy3
    omega
  rw [hd1] at tail3
  change OverflowTail [10] [Z] 14 1 1 at tail3
  obtain ⟨r,hZ,hr,hy4,he4,tail4⟩ := fixed_overflow_cons tail3
  have hterminal : ∃ s, s<2 ∧ SevenColumn.carry Z s=r := by
    cases tail4 with
    | nil terminal => exact terminal
  obtain ⟨s,hs,hreverse⟩ := hterminal
  have hshape := growing_source_balance 5 5 1 Z r s
    (by decide) (by decide) (by decide) hZ hr hs hy4 he4 hreverse
  exact ⟨r,s,hr,hs,hshape.1,hshape.2,hreverse⟩

private theorem ten_fourteen_sixth_source
    (p E Z : Nat) (hp : p<2) (hE : E=4 ∨ E=14)
    (h : OverflowTail [0,0,9,14,5+9*p] [10,9,9,E,Z] 9 0 1) :
    E=4 ∧ ∃ r s, r<2 ∧ s<2 ∧ SevenColumn.carry Z s=r ∧
      ((p=0 ∧ Z=1+9*r ∧ SevenColumn.carry Z 0=r) ∨
       (p=1 ∧ Z=9 ∧ r=1 ∧ s=1 ∧ SevenColumn.carry Z 0=0)) := by
  obtain ⟨a,_h0,ha,hy0,_he0,tail0⟩ := fixed_overflow_cons h
  have ha1 : a=1 := by
    unfold SevenColumn.carry at hy0
    omega
  rw [ha1] at tail0
  change OverflowTail [0,9,14,5+9*p] [9,9,E,Z] 10 1 1 at tail0
  obtain ⟨b,_h1,hb,_hy1,he1,tail1⟩ := fixed_overflow_cons tail0
  have hb0 : b=0 := by
    unfold SevenColumn.lowDigit at he1
    omega
  rw [hb0] at tail1
  change OverflowTail [9,14,5+9*p] [9,E,Z] 9 1 0 at tail1
  obtain ⟨c,_h2,hc,hy2,_he2,tail2⟩ := fixed_overflow_cons tail1
  have hc0 : c=0 := by
    unfold SevenColumn.carry at hy2
    omega
  rw [hc0] at tail2
  change OverflowTail [14,5+9*p] [E,Z] 9 1 0 at tail2
  obtain ⟨d,_h3,hd,hy3,_he3,tail3⟩ := fixed_overflow_cons tail2
  have hd0 : d=0 := by
    unfold SevenColumn.carry at hy3
    omega
  rw [hd0] at tail3
  change OverflowTail [5+9*p] [Z] E (SevenColumn.carry E 1) 0 at tail3
  obtain ⟨r,hZ,hr,hy4,he4,tail4⟩ := fixed_overflow_cons tail3
  have hE4 : E=4 := by
    rcases hE with hE4 | hE14
    · exact hE4
    · rw [hE14] at hy4
      unfold SevenColumn.carry at hy4
      omega
  have hterminal : ∃ s, s<2 ∧ SevenColumn.carry Z s=r := by
    cases tail4 with
    | nil terminal => exact terminal
  obtain ⟨s,hs,hreverse⟩ := hterminal
  rw [hE4] at he4 hy4
  change 5+9*p=SevenColumn.lowDigit Z 0+SevenColumn.lowDigit 4 r at he4
  refine ⟨hE4,r,s,hr,hs,hreverse,?_⟩
  have hpcases : p=0 ∨ p=1 := by omega
  rcases hpcases with hp0 | hp1
  · have hem : 4+1=SevenColumn.lowDigit Z 0+
        SevenColumn.lowDigit (4+9*0) r := by
      simpa only [hp0,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using he4
    have hshape := growing_source_balance 4 1 0 Z r s
      (by decide) (by decide) (by decide) hZ hr hs hy4 hem hreverse
    exact Or.inl ⟨hp0,hshape.1,hshape.2⟩
  · have hem : 4+10=SevenColumn.lowDigit Z 0+
        SevenColumn.lowDigit (4+9*0) r := by
      simpa only [hp1,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using he4
    have hmax := (capOneOneSixthHead% growing_top_source_nine)
      4 0 Z r s (by decide) (by decide) (by decide) hZ hr hs hem hreverse
    exact Or.inr ⟨hp1,hmax.2.2.1,hmax.2.1,hmax.2.2.2.1,hmax.2.2.2.2⟩

def TenZeroZeroNineSixthHistory
    (t L p : Nat) (d : Nat → Nat) : Prop :=
  TenZeroZeroNineActualHistory t L 14 d ∧ p<2 ∧ 6≤L ∧
  wordPrefix (columnSum d L) 6=[10,0,0,9,14,5+9*p] ∧ 8≤L ∧
  ∃ e K E, Canonical (orbit 196 (t-1)) e K ∧
    t-1<t ∧ 5≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    (E=4 ∨ E=14) ∧ wordPrefix (columnSum e K) 5=[9,10,9,9,E] ∧
    OverflowTail [0,0,9,14] (segment (columnSum e K) 1 4) 9 0 1 ∧
    E=4 ∧ 7≤K ∧
    ∃ Z r s, Z<19 ∧ r<2 ∧ s<2 ∧
      wordPrefix (columnSum e K) 6=[9,10,9,9,4,Z] ∧
      OverflowTail [0,0,9,14,5+9*p] (segment (columnSum e K) 1 5) 9 0 1 ∧
      SevenColumn.carry Z s=r ∧
      ((p=0 ∧ Z=1+9*r ∧ SevenColumn.carry Z 0=r) ∨
       (p=1 ∧ Z=9 ∧ r=1 ∧ s=1 ∧ SevenColumn.carry Z 0=0))

theorem refine_ten_zero_zero_nine_sixth
    (t L p : Nat) (d : Nat → Nat)
    (old : TenZeroZeroNineActualHistory t L 14 d)
    (hpbit : p<2) (hL : 6≤L)
    (hp : wordPrefix (columnSum d L) 6=[10,0,0,9,14,5+9*p]) :
    TenZeroZeroNineSixthHistory t L p d := by
  obtain ⟨e,K,E,he,hage,hKold,hKL,hw,hmap,ho,hE,hsource,htail⟩ := old.earlier
  let v := columnSum d L
  have hv : Admissible L v := canonical_admissible _ _ _ old.actual
  have hv0 : v 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hv5 : v 5=5+9*p := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hL7 : 7≤L := by
    by_cases hwide : 7≤L
    · exact hwide
    · have hindex : L-1-0=5 := by omega
      have href := hv.2.2.2.1 0 (by omega)
      rw [hindex] at href
      omega
  have hK6 : 6≤K := by omega
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hq0 : q 0=9 := congrArg (fun xs : List Nat => xs.getD 0 0) hsource
  have hq1 : q 1=10 := congrArg (fun xs : List Nat => xs.getD 1 0) hsource
  have hq2 : q 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) hsource
  have hq3 : q 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) hsource
  have hq4 : q 4=E := congrArg (fun xs : List Nat => xs.getD 4 0) hsource
  have hs6 : wordPrefix q 6=[9,10,9,9,E,q 5] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=[9,10,9,9,E,q 5]
    rw [hq0,hq1,hq2,hq3,hq4]
  have ht6 := same_growing_six_tail q K L d 10 9
    [0,0,9,14,5+9*p] [10,9,9,E,q 5] ha hK6 hL ho hmap hp hs6
  change OverflowTail [0,0,9,14,5+9*p] [10,9,9,E,q 5] 9 0 1 at ht6
  obtain ⟨hE4,r,s,hr,hs,hreverse,hcases⟩ :=
    ten_fourteen_sixth_source p E (q 5) hpbit hE ht6
  have hq4four : q 4=4 := by omega
  have hK7 : 7≤K := by
    by_cases hwide : 7≤K
    · exact hwide
    · have hindex : K-1-1=4 := by omega
      have href := ha.2.2.2.1 1 (by omega)
      rw [hindex] at href
      omega
  have hp6 : wordPrefix q 6=[9,10,9,9,4,q 5] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=[9,10,9,9,4,q 5]
    rw [hq0,hq1,hq2,hq3,hq4four]
  have hsegment : segment q 1 5=[10,9,9,E,q 5] := congrArg List.tail hs6
  have hactualtail : OverflowTail [0,0,9,14,5+9*p] (segment q 1 5) 9 0 1 := by
    simpa only [hsegment] using ht6
  have hZ : q 5<19 := by
    have hh := ha.2.2.1 5 (by omega)
    omega
  exact ⟨old,hpbit,hL,hp,by omega,e,K,E,he,hage,hKold,hKL,hw,hmap,ho,hE,
    hsource,htail,hE4,hK7,q 5,r,s,hZ,hr,hs,hp6,hactualtail,hreverse,hcases⟩

def OneOneZeroTenFourTenSixthHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  OneOneZeroTenFourRefinedHistory t L d ∧ 6≤L ∧
  wordPrefix (columnSum d L) 6=[1,1,0,10,4,10] ∧ 9≤L ∧
  ∃ e K D, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    (D=4 ∨ D=14) ∧ wordPrefix (columnSum e K) 5=[10,0,0,9,D] ∧
    OverflowTail [1,0,10,4] (segment (columnSum e K) 1 4) 10 1 1 ∧
    5≤K ∧ D=14 ∧ TenZeroZeroNineActualHistory (t-1) K D e ∧
    ∃ p s, p<2 ∧ s<2 ∧ 6≤K ∧
      wordPrefix (columnSum e K) 6=[10,0,0,9,14,5+9*p] ∧
      OverflowTail [1,0,10,4,10] (segment (columnSum e K) 1 5) 10 1 1 ∧
      SevenColumn.carry (5+9*p) 1=p ∧ SevenColumn.carry (5+9*p) s=p ∧
      TenZeroZeroNineSixthHistory (t-1) K p e

theorem refine_one_one_zero_ten_four_ten_sixth
    (t L : Nat) (d : Nat → Nat)
    (old : OneOneZeroTenFourRefinedHistory t L d) (hL : 6≤L)
    (hp : wordPrefix (columnSum d L) 6=[1,1,0,10,4,10]) :
    OneOneZeroTenFourTenSixthHistory t L d := by
  obtain ⟨e,K,D,he,hage,hKL,hw,hmap,ho,hD,hsource,htail,hKold,hD14,hTen⟩ :=
    old.earlier
  let v := columnSum d L
  have hv : Admissible L v := canonical_admissible _ _ _ old.previous.1
  have hv0 : v 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hv5 : v 5=10 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hL7 : 7≤L := by
    by_cases hwide : 7≤L
    · exact hwide
    · have hindex : L-1-0=5 := by omega
      have href := hv.2.2.2.1 0 (by omega)
      rw [hindex] at href
      omega
  have hK6 : 6≤K := by omega
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hq0 : q 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) hsource
  have hq1 : q 1=0 := congrArg (fun xs : List Nat => xs.getD 1 0) hsource
  have hq2 : q 2=0 := congrArg (fun xs : List Nat => xs.getD 2 0) hsource
  have hq3 : q 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) hsource
  have hq4 : q 4=D := congrArg (fun xs : List Nat => xs.getD 4 0) hsource
  have hq4fourteen : q 4=14 := by omega
  have hs6 : wordPrefix q 6=[10,0,0,9,14,q 5] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=[10,0,0,9,14,q 5]
    rw [hq0,hq1,hq2,hq3,hq4fourteen]
  have ht6 := same_growing_six_tail q K L d 1 10
    [1,0,10,4,10] [0,0,9,14,q 5] ha hK6 hL ho hmap hp hs6
  change OverflowTail [1,0,10,4,10] [0,0,9,14,q 5] 10 1 1 at ht6
  obtain ⟨p,s,hpbit,hs,hshape,hlower,hreverse⟩ := one_one_sixth_source (q 5) ht6
  have hp6 : wordPrefix q 6=[10,0,0,9,14,5+9*p] := by
    rw [hs6,hshape]
  have hsegment : segment q 1 5=[0,0,9,14,q 5] := congrArg List.tail hs6
  have hactualtail : OverflowTail [1,0,10,4,10] (segment q 1 5) 10 1 1 := by
    simpa only [hsegment] using ht6
  have hTen14 : TenZeroZeroNineActualHistory (t-1) K 14 e := by
    simpa only [hD14] using hTen
  have hnew := refine_ten_zero_zero_nine_sixth (t-1) K p e hTen14 hpbit hK6 hp6
  have hK8 : 8≤K := hnew.2.2.2.2.1
  have hlower' : SevenColumn.carry (5+9*p) 1=p := by
    simpa only [hshape] using hlower
  have hreverse' : SevenColumn.carry (5+9*p) s=p := by
    simpa only [hshape] using hreverse
  exact ⟨old,hL,hp,by omega,e,K,D,he,hage,hKL,hw,hmap,ho,hD,hsource,htail,
    hKold,hD14,hTen,p,s,hpbit,hs,hK6,hp6,hactualtail,hlower',hreverse',hnew⟩

end CapActualOneOneZeroTenFourTenSixthHistory

#print axioms CapActualOneOneZeroTenFourTenSixthHistory.refine_ten_zero_zero_nine_sixth
#print axioms CapActualOneOneZeroTenFourTenSixthHistory.refine_one_one_zero_ten_four_ten_sixth
