import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore
import P196.Direct196Nongrowth.IncomingEntryFrontier
import P196.Direct196Overflow.ForwardPrefix

/- SOURCE_ONLY_UNCOMPILED.
The original three-entry first-hit profile excludes a canonical [14,18,18]
row at the SAME clock t-5. Original16 and the SAME r/count/s callback are
retained. This proof uses original canonical-step and profile providers.
No whole count0 or P196 conclusion is asserted. -/
namespace Direct196Nongrowth.ThreeEntryElevenCountZeroEighteenTerminal

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.ProfiledFrontier
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Overflow.ForwardPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000


private structure FlatCell
    (a lo hi loNext hiNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  emitted : out = (a+lo)%10+(a+hiNext)%10

private theorem actual_flat_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (flat : carry q K=0) (map : nextColumns q K j=out) :
    FlatCell (q j) (carry q j) (carry q (K-j))
      (carry q (j+1)) (carry q (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have emitted := folded_emission_no_overflow q K j room
    admissible.2.2.2.1 flat
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts emitted
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,emitted⟩

private structure GrowCell
    (a lo hi delay loNext hiNext delayNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  delayed : delayNext = (a+hiNext)%10
  emitted : out = (a+lo)%10+delay

private theorem actual_grow_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (growing : carry q K=1) (map : nextColumns q K j=out) :
    GrowCell (q j) (carry q j) (carry q (K-j)) (extended q K (K-j))
      (carry q (j+1)) (carry q (K-(j+1)))
      (extended q K (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have delayed := folded_delay_update q K j room admissible.2.2.2.1
  have emitted := folded_emission_overflow q K j room growing
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts delayed
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,delayed,emitted⟩


private theorem high_head_grows
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (high : 10≤q 0) :
    carry q K=1 := by
  have reflected := (folded_carry_transition q K 0 ad.1 ad.2.2.2.1).2
  simp only [Nat.sub_zero] at reflected
  have bound := ad.2.2.1 0 ad.1
  have bit := carry_bounded q K ad.2.2.1 (K-1) (by omega)
  omega

private theorem low_head_flats
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (low : q 0≤8) :
    carry q K=0 := by
  have reflected := (folded_carry_transition q K 0 ad.1 ad.2.2.2.1).2
  simp only [Nat.sub_zero] at reflected
  have bit := carry_bounded q K ad.2.2.1 (K-1) (by omega)
  omega

theorem growing_fourteen_eighteen_eighteen
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 3≤K)
    (head : q 0=14) (second : q 1=18) (third : q 2=18) :
    carry q K=1 ∧ nextColumns q K 0=5 ∧
      nextColumns q K 1=14 ∧ nextColumns q K 2=18 := by
  have growing := high_head_grows q K ad (by omega)
  have zero := actual_grow_cell q K 0 (nextColumns q K 0)
    ad (by omega) growing rfl
  have one := actual_grow_cell q K 1 (nextColumns q K 1)
    ad (by omega) growing rfl
  have two := actual_grow_cell q K 2 (nextColumns q K 2)
    ad (by omega) growing rfl
  rcases zero with ⟨a0,l0,h0,l1,h1,o0,r0,d0,e0⟩
  rcases one with ⟨a1,l1',h1',l2,h2,o1,r1,d1,e1⟩
  rcases two with ⟨a2,l2',h2',l3,h3,o2,r2,d2,e2⟩
  have initial : carry q 0=0 := rfl
  have terminal : extended q K K=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,growing]
  refine ⟨growing,?_⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,
    head,second,third,initial,terminal] at *
  omega

theorem flat_five_fourteen_eighteen
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 3≤K)
    (head : q 0=5) (second : q 1=14) (third : q 2=18) :
    carry q K=0 ∧ nextColumns q K 0=11 ∧
      nextColumns q K 1=9 ∧
      (nextColumns q K 2=17 ∨ nextColumns q K 2=18) := by
  have flat := low_head_flats q K ad (by omega)
  have zero := actual_flat_cell q K 0 (nextColumns q K 0)
    ad (by omega) flat rfl
  have one := actual_flat_cell q K 1 (nextColumns q K 1)
    ad (by omega) flat rfl
  have two := actual_flat_cell q K 2 (nextColumns q K 2)
    ad (by omega) flat rfl
  rcases zero with ⟨a0,l0,h0,l1,h1,o0,r0,e0⟩
  rcases one with ⟨a1,l1',h1',l2,h2,o1,r1,e1⟩
  rcases two with ⟨a2,l2',h2',l3,h3,o2,r2,e2⟩
  have initial : carry q 0=0 := rfl
  refine ⟨flat,?_⟩
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,
    head,second,third,initial] at *
  omega

theorem growing_eleven_nine_high_third
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 3≤K)
    (head : q 0=11) (second : q 1=9) (third : q 2=17 ∨ q 2=18) :
    carry q K=1 ∧ nextColumns q K 0=2 ∧
      nextColumns q K 1=2 ∧
      (nextColumns q K 2=8 ∨ nextColumns q K 2=9) := by
  have growing := high_head_grows q K ad (by omega)
  have zero := actual_grow_cell q K 0 (nextColumns q K 0)
    ad (by omega) growing rfl
  have one := actual_grow_cell q K 1 (nextColumns q K 1)
    ad (by omega) growing rfl
  have two := actual_grow_cell q K 2 (nextColumns q K 2)
    ad (by omega) growing rfl
  rcases zero with ⟨a0,l0,h0,l1,h1,o0,r0,d0,e0⟩
  rcases one with ⟨a1,l1',h1',l2,h2,o1,r1,d1,e1⟩
  rcases two with ⟨a2,l2',h2',l3,h3,o2,r2,d2,e2⟩
  have initial : carry q 0=0 := rfl
  have terminal : extended q K K=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,growing]
  refine ⟨growing,?_⟩
  rcases third with third | third
  · simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,
      head,second,third,initial,terminal] at *
    omega
  · simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,
      head,second,third,initial,terminal] at *
    omega


theorem canonical_three_steps_from_141818
    (s K L : Nat) (z e : Nat → Nat) (room : 3≤K)
    (source : Canonical (orbit 196 s) z K)
    (target : Canonical (orbit 196 (s+3)) e L)
    (head : columnSum z K 0=14) (second : columnSum z K 1=18)
    (third : columnSum z K 2=18) :
    columnSum e L 0=2 ∧ columnSum e L 1=2 ∧
      (columnSum e L 2=8 ∨ columnSum e L 2=9) := by
  obtain ⟨a,J,aCan⟩ := canonical_exists (orbit 196 (s+1))
    (orbit_positive 196 (by decide) (s+1))
  obtain ⟨b,R,bCan⟩ := canonical_exists (orbit 196 ((s+1)+1))
    (orbit_positive 196 (by decide) ((s+1)+1))
  have edgeOne := canonical_step_digits
    (orbit 196 s) (orbit 196 (s+1)) K J z a source aCan rfl
  have edgeTwo := canonical_step_digits
    (orbit 196 (s+1)) (orbit 196 ((s+1)+1)) J R a b aCan bCan rfl
  have lastStep : step (orbit 196 ((s+1)+1))=orbit 196 (s+3) := by
    change orbit 196 (((s+1)+1)+1)=orbit 196 (s+3)
    rw [show ((s+1)+1)+1=s+3 by omega]
  have edgeThree := canonical_step_digits
    (orbit 196 ((s+1)+1)) (orbit 196 (s+3)) R L b e bCan target lastStep
  have first := growing_fourteen_eighteen_eighteen
    (columnSum z K) K (NormalizationBridge.canonical_admissible _ _ _ source)
    room head second third
  have firstWidth : J=K+1 := by
    simpa only [nextWidth,first.1,Nat.one_ne_zero,if_false] using edgeOne.width.symm
  have aHead : columnSum a J 0=5 :=
    (edgeOne.columns 0 (by omega)).symm.trans first.2.1
  have aSecond : columnSum a J 1=14 :=
    (edgeOne.columns 1 (by omega)).symm.trans first.2.2.1
  have aThird : columnSum a J 2=18 :=
    (edgeOne.columns 2 (by omega)).symm.trans first.2.2.2
  have middle := flat_five_fourteen_eighteen
    (columnSum a J) J (NormalizationBridge.canonical_admissible _ _ _ aCan)
    (by omega) aHead aSecond aThird
  have middleWidth : R=J := by
    simpa only [nextWidth,middle.1,if_true] using edgeTwo.width.symm
  have bHead : columnSum b R 0=11 :=
    (edgeTwo.columns 0 (by omega)).symm.trans middle.2.1
  have bSecond : columnSum b R 1=9 :=
    (edgeTwo.columns 1 (by omega)).symm.trans middle.2.2.1
  have bThird : columnSum b R 2=17 ∨ columnSum b R 2=18 := by
    rw [← edgeTwo.columns 2 (by omega)]
    exact middle.2.2.2
  have last := growing_eleven_nine_high_third
    (columnSum b R) R (NormalizationBridge.canonical_admissible _ _ _ bCan)
    (by omega) bHead bSecond bThird
  have lastWidth : L=R+1 := by
    simpa only [nextWidth,last.1,Nat.one_ne_zero,if_false] using edgeThree.width.symm
  refine ⟨(edgeThree.columns 0 (by omega)).symm.trans last.2.1,
    (edgeThree.columns 1 (by omega)).symm.trans last.2.2.1,?_⟩
  rw [← edgeThree.columns 2 (by omega)]
  exact last.2.2.2

theorem three_profile_two_two_no_eight_nine
    (L : Nat) (e : Nat → Nat) (room : 3≤L)
    (ad : Admissible L (columnSum e L))
    (profile : ThreeProfile L e)
    (head : columnSum e L 0=2) (second : columnSum e L 1=2) :
    ¬ (columnSum e L 2=8 ∨ columnSum e L 2=9) := by
  let q := columnSum e L
  have lowOne : carry q 1=0 := by
    change (columnSum e L 0+0)/10=0
    rw [head]
    decide
  have lowTwo : carry q 2=0 := by
    change (columnSum e L 1+carry q 1)/10=0
    rw [second,lowOne]
    decide
  have guardOne := (profile 1 (by omega)).2.1
  change TwoSourceGuard (q 1) (carry q 1) (carry q (L-1-1)) at guardOne
  rw [show L-1-1=L-2 by omega,second,lowOne] at guardOne
  have farTwo : carry q (L-2)=0 := by
    unfold TwoSourceGuard at guardOne
    omega
  intro bad
  rcases bad with eight | nine
  · exact (profile 2 (by omega)).2.2.2.1 eight
  · have guardTwo := (profile 2 (by omega)).2.1
    change TwoSourceGuard (q 2) (carry q 2) (carry q (L-1-2)) at guardTwo
    rw [nine,lowTwo] at guardTwo
    unfold TwoSourceGuard at guardTwo
    have reflected := (folded_carry_transition q L 2 (by omega) ad.2.2.2.1).2
    rw [farTwo,nine] at reflected
    omega


theorem original16_three_entry_no_141818
    (t L : Nat) (d : Nat → Nat)
    (ht : 110≤t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ u,u≤t → ¬Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t+1)))
    (W : Nat) (e g : Nat → Nat)
    (hzero : carry (columnSum d L) L=0)
    (hlow : ∀ i,i<L → columnSum d L i≤9)
    (hg : Canonical (orbit 196 (t-3)) g W)
    (hcarry : carry (columnSum g W) W=1)
    (hlater : ∀ u,t-3<u → u≤t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K=0)
    (hentry : IncomingEntryProfiledRun t L 3 W d e g) :
    IncomingEntryProfiledRun t L 3 W d e g ∧
      (∀ r count : Nat,t-3=r+3*count → count=0 →
        ∀ s : Nat,r=s+2 → ∀ (p : Nat → Nat) (K : Nat),
          Canonical (orbit 196 s) p K →
          columnSum p K 0=14 → columnSum p K 1=18 →
            columnSum p K 2≠18) := by
  refine ⟨hentry,?_⟩
  intro r count clock zero s entryClock p K canonical head second third
  have sameClock : s=t-5 := by omega
  have start := hentry.strong.entry.full.profiled.run.start
  change Canonical (orbit 196 (t-3+1)) e L at start
  have profile := hentry.strong.entry.full.profiled.three rfl
  have startClock : t-3+1=s+3 := by omega
  have room := (late_prefix_mem s K p canonical (show 100≤s by omega)).1
  have result := canonical_three_steps_from_141818 s K L p e room canonical
    (by simpa only [startClock] using start) head second third
  have eRoom := (late_prefix_mem (t-3+1) L e start
    (show 100≤t-3+1 by omega)).1
  exact three_profile_two_two_no_eight_nine L e eRoom
    (NormalizationBridge.canonical_admissible _ _ _ start)
    profile result.1 result.2.1 result.2.2


#print axioms growing_fourteen_eighteen_eighteen
#print axioms flat_five_fourteen_eighteen
#print axioms growing_eleven_nine_high_third
#print axioms canonical_three_steps_from_141818
#print axioms three_profile_two_two_no_eight_nine
#print axioms original16_three_entry_no_141818

end Direct196Nongrowth.ThreeEntryElevenCountZeroEighteenTerminal
