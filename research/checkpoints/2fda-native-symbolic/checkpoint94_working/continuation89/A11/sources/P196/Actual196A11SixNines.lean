import P196.Actual196A11SixNinesFinite
import P196.Actual196AZeroTagTwoFourteenActual
import P196.Actual196AZeroTenClockGapBound

/-! Six coefficient nines on one actual row cannot be followed by9 or11.
All ten-row and deeper histories retain their original canonical witnesses.
The imported prefix certificates are unchanged; only the new tail is used. -/

namespace Actual196A11SixNines

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open Actual196AZeroEarlierInverse Actual196AZeroTagTwoPredecessor
open Actual196AZeroTagTwoEarlierGrowth Actual196FourteenBackwardSelector
open Actual196ThreeElevenPredecessor
open Actual196AZeroTagTwoFourteenClock Actual196AZeroTagTwoFourteenPhysical

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Actual196AZeroTagTwoFourteenActual

private theorem physical_no_seventh (j : Nat) (hj : j≤5)
    (r : Spec) (rs : List Spec) (q : Row) (qs : List Row)
    (out : Nat → Nat) (hs : Actual196AZeroTagTwoFourteenClock.spec j=r::rs)
    (hchain : PhysicalChain (r::rs) (q::qs) out)
    (hinit : physicalCells (r::rs) (q::qs) 1 =
      Actual196AZeroTagTwoFourteenClock.initial j)
    (hwidth : ∀ a, a∈q::qs → 8≤a.width)
    (hnines : ∀ i, 1≤i → i<7 → out i=9)
    (hreturn : out 7=9 ∨ out 7=11) : False := by
  let f := fun n => physicalCells (r::rs) (q::qs) (n+1)
  have hstep (i : Nat) (hi : 0<i) (hi7 : i≤7) :=
    physical_next r rs q qs out i hchain hi
      (fun a ha => by have hw := hwidth a ha; omega)
  apply Actual196A11SixNinesFinite.Deep.no_six_nines_nine_or_eleven j hj f
  · exact hinit
  · intro n hn
    rw [hs]
    have hp := hstep (n+1) (by omega) (by omega)
    simpa only [f,hnines (n+1) (by omega) (by omega)] using hp
  · rw [hs]
    have hp := hstep 7 (by decide) (by decide)
    rcases hreturn with h9 | h11
    · left
      simpa only [f,Nat.reduceAdd,h9] using hp
    · right
      simpa only [f,Nat.reduceAdd,h11] using hp

private theorem case_0 (L : Nat)
    (p v1 v2 v3 v4 u w z y x r14 r13 r12 r11 r10 : Nat → Nat)
    (hL : 13≤L)
    (hb : Actual196AZeroTaggedClock.NineRows 2 L p v1 v2 v3 v4 u w z y x)
    (hx : x 2=2)
    (ha_r14 : Admissible (L-5) r14)
    (hc_r14 : carry r14 (L-5)=1)
    (hp_r14 : r14 0=12)
    (hl_r14 : ∀ i, i<L-4 → nextColumns r14 (L-5) i=r13 i)
    (ha_r13 : Admissible (L-4) r13)
    (hc_r13 : carry r13 (L-4)=0)
    (hp_r13 : r13 0=3 ∧ r13 1=11)
    (hl_r13 : ∀ i, i<L-4 → nextColumns r13 (L-4) i=r12 i)
    (ha_r12 : Admissible (L-4) r12)
    (hc_r12 : carry r12 (L-4)=0)
    (hp_r12 : r12 0=7 ∧ r12 1=3)
    (hl_r12 : ∀ i, i<L-4 → nextColumns r12 (L-4) i=r11 i)
    (ha_r11 : Admissible (L-4) r11)
    (hc_r11 : carry r11 (L-4)=1)
    (hp_r11 : r11 0=14 ∧ r11 1=7 ∧ r11 2=3)
    (hl_r11 : ∀ i, i<L-3 → nextColumns r11 (L-4) i=r10 i)
    (ha_r10 : Admissible (L-3) r10)
    (hc_r10 : carry r10 (L-3)=0)
    (hp_r10 : r10 0=5 ∧ r10 1=12 ∧ r10 2=10)
    (hl_r10 : ∀ i, i<L-3 → nextColumns r10 (L-3) i=x i)
    (hnines : ∀ i, 1≤i → i<7 → p i=9) (hreturn : p 7=9 ∨ p 7=11) : False := by
  let qs : List Row :=
    ⟨L-5,r14⟩::⟨L-4,r13⟩::⟨L-4,r12⟩::⟨L-4,r11⟩::⟨L-3,r10⟩::tailRows_api L v1 v2 v3 v4 u w z y x
  have ht := tail_chain_api L 2 p v1 v2 v3 v4 u w z y x hb hx
  have hchain : PhysicalChain (Actual196AZeroTagTwoFourteenClock.spec 0) qs p := by
    refine ⟨fit_one_api (L-5) 1 12 r14 ha_r14
      (Or.inr rfl) hc_r14 hp_r14,?_,?_⟩
    · intro i hi
      exact hl_r14 i (by omega)
    refine ⟨fit_two_api (L-4) 0 3 11 r13 ha_r13
      (Or.inl rfl) hc_r13 hp_r13.1 hp_r13.2,?_,?_⟩
    · intro i hi
      exact hl_r13 i (by omega)
    refine ⟨fit_two_api (L-4) 0 7 3 r12 ha_r12
      (Or.inl rfl) hc_r12 hp_r12.1 hp_r12.2,?_,?_⟩
    · intro i hi
      exact hl_r12 i (by omega)
    refine ⟨fit_three_api (L-4) 1 14 7 3 r11 ha_r11
      (Or.inr rfl) hc_r11 hp_r11.1 hp_r11.2.1 hp_r11.2.2,?_,?_⟩
    · intro i hi
      exact hl_r11 i (by omega)
    refine ⟨fit_three_api (L-3) 0 5 12 10 r10 ha_r10
      (Or.inl rfl) hc_r10 hp_r10.1 hp_r10.2.1 hp_r10.2.2,?_,?_⟩
    · intro i hi
      exact hl_r10 i (by omega)
    exact ht
  have hx0 : x 0=11 := hb.upper.px.1
  have hy0 : y 0=2 := hb.upper.py.1
  have hz0 : z 0=4 := hb.upper.pz.1
  have hinit : physicalCells (Actual196AZeroTagTwoFourteenClock.spec 0) qs 1 =
      Actual196AZeroTagTwoFourteenClock.initial 0 := by
    rw [physical_initials_api _ _ _ hchain]
    change [initialCell 1 (r14 0) (r13 0),
      initialCell 0 (r13 0) (r12 0),
      initialCell 0 (r12 0) (r11 0),
      initialCell 1 (r11 0) (r10 0),
      initialCell 0 (r10 0) (x 0),
      initialCell 1 (x 0) (y 0),
      initialCell 0 (y 0) (z 0),
      initialCell 0 (z 0) (w 0),
      initialCell 1 (w 0) (u 0),
      initialCell 1 (u 0) (v4 0),
      initialCell 0 (v4 0) (v3 0),
      initialCell 0 (v3 0) (v2 0),
      initialCell 0 (v2 0) (v1 0),
      initialCell 0 (v1 0) (p 0)] =
      Actual196AZeroTagTwoFourteenClock.initial 0
    rw [hp_r14,hp_r13.1,hp_r12.1,hp_r11.1,hp_r10.1,hx0,hy0,hz0,hb.base.hw,hb.base.hu,hb.base.h4,hb.base.h3,hb.base.h2,hb.base.h1,hb.base.hp]
    rfl
  refine physical_no_seventh 0 (by decide) _ _ _ _ p rfl hchain hinit ?_ hnines hreturn
  intro a ha
  change a∈[⟨L-5,r14⟩,⟨L-4,r13⟩,⟨L-4,r12⟩,⟨L-4,r11⟩,⟨L-3,r10⟩,⟨L-3,x⟩,⟨L-2,y⟩,⟨L-2,z⟩,⟨L-2,w⟩,⟨L-1,u⟩,⟨L,v4⟩,⟨L,v3⟩,⟨L,v2⟩,⟨L,v1⟩] at ha
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

private theorem case_1 (L : Nat)
    (p v1 v2 v3 v4 u w z y x r13 r12 r11 r10 : Nat → Nat)
    (hL : 13≤L)
    (hb : Actual196AZeroTaggedClock.NineRows 2 L p v1 v2 v3 v4 u w z y x)
    (hx : x 2=2)
    (ha_r13 : Admissible (L-5) r13)
    (hc_r13 : carry r13 (L-5)=1)
    (hp_r13 : r13 0=16 ∧ r13 1=10)
    (hl_r13 : ∀ i, i<L-4 → nextColumns r13 (L-5) i=r12 i)
    (ha_r12 : Admissible (L-4) r12)
    (hc_r12 : carry r12 (L-4)=0)
    (hp_r12 : r12 0=7 ∧ r12 1=8)
    (hl_r12 : ∀ i, i<L-4 → nextColumns r12 (L-4) i=r11 i)
    (ha_r11 : Admissible (L-4) r11)
    (hc_r11 : carry r11 (L-4)=1)
    (hp_r11 : r11 0=14 ∧ r11 1=16 ∧ r11 2=3)
    (hl_r11 : ∀ i, i<L-3 → nextColumns r11 (L-4) i=r10 i)
    (ha_r10 : Admissible (L-3) r10)
    (hc_r10 : carry r10 (L-3)=0)
    (hp_r10 : r10 0=5 ∧ r10 1=12 ∧ r10 2=10)
    (hl_r10 : ∀ i, i<L-3 → nextColumns r10 (L-3) i=x i)
    (hnines : ∀ i, 1≤i → i<7 → p i=9) (hreturn : p 7=9 ∨ p 7=11) : False := by
  let qs : List Row :=
    ⟨L-5,r13⟩::⟨L-4,r12⟩::⟨L-4,r11⟩::⟨L-3,r10⟩::tailRows_api L v1 v2 v3 v4 u w z y x
  have ht := tail_chain_api L 2 p v1 v2 v3 v4 u w z y x hb hx
  have hchain : PhysicalChain (Actual196AZeroTagTwoFourteenClock.spec 1) qs p := by
    refine ⟨fit_two_api (L-5) 1 16 10 r13 ha_r13
      (Or.inr rfl) hc_r13 hp_r13.1 hp_r13.2,?_,?_⟩
    · intro i hi
      exact hl_r13 i (by omega)
    refine ⟨fit_two_api (L-4) 0 7 8 r12 ha_r12
      (Or.inl rfl) hc_r12 hp_r12.1 hp_r12.2,?_,?_⟩
    · intro i hi
      exact hl_r12 i (by omega)
    refine ⟨fit_three_api (L-4) 1 14 16 3 r11 ha_r11
      (Or.inr rfl) hc_r11 hp_r11.1 hp_r11.2.1 hp_r11.2.2,?_,?_⟩
    · intro i hi
      exact hl_r11 i (by omega)
    refine ⟨fit_three_api (L-3) 0 5 12 10 r10 ha_r10
      (Or.inl rfl) hc_r10 hp_r10.1 hp_r10.2.1 hp_r10.2.2,?_,?_⟩
    · intro i hi
      exact hl_r10 i (by omega)
    exact ht
  have hx0 : x 0=11 := hb.upper.px.1
  have hy0 : y 0=2 := hb.upper.py.1
  have hz0 : z 0=4 := hb.upper.pz.1
  have hinit : physicalCells (Actual196AZeroTagTwoFourteenClock.spec 1) qs 1 =
      Actual196AZeroTagTwoFourteenClock.initial 1 := by
    rw [physical_initials_api _ _ _ hchain]
    change [initialCell 1 (r13 0) (r12 0),
      initialCell 0 (r12 0) (r11 0),
      initialCell 1 (r11 0) (r10 0),
      initialCell 0 (r10 0) (x 0),
      initialCell 1 (x 0) (y 0),
      initialCell 0 (y 0) (z 0),
      initialCell 0 (z 0) (w 0),
      initialCell 1 (w 0) (u 0),
      initialCell 1 (u 0) (v4 0),
      initialCell 0 (v4 0) (v3 0),
      initialCell 0 (v3 0) (v2 0),
      initialCell 0 (v2 0) (v1 0),
      initialCell 0 (v1 0) (p 0)] =
      Actual196AZeroTagTwoFourteenClock.initial 1
    rw [hp_r13.1,hp_r12.1,hp_r11.1,hp_r10.1,hx0,hy0,hz0,hb.base.hw,hb.base.hu,hb.base.h4,hb.base.h3,hb.base.h2,hb.base.h1,hb.base.hp]
    rfl
  refine physical_no_seventh 1 (by decide) _ _ _ _ p rfl hchain hinit ?_ hnines hreturn
  intro a ha
  change a∈[⟨L-5,r13⟩,⟨L-4,r12⟩,⟨L-4,r11⟩,⟨L-3,r10⟩,⟨L-3,x⟩,⟨L-2,y⟩,⟨L-2,z⟩,⟨L-2,w⟩,⟨L-1,u⟩,⟨L,v4⟩,⟨L,v3⟩,⟨L,v2⟩,⟨L,v1⟩] at ha
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

private theorem case_2 (L : Nat)
    (p v1 v2 v3 v4 u w z y x r13 r12 r11 r10 : Nat → Nat)
    (hL : 13≤L)
    (hb : Actual196AZeroTaggedClock.NineRows 2 L p v1 v2 v3 v4 u w z y x)
    (hx : x 2=2)
    (ha_r13 : Admissible (L-5) r13)
    (hc_r13 : carry r13 (L-5)=1)
    (hp_r13 : r13 0=16 ∧ r13 1=10)
    (hl_r13 : ∀ i, i<L-4 → nextColumns r13 (L-5) i=r12 i)
    (ha_r12 : Admissible (L-4) r12)
    (hc_r12 : carry r12 (L-4)=0)
    (hp_r12 : r12 0=7 ∧ r12 1=8)
    (hl_r12 : ∀ i, i<L-4 → nextColumns r12 (L-4) i=r11 i)
    (ha_r11 : Admissible (L-4) r11)
    (hc_r11 : carry r11 (L-4)=1)
    (hp_r11 : r11 0=14 ∧ r11 1=16 ∧ r11 2=12)
    (hl_r11 : ∀ i, i<L-3 → nextColumns r11 (L-4) i=r10 i)
    (ha_r10 : Admissible (L-3) r10)
    (hc_r10 : carry r10 (L-3)=0)
    (hp_r10 : r10 0=5 ∧ r10 1=12 ∧ r10 2=10)
    (hl_r10 : ∀ i, i<L-3 → nextColumns r10 (L-3) i=x i)
    (hnines : ∀ i, 1≤i → i<7 → p i=9) (hreturn : p 7=9 ∨ p 7=11) : False := by
  let qs : List Row :=
    ⟨L-5,r13⟩::⟨L-4,r12⟩::⟨L-4,r11⟩::⟨L-3,r10⟩::tailRows_api L v1 v2 v3 v4 u w z y x
  have ht := tail_chain_api L 2 p v1 v2 v3 v4 u w z y x hb hx
  have hchain : PhysicalChain (Actual196AZeroTagTwoFourteenClock.spec 2) qs p := by
    refine ⟨fit_two_api (L-5) 1 16 10 r13 ha_r13
      (Or.inr rfl) hc_r13 hp_r13.1 hp_r13.2,?_,?_⟩
    · intro i hi
      exact hl_r13 i (by omega)
    refine ⟨fit_two_api (L-4) 0 7 8 r12 ha_r12
      (Or.inl rfl) hc_r12 hp_r12.1 hp_r12.2,?_,?_⟩
    · intro i hi
      exact hl_r12 i (by omega)
    refine ⟨fit_three_api (L-4) 1 14 16 12 r11 ha_r11
      (Or.inr rfl) hc_r11 hp_r11.1 hp_r11.2.1 hp_r11.2.2,?_,?_⟩
    · intro i hi
      exact hl_r11 i (by omega)
    refine ⟨fit_three_api (L-3) 0 5 12 10 r10 ha_r10
      (Or.inl rfl) hc_r10 hp_r10.1 hp_r10.2.1 hp_r10.2.2,?_,?_⟩
    · intro i hi
      exact hl_r10 i (by omega)
    exact ht
  have hx0 : x 0=11 := hb.upper.px.1
  have hy0 : y 0=2 := hb.upper.py.1
  have hz0 : z 0=4 := hb.upper.pz.1
  have hinit : physicalCells (Actual196AZeroTagTwoFourteenClock.spec 2) qs 1 =
      Actual196AZeroTagTwoFourteenClock.initial 2 := by
    rw [physical_initials_api _ _ _ hchain]
    change [initialCell 1 (r13 0) (r12 0),
      initialCell 0 (r12 0) (r11 0),
      initialCell 1 (r11 0) (r10 0),
      initialCell 0 (r10 0) (x 0),
      initialCell 1 (x 0) (y 0),
      initialCell 0 (y 0) (z 0),
      initialCell 0 (z 0) (w 0),
      initialCell 1 (w 0) (u 0),
      initialCell 1 (u 0) (v4 0),
      initialCell 0 (v4 0) (v3 0),
      initialCell 0 (v3 0) (v2 0),
      initialCell 0 (v2 0) (v1 0),
      initialCell 0 (v1 0) (p 0)] =
      Actual196AZeroTagTwoFourteenClock.initial 2
    rw [hp_r13.1,hp_r12.1,hp_r11.1,hp_r10.1,hx0,hy0,hz0,hb.base.hw,hb.base.hu,hb.base.h4,hb.base.h3,hb.base.h2,hb.base.h1,hb.base.hp]
    rfl
  refine physical_no_seventh 2 (by decide) _ _ _ _ p rfl hchain hinit ?_ hnines hreturn
  intro a ha
  change a∈[⟨L-5,r13⟩,⟨L-4,r12⟩,⟨L-4,r11⟩,⟨L-3,r10⟩,⟨L-3,x⟩,⟨L-2,y⟩,⟨L-2,z⟩,⟨L-2,w⟩,⟨L-1,u⟩,⟨L,v4⟩,⟨L,v3⟩,⟨L,v2⟩,⟨L,v1⟩] at ha
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

private theorem case_3 (L : Nat)
    (p v1 v2 v3 v4 u w z y x r14 r13 r12 r11 r10 : Nat → Nat)
    (hL : 13≤L)
    (hb : Actual196AZeroTaggedClock.NineRows 2 L p v1 v2 v3 v4 u w z y x)
    (hx : x 2=11)
    (ha_r14 : Admissible (L-5) r14)
    (hc_r14 : carry r14 (L-5)=1)
    (hp_r14 : r14 0=12)
    (hl_r14 : ∀ i, i<L-4 → nextColumns r14 (L-5) i=r13 i)
    (ha_r13 : Admissible (L-4) r13)
    (hc_r13 : carry r13 (L-4)=0)
    (hp_r13 : r13 0=3 ∧ r13 1=11)
    (hl_r13 : ∀ i, i<L-4 → nextColumns r13 (L-4) i=r12 i)
    (ha_r12 : Admissible (L-4) r12)
    (hc_r12 : carry r12 (L-4)=0)
    (hp_r12 : r12 0=7 ∧ r12 1=3)
    (hl_r12 : ∀ i, i<L-4 → nextColumns r12 (L-4) i=r11 i)
    (ha_r11 : Admissible (L-4) r11)
    (hc_r11 : carry r11 (L-4)=1)
    (hp_r11 : r11 0=14 ∧ r11 1=7 ∧ r11 2=8)
    (hl_r11 : ∀ i, i<L-3 → nextColumns r11 (L-4) i=r10 i)
    (ha_r10 : Admissible (L-3) r10)
    (hc_r10 : carry r10 (L-3)=0)
    (hp_r10 : r10 0=5 ∧ r10 1=12 ∧ r10 2=15)
    (hl_r10 : ∀ i, i<L-3 → nextColumns r10 (L-3) i=x i)
    (hnines : ∀ i, 1≤i → i<7 → p i=9) (hreturn : p 7=9 ∨ p 7=11) : False := by
  let qs : List Row :=
    ⟨L-5,r14⟩::⟨L-4,r13⟩::⟨L-4,r12⟩::⟨L-4,r11⟩::⟨L-3,r10⟩::tailRows_api L v1 v2 v3 v4 u w z y x
  have ht := tail_chain_api L 11 p v1 v2 v3 v4 u w z y x hb hx
  have hchain : PhysicalChain (Actual196AZeroTagTwoFourteenClock.spec 3) qs p := by
    refine ⟨fit_one_api (L-5) 1 12 r14 ha_r14
      (Or.inr rfl) hc_r14 hp_r14,?_,?_⟩
    · intro i hi
      exact hl_r14 i (by omega)
    refine ⟨fit_two_api (L-4) 0 3 11 r13 ha_r13
      (Or.inl rfl) hc_r13 hp_r13.1 hp_r13.2,?_,?_⟩
    · intro i hi
      exact hl_r13 i (by omega)
    refine ⟨fit_two_api (L-4) 0 7 3 r12 ha_r12
      (Or.inl rfl) hc_r12 hp_r12.1 hp_r12.2,?_,?_⟩
    · intro i hi
      exact hl_r12 i (by omega)
    refine ⟨fit_three_api (L-4) 1 14 7 8 r11 ha_r11
      (Or.inr rfl) hc_r11 hp_r11.1 hp_r11.2.1 hp_r11.2.2,?_,?_⟩
    · intro i hi
      exact hl_r11 i (by omega)
    refine ⟨fit_three_api (L-3) 0 5 12 15 r10 ha_r10
      (Or.inl rfl) hc_r10 hp_r10.1 hp_r10.2.1 hp_r10.2.2,?_,?_⟩
    · intro i hi
      exact hl_r10 i (by omega)
    exact ht
  have hx0 : x 0=11 := hb.upper.px.1
  have hy0 : y 0=2 := hb.upper.py.1
  have hz0 : z 0=4 := hb.upper.pz.1
  have hinit : physicalCells (Actual196AZeroTagTwoFourteenClock.spec 3) qs 1 =
      Actual196AZeroTagTwoFourteenClock.initial 3 := by
    rw [physical_initials_api _ _ _ hchain]
    change [initialCell 1 (r14 0) (r13 0),
      initialCell 0 (r13 0) (r12 0),
      initialCell 0 (r12 0) (r11 0),
      initialCell 1 (r11 0) (r10 0),
      initialCell 0 (r10 0) (x 0),
      initialCell 1 (x 0) (y 0),
      initialCell 0 (y 0) (z 0),
      initialCell 0 (z 0) (w 0),
      initialCell 1 (w 0) (u 0),
      initialCell 1 (u 0) (v4 0),
      initialCell 0 (v4 0) (v3 0),
      initialCell 0 (v3 0) (v2 0),
      initialCell 0 (v2 0) (v1 0),
      initialCell 0 (v1 0) (p 0)] =
      Actual196AZeroTagTwoFourteenClock.initial 3
    rw [hp_r14,hp_r13.1,hp_r12.1,hp_r11.1,hp_r10.1,hx0,hy0,hz0,hb.base.hw,hb.base.hu,hb.base.h4,hb.base.h3,hb.base.h2,hb.base.h1,hb.base.hp]
    rfl
  refine physical_no_seventh 3 (by decide) _ _ _ _ p rfl hchain hinit ?_ hnines hreturn
  intro a ha
  change a∈[⟨L-5,r14⟩,⟨L-4,r13⟩,⟨L-4,r12⟩,⟨L-4,r11⟩,⟨L-3,r10⟩,⟨L-3,x⟩,⟨L-2,y⟩,⟨L-2,z⟩,⟨L-2,w⟩,⟨L-1,u⟩,⟨L,v4⟩,⟨L,v3⟩,⟨L,v2⟩,⟨L,v1⟩] at ha
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

private theorem case_4 (L : Nat)
    (p v1 v2 v3 v4 u w z y x r13 r12 r11 r10 : Nat → Nat)
    (hL : 13≤L)
    (hb : Actual196AZeroTaggedClock.NineRows 2 L p v1 v2 v3 v4 u w z y x)
    (hx : x 2=11)
    (ha_r13 : Admissible (L-5) r13)
    (hc_r13 : carry r13 (L-5)=1)
    (hp_r13 : r13 0=16 ∧ r13 1=10)
    (hl_r13 : ∀ i, i<L-4 → nextColumns r13 (L-5) i=r12 i)
    (ha_r12 : Admissible (L-4) r12)
    (hc_r12 : carry r12 (L-4)=0)
    (hp_r12 : r12 0=7 ∧ r12 1=8)
    (hl_r12 : ∀ i, i<L-4 → nextColumns r12 (L-4) i=r11 i)
    (ha_r11 : Admissible (L-4) r11)
    (hc_r11 : carry r11 (L-4)=1)
    (hp_r11 : r11 0=14 ∧ r11 1=16 ∧ r11 2=8)
    (hl_r11 : ∀ i, i<L-3 → nextColumns r11 (L-4) i=r10 i)
    (ha_r10 : Admissible (L-3) r10)
    (hc_r10 : carry r10 (L-3)=0)
    (hp_r10 : r10 0=5 ∧ r10 1=12 ∧ r10 2=15)
    (hl_r10 : ∀ i, i<L-3 → nextColumns r10 (L-3) i=x i)
    (hnines : ∀ i, 1≤i → i<7 → p i=9) (hreturn : p 7=9 ∨ p 7=11) : False := by
  let qs : List Row :=
    ⟨L-5,r13⟩::⟨L-4,r12⟩::⟨L-4,r11⟩::⟨L-3,r10⟩::tailRows_api L v1 v2 v3 v4 u w z y x
  have ht := tail_chain_api L 11 p v1 v2 v3 v4 u w z y x hb hx
  have hchain : PhysicalChain (Actual196AZeroTagTwoFourteenClock.spec 4) qs p := by
    refine ⟨fit_two_api (L-5) 1 16 10 r13 ha_r13
      (Or.inr rfl) hc_r13 hp_r13.1 hp_r13.2,?_,?_⟩
    · intro i hi
      exact hl_r13 i (by omega)
    refine ⟨fit_two_api (L-4) 0 7 8 r12 ha_r12
      (Or.inl rfl) hc_r12 hp_r12.1 hp_r12.2,?_,?_⟩
    · intro i hi
      exact hl_r12 i (by omega)
    refine ⟨fit_three_api (L-4) 1 14 16 8 r11 ha_r11
      (Or.inr rfl) hc_r11 hp_r11.1 hp_r11.2.1 hp_r11.2.2,?_,?_⟩
    · intro i hi
      exact hl_r11 i (by omega)
    refine ⟨fit_three_api (L-3) 0 5 12 15 r10 ha_r10
      (Or.inl rfl) hc_r10 hp_r10.1 hp_r10.2.1 hp_r10.2.2,?_,?_⟩
    · intro i hi
      exact hl_r10 i (by omega)
    exact ht
  have hx0 : x 0=11 := hb.upper.px.1
  have hy0 : y 0=2 := hb.upper.py.1
  have hz0 : z 0=4 := hb.upper.pz.1
  have hinit : physicalCells (Actual196AZeroTagTwoFourteenClock.spec 4) qs 1 =
      Actual196AZeroTagTwoFourteenClock.initial 4 := by
    rw [physical_initials_api _ _ _ hchain]
    change [initialCell 1 (r13 0) (r12 0),
      initialCell 0 (r12 0) (r11 0),
      initialCell 1 (r11 0) (r10 0),
      initialCell 0 (r10 0) (x 0),
      initialCell 1 (x 0) (y 0),
      initialCell 0 (y 0) (z 0),
      initialCell 0 (z 0) (w 0),
      initialCell 1 (w 0) (u 0),
      initialCell 1 (u 0) (v4 0),
      initialCell 0 (v4 0) (v3 0),
      initialCell 0 (v3 0) (v2 0),
      initialCell 0 (v2 0) (v1 0),
      initialCell 0 (v1 0) (p 0)] =
      Actual196AZeroTagTwoFourteenClock.initial 4
    rw [hp_r13.1,hp_r12.1,hp_r11.1,hp_r10.1,hx0,hy0,hz0,hb.base.hw,hb.base.hu,hb.base.h4,hb.base.h3,hb.base.h2,hb.base.h1,hb.base.hp]
    rfl
  refine physical_no_seventh 4 (by decide) _ _ _ _ p rfl hchain hinit ?_ hnines hreturn
  intro a ha
  change a∈[⟨L-5,r13⟩,⟨L-4,r12⟩,⟨L-4,r11⟩,⟨L-3,r10⟩,⟨L-3,x⟩,⟨L-2,y⟩,⟨L-2,z⟩,⟨L-2,w⟩,⟨L-1,u⟩,⟨L,v4⟩,⟨L,v3⟩,⟨L,v2⟩,⟨L,v1⟩] at ha
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

private theorem case_5 (L : Nat)
    (p v1 v2 v3 v4 u w z y x r13 r12 r11 r10 : Nat → Nat)
    (hL : 13≤L)
    (hb : Actual196AZeroTaggedClock.NineRows 2 L p v1 v2 v3 v4 u w z y x)
    (hx : x 2=11)
    (ha_r13 : Admissible (L-5) r13)
    (hc_r13 : carry r13 (L-5)=1)
    (hp_r13 : r13 0=16 ∧ r13 1=10)
    (hl_r13 : ∀ i, i<L-4 → nextColumns r13 (L-5) i=r12 i)
    (ha_r12 : Admissible (L-4) r12)
    (hc_r12 : carry r12 (L-4)=0)
    (hp_r12 : r12 0=7 ∧ r12 1=8)
    (hl_r12 : ∀ i, i<L-4 → nextColumns r12 (L-4) i=r11 i)
    (ha_r11 : Admissible (L-4) r11)
    (hc_r11 : carry r11 (L-4)=1)
    (hp_r11 : r11 0=14 ∧ r11 1=16 ∧ r11 2=17)
    (hl_r11 : ∀ i, i<L-3 → nextColumns r11 (L-4) i=r10 i)
    (ha_r10 : Admissible (L-3) r10)
    (hc_r10 : carry r10 (L-3)=0)
    (hp_r10 : r10 0=5 ∧ r10 1=12 ∧ r10 2=15)
    (hl_r10 : ∀ i, i<L-3 → nextColumns r10 (L-3) i=x i)
    (hnines : ∀ i, 1≤i → i<7 → p i=9) (hreturn : p 7=9 ∨ p 7=11) : False := by
  let qs : List Row :=
    ⟨L-5,r13⟩::⟨L-4,r12⟩::⟨L-4,r11⟩::⟨L-3,r10⟩::tailRows_api L v1 v2 v3 v4 u w z y x
  have ht := tail_chain_api L 11 p v1 v2 v3 v4 u w z y x hb hx
  have hchain : PhysicalChain (Actual196AZeroTagTwoFourteenClock.spec 5) qs p := by
    refine ⟨fit_two_api (L-5) 1 16 10 r13 ha_r13
      (Or.inr rfl) hc_r13 hp_r13.1 hp_r13.2,?_,?_⟩
    · intro i hi
      exact hl_r13 i (by omega)
    refine ⟨fit_two_api (L-4) 0 7 8 r12 ha_r12
      (Or.inl rfl) hc_r12 hp_r12.1 hp_r12.2,?_,?_⟩
    · intro i hi
      exact hl_r12 i (by omega)
    refine ⟨fit_three_api (L-4) 1 14 16 17 r11 ha_r11
      (Or.inr rfl) hc_r11 hp_r11.1 hp_r11.2.1 hp_r11.2.2,?_,?_⟩
    · intro i hi
      exact hl_r11 i (by omega)
    refine ⟨fit_three_api (L-3) 0 5 12 15 r10 ha_r10
      (Or.inl rfl) hc_r10 hp_r10.1 hp_r10.2.1 hp_r10.2.2,?_,?_⟩
    · intro i hi
      exact hl_r10 i (by omega)
    exact ht
  have hx0 : x 0=11 := hb.upper.px.1
  have hy0 : y 0=2 := hb.upper.py.1
  have hz0 : z 0=4 := hb.upper.pz.1
  have hinit : physicalCells (Actual196AZeroTagTwoFourteenClock.spec 5) qs 1 =
      Actual196AZeroTagTwoFourteenClock.initial 5 := by
    rw [physical_initials_api _ _ _ hchain]
    change [initialCell 1 (r13 0) (r12 0),
      initialCell 0 (r12 0) (r11 0),
      initialCell 1 (r11 0) (r10 0),
      initialCell 0 (r10 0) (x 0),
      initialCell 1 (x 0) (y 0),
      initialCell 0 (y 0) (z 0),
      initialCell 0 (z 0) (w 0),
      initialCell 1 (w 0) (u 0),
      initialCell 1 (u 0) (v4 0),
      initialCell 0 (v4 0) (v3 0),
      initialCell 0 (v3 0) (v2 0),
      initialCell 0 (v2 0) (v1 0),
      initialCell 0 (v1 0) (p 0)] =
      Actual196AZeroTagTwoFourteenClock.initial 5
    rw [hp_r13.1,hp_r12.1,hp_r11.1,hp_r10.1,hx0,hy0,hz0,hb.base.hw,hb.base.hu,hb.base.h4,hb.base.h3,hb.base.h2,hb.base.h1,hb.base.hp]
    rfl
  refine physical_no_seventh 5 (by decide) _ _ _ _ p rfl hchain hinit ?_ hnines hreturn
  intro a ha
  change a∈[⟨L-5,r13⟩,⟨L-4,r12⟩,⟨L-4,r11⟩,⟨L-3,r10⟩,⟨L-3,x⟩,⟨L-2,y⟩,⟨L-2,z⟩,⟨L-2,w⟩,⟨L-1,u⟩,⟨L,v4⟩,⟨L,v3⟩,⟨L,v2⟩,⟨L,v1⟩] at ha
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
private structure SevenRows (L : Nat) (r11 r12 r13 r14 : Nat → Nat) : Prop where
  a12 : Admissible (L-4) r12
  a13 : Admissible (L-4) r13
  a14 : Admissible (L-5) r14
  c12 : carry r12 (L-4)=0
  c13 : carry r13 (L-4)=0
  c14 : carry r14 (L-5)=1
  p12 : r12 0=7 ∧ r12 1=3
  p13 : r13 0=3 ∧ r13 1=11
  p14 : r14 0=12
  l12 : ∀ i, i<L-4 → nextColumns r12 (L-4) i=r11 i
  l13 : ∀ i, i<L-4 → nextColumns r13 (L-4) i=r12 i
  l14 : ∀ i, i<L-4 → nextColumns r14 (L-5) i=r13 i

private structure SixteenRows (L : Nat) (r11 r12 r13 : Nat → Nat) : Prop where
  a12 : Admissible (L-4) r12
  a13 : Admissible (L-5) r13
  c12 : carry r12 (L-4)=0
  c13 : carry r13 (L-5)=1
  p12 : r12 0=7 ∧ r12 1=8
  p13 : r13 0=16 ∧ r13 1=10
  l12 : ∀ i, i<L-4 → nextColumns r12 (L-4) i=r11 i
  l13 : ∀ i, i<L-4 → nextColumns r13 (L-5) i=r12 i

private theorem actual_deep (t L : Nat) (d : Nat → Nat)
    (ht : 102≤t) (hL : 13≤L)
    (hcan : Canonical (orbit 196 t) d (L-4))
    (hp : FourteenPrefix (columnSum d (L-4))) :
    (columnSum d (L-4) 1=7 ∧
      ∃ r12 r13 r14 : Nat → Nat,
        SevenRows L (columnSum d (L-4)) r12 r13 r14) ∨
    (columnSum d (L-4) 1=16 ∧
      ∃ r12 r13 : Nat → Nat,
        SixteenRows L (columnSum d (L-4)) r12 r13) := by
  obtain ⟨e,f,K,he,hf,hce,hpe,hpf,hwidth,hse,hsf⟩ :=
    actual_fourteen_two_before t (L-4) d ht (by omega) hcan hp
  rcases hwidth with ⟨h7,hK⟩ | ⟨h16,hK⟩
  · subst K
    have he3 : columnSum e (L-4) 1=3 := by
      rcases hpe.2.2.2.2 with ⟨_hu,h3,_hr⟩ | ⟨hu,_h8,_hr⟩
      · exact h3
      · exact False.elim ((by decide : ¬(7:Nat)=16) (h7.symm.trans hu))
    have hf0 : carry (columnSum f (L-4)) (L-4)=0 ∧
        columnSum f (L-4) 0=3 ∧ columnSum f (L-4) 1=11 := by
      rcases hpf with h3 | h8
      · exact ⟨h3.2.1,h3.2.2.1,h3.2.2.2.1⟩
      · exact False.elim ((by decide : ¬(3:Nat)=8) (he3.symm.trans h8.1))
    obtain ⟨g,hg,hcg,hpg,hsg⟩ :=
      actual_three_eleven_before (t-2) (L-4) f (by omega) (by omega) hf hf0.2
    have hw : L-4-1=L-5 := by omega
    rw [hw] at hg hcg hpg hsg
    left
    refine ⟨h7,columnSum e (L-4),columnSum f (L-4),columnSum g (L-5),?_⟩
    exact {
      a12 := canonical_admissible _ _ _ he
      a13 := canonical_admissible _ _ _ hf
      a14 := canonical_admissible _ _ _ hg
      c12 := hce
      c13 := hf0.1
      c14 := hcg
      p12 := ⟨hpe.1,he3⟩
      p13 := hf0.2
      p14 := hpg.1
      l12 := hse
      l13 := hsf
      l14 := hsg
    }
  · have hK5 : K=L-5 := by omega
    subst K
    have he8 : columnSum e (L-4) 1=8 := by
      rcases hpe.2.2.2.2 with ⟨hu,_h3,_hr⟩ | ⟨_hu,h8,_hr⟩
      · exact False.elim ((by decide : ¬(16:Nat)=7) (h16.symm.trans hu))
      · exact h8
    have hf1 : carry (columnSum f (L-5)) (L-5)=1 ∧
        columnSum f (L-5) 0=16 ∧ columnSum f (L-5) 1=10 := by
      rcases hpf with h3 | h8
      · exact False.elim ((by decide : ¬(8:Nat)=3) (he8.symm.trans h3.1))
      · exact ⟨h8.2.1,h8.2.2.1,h8.2.2.2.1⟩
    right
    refine ⟨h16,columnSum e (L-4),columnSum f (L-5),?_⟩
    exact {
      a12 := canonical_admissible _ _ _ he
      a13 := canonical_admissible _ _ _ hf
      c12 := hce
      c13 := hf1.1
      p12 := ⟨hpe.1,he8⟩
      p13 := hf1.2
      l12 := hse
      l13 := hsf
    }

private theorem eleventh_six (N z : Nat) (q : Nat → Nat)
    (h : EleventhPorts q N z) :
    (z=10 ∧ q 1=7 ∧ q 2=3) ∨
    (z=10 ∧ q 1=16 ∧ q 2=3) ∨
    (z=10 ∧ q 1=16 ∧ q 2=12) ∨
    (z=15 ∧ q 1=7 ∧ q 2=8) ∨
    (z=15 ∧ q 1=16 ∧ q 2=8) ∨
    (z=15 ∧ q 1=16 ∧ q 2=17) := by
  obtain ⟨_h0,_hc1,hmid,hthird⟩ := h
  rcases hthird with ⟨h10,hlo⟩ | ⟨h15,hhi⟩
  · rcases hlo with ⟨h3,_hc3,_hr2⟩ | ⟨h16,h12,_hc3,_hr2⟩
    · rcases hmid with ⟨h7,_hc2,_hr1⟩ | ⟨h16,_hc2,_hr1⟩
      · exact Or.inl ⟨h10,h7,h3⟩
      · exact Or.inr (Or.inl ⟨h10,h16,h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h10,h16,h12⟩))
  · rcases hhi with ⟨h8,_hc3,_hr2⟩ | ⟨h16,h17,_hc3,_hr2⟩
    · rcases hmid with ⟨h7,_hc2,_hr1⟩ | ⟨h16,_hc2,_hr1⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h15,h7,h8⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h15,h16,h8⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h15,h16,h17⟩))))

theorem joined_tag_two_no_six_nines_nine_or_eleven (t L : Nat)
    (d e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat)
    (ht : 113≤t) (hL : 13≤L)
    (hjoined : Actual196AZeroTaggedClock.JoinedNine t L 2
      d e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (hhead : columnSum d L 0=16)
    (hnines : ∀ i, 1≤i → i<7 → columnSum d L i=9)
    (hreturn : columnSum d L 7=9 ∨ columnSum d L 7=11) : False := by
  let p := columnSum d L
  let v1 := columnSum e1 L
  let v2 := columnSum e2 L
  let v3 := columnSum e3 L
  let v4 := columnSum e4 L
  let u := columnSum e5 (L-1)
  let w := columnSum e6 (L-2)
  let z := columnSum e7 (L-2)
  let y := columnSum e8 (L-2)
  let x := columnSum e9 (L-3)
  have wx : L-2-eighthGrowth 2-ninthGrowth 2=L-3 := by
    change L-2-0-1=L-3
    omega
  have wy : L-2-eighthGrowth 2=L-2 := by
    change L-2-0=L-2
    rfl
  have hb : Actual196AZeroTaggedClock.NineRows 2 L p v1 v2 v3 v4 u w z y x := by
    simpa only [wx,wy] using
      Actual196AZeroTaggedClock.joined_rows t L 2 d e1 e2 e3 e4 e5 e6 e7 e8 e9
        hjoined (by omega) hhead
  obtain ⟨_hj,_he7,_he8,he9,_hc7,_hp7,_hsecond,_hc8,_hp8,_hc9,hp9,
    _hs7,_hs8,_hs9⟩ := hjoined.2
  have he9c : Canonical (orbit 196 (t-9)) e9 (L-3) := by
    simpa only [wx,show t-6-3=t-9 by omega] using he9
  have hp9c : NinthPrefix 2 (columnSum e9 (L-3)) := by
    simpa only [wx] using hp9
  obtain ⟨e10,e11,he10,he11,hc10,hc11,hp10,hp11,hs10,hs11⟩ :=
    actual_tag_two_two_before (t-9) (L-3) e9 (by omega) (by omega) he9c hp9c
  have hw4 : L-3-1=L-4 := by omega
  rw [hw4] at he11 hc11 hp11 hs11
  rw [show t-9-2=t-11 by omega] at he11
  let r10 := columnSum e10 (L-3)
  let r11 := columnSum e11 (L-4)
  change carry r10 (L-3)=0 at hc10
  change carry r11 (L-4)=1 at hc11
  change TenthPorts r10 (L-3) (x 2) at hp10
  change EleventhPorts r11 (L-4) (r10 2) at hp11
  change (∀ i, i<L-3 → nextColumns r10 (L-3) i=x i) at hs10
  change (∀ i, i<L-3 → nextColumns r11 (L-4) i=r10 i) at hs11
  have ha10 : Admissible (L-3) r10 := canonical_admissible _ _ _ he10
  have ha11 : Admissible (L-4) r11 := canonical_admissible _ _ _ he11
  have r110 : r11 0=14 := hp11.1
  have h14 : FourteenPrefix r11 := by
    refine ⟨r110,?_⟩
    rcases hp11.2.2.1 with ⟨h7,_hc,_hr⟩ | ⟨h16,_hc,_hr⟩
    · exact Or.inl h7
    · exact Or.inr h16
  have hdeep := actual_deep (t-11) L e11 (by omega) hL he11 h14
  obtain ⟨r100,r101,_hc1,_hc2,_hc3,_hr1,_hr2,hxthird⟩ := hp10
  have hx10 : r10 2=10 → x 2=2 := by
    intro h10
    rcases hxthird with ⟨h2,_hz,_hc⟩ | ⟨_h11,h15,_hc⟩
    · exact h2
    · exact False.elim ((by decide : ¬(10:Nat)=15) (h10.symm.trans h15))
  have hx15 : r10 2=15 → x 2=11 := by
    intro h15
    rcases hxthird with ⟨_h2,h10,_hc⟩ | ⟨h11,_hz,_hc⟩
    · exact False.elim ((by decide : ¬(15:Nat)=10) (h15.symm.trans h10))
    · exact h11
  have hcases := eleventh_six (L-4) (r10 2) r11 hp11
  rcases hcases with hc | hc | hc | hc | hc | hc
  · rcases hdeep with hd | hd
    · obtain ⟨_h7,r12,r13,r14,hd⟩ := hd
      exact case_0 L p v1 v2 v3 v4 u w z y x r14 r13 r12 r11 r10 hL hb (hx10 hc.1)
        hd.a14 hd.c14 hd.p14 hd.l14
        hd.a13 hd.c13 hd.p13 hd.l13
        hd.a12 hd.c12 hd.p12 hd.l12
        ha11 hc11 ⟨r110,hc.2.1,hc.2.2⟩ hs11
        ha10 hc10 ⟨r100,r101,hc.1⟩ hs10 hnines hreturn
    · exact False.elim ((by decide : ¬(7:Nat)=16) (hc.2.1.symm.trans hd.1))
  · rcases hdeep with hd | hd
    · exact False.elim ((by decide : ¬(16:Nat)=7) (hc.2.1.symm.trans hd.1))
    · obtain ⟨_h16,r12,r13,hd⟩ := hd
      exact case_1 L p v1 v2 v3 v4 u w z y x r13 r12 r11 r10 hL hb (hx10 hc.1)
        hd.a13 hd.c13 hd.p13 hd.l13
        hd.a12 hd.c12 hd.p12 hd.l12
        ha11 hc11 ⟨r110,hc.2.1,hc.2.2⟩ hs11
        ha10 hc10 ⟨r100,r101,hc.1⟩ hs10 hnines hreturn
  · rcases hdeep with hd | hd
    · exact False.elim ((by decide : ¬(16:Nat)=7) (hc.2.1.symm.trans hd.1))
    · obtain ⟨_h16,r12,r13,hd⟩ := hd
      exact case_2 L p v1 v2 v3 v4 u w z y x r13 r12 r11 r10 hL hb (hx10 hc.1)
        hd.a13 hd.c13 hd.p13 hd.l13
        hd.a12 hd.c12 hd.p12 hd.l12
        ha11 hc11 ⟨r110,hc.2.1,hc.2.2⟩ hs11
        ha10 hc10 ⟨r100,r101,hc.1⟩ hs10 hnines hreturn
  · rcases hdeep with hd | hd
    · obtain ⟨_h7,r12,r13,r14,hd⟩ := hd
      exact case_3 L p v1 v2 v3 v4 u w z y x r14 r13 r12 r11 r10 hL hb (hx15 hc.1)
        hd.a14 hd.c14 hd.p14 hd.l14
        hd.a13 hd.c13 hd.p13 hd.l13
        hd.a12 hd.c12 hd.p12 hd.l12
        ha11 hc11 ⟨r110,hc.2.1,hc.2.2⟩ hs11
        ha10 hc10 ⟨r100,r101,hc.1⟩ hs10 hnines hreturn
    · exact False.elim ((by decide : ¬(7:Nat)=16) (hc.2.1.symm.trans hd.1))
  · rcases hdeep with hd | hd
    · exact False.elim ((by decide : ¬(16:Nat)=7) (hc.2.1.symm.trans hd.1))
    · obtain ⟨_h16,r12,r13,hd⟩ := hd
      exact case_4 L p v1 v2 v3 v4 u w z y x r13 r12 r11 r10 hL hb (hx15 hc.1)
        hd.a13 hd.c13 hd.p13 hd.l13
        hd.a12 hd.c12 hd.p12 hd.l12
        ha11 hc11 ⟨r110,hc.2.1,hc.2.2⟩ hs11
        ha10 hc10 ⟨r100,r101,hc.1⟩ hs10 hnines hreturn
  · rcases hdeep with hd | hd
    · exact False.elim ((by decide : ¬(16:Nat)=7) (hc.2.1.symm.trans hd.1))
    · obtain ⟨_h16,r12,r13,hd⟩ := hd
      exact case_5 L p v1 v2 v3 v4 u w z y x r13 r12 r11 r10 hL hb (hx15 hc.1)
        hd.a13 hd.c13 hd.p13 hd.l13
        hd.a12 hd.c12 hd.p12 hd.l12
        ha11 hc11 ⟨r110,hc.2.1,hc.2.2⟩ hs11
        ha10 hc10 ⟨r100,r101,hc.1⟩ hs10 hnines hreturn
theorem ten_rows_no_six_nines_eleven (L : Nat)
    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)
    (h : Actual196AZeroTenClockGapBound.TenRows L p v1 v2 v3 v4 u w z y x r)
    (hL : 11 ≤ L)
    (hnines : ∀ i, 1 ≤ i → i < 7 → p i = 9)
    (htail : p 7 = 11) : False := by
  apply Actual196A11SixNinesFinite.Ten.no_six_nines_eleven
    (fun n => Actual196AZeroTenClockGapBound.physicalFrame
      L (n+1) v1 v2 v3 v4 u w z y x r)
  · exact Actual196AZeroTenClockGapBound.ten_physical_initial
      L p v1 v2 v3 v4 u w z y x r h
  · intro n hn
    exact Actual196AZeroTenClockGapBound.ten_physical_next
      9 L (n+1) p v1 v2 v3 v4 u w z y x r h
      (by omega) (by omega) (hnines (n+1) (by omega) (by omega))
  · exact Actual196AZeroTenClockGapBound.ten_physical_next
      11 L 7 p v1 v2 v3 v4 u w z y x r h
      (by decide) (by omega) htail

theorem joined_tag_zero_no_six_nines_nine_or_eleven (t L : Nat)
    (d e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat)
    (hjoined : Actual196AZeroTaggedClock.JoinedNine t L 0
      d e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (ht : 10 ≤ t) (hL : 11 ≤ L)
    (hhead : columnSum d L 0 = 16)
    (hnines : ∀ i, 1 ≤ i → i < 7 → columnSum d L i = 9)
    (htail : columnSum d L 7 = 9 ∨ columnSum d L 7 = 11) : False := by
  obtain ⟨e10,_he10,hrows⟩ :=
    Actual196AZeroTenClockGapBound.joined_tag_zero_ten_rows
      t L d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined ht (by omega) hhead
  rcases htail with h9 | h11
  · exact Actual196AZeroTenClockGapBound.tag_zero_no_seventh_nine_or_return
      L (columnSum d L) (columnSum e1 L) (columnSum e2 L)
      (columnSum e3 L) (columnSum e4 L) (columnSum e5 (L-1))
      (columnSum e6 (L-2)) (columnSum e7 (L-2)) (columnSum e8 (L-2))
      (columnSum e9 (L-2)) (columnSum e10 (L-3)) hrows hL
      (fun i hi hj => hnines i hi (by omega)) (Or.inl h9)
  · exact ten_rows_no_six_nines_eleven
      L (columnSum d L) (columnSum e1 L) (columnSum e2 L)
      (columnSum e3 L) (columnSum e4 L) (columnSum e5 (L-1))
      (columnSum e6 (L-2)) (columnSum e7 (L-2)) (columnSum e8 (L-2))
      (columnSum e9 (L-2)) (columnSum e10 (L-3)) hrows hL hnines h11

theorem joined_no_six_nines_nine_or_eleven (t L j : Nat)
    (d e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat)
    (ht : 113 ≤ t) (hL : 13 ≤ L)
    (hjoined : Actual196AZeroTaggedClock.JoinedNine t L j
      d e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (hhead : columnSum d L 0 = 16)
    (hnines : ∀ i, 1 ≤ i → i < 7 → columnSum d L i = 9)
    (htail : columnSum d L 7 = 9 ∨ columnSum d L 7 = 11) : False := by
  have hj := hjoined.2.1
  have hcases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact joined_tag_zero_no_six_nines_nine_or_eleven
      t L d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined
      (by omega) (by omega) hhead hnines htail
  · have rows := Actual196AZeroTaggedClock.joined_rows
      t L 1 d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined (by omega) hhead
    exact Actual196AZeroTaggedClock.middle_growth_no_fourth
      L (columnSum d L) (columnSum e1 L) (columnSum e2 L)
      (columnSum e3 L) (columnSum e4 L) (columnSum e5 (L-1))
      (columnSum e6 (L-2)) (columnSum e7 (L-2))
      (columnSum e8 (L-2-eighthGrowth 1))
      (columnSum e9 (L-2-eighthGrowth 1-ninthGrowth 1))
      rows.base rows.upper
      (fun i hi hj => hnines i hi (by omega))
      (Or.inl (hnines 4 (by decide) (by decide)))
  · exact joined_tag_two_no_six_nines_nine_or_eleven
      t L d e1 e2 e3 e4 e5 e6 e7 e8 e9 ht hL hjoined hhead hnines htail

theorem actual_six_nines_nine_or_eleven_impossible (t L : Nat) (d : Nat → Nat)
    (ht : 113 ≤ t) (hL : 13 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hhead : columnSum d L 0 = 16)
    (hnines : ∀ i, 1 ≤ i → i < 7 → columnSum d L i = 9)
    (htail : columnSum d L 7 = 9 ∨ columnSum d L 7 = 11) : False := by
  have hp : wordPrefix (columnSum d L) 3 = [16,9,9] := by
    rw [wordPrefix_eq_range_map]
    change [columnSum d L 0,columnSum d L 1,columnSum d L 2]=[16,9,9]
    rw [hhead,hnines 1 (by decide) (by decide),hnines 2 (by decide) (by decide)]
  obtain ⟨e1,e2,e3,e4,e5,e6,he1,he2,he3,he4,he5,he6,
    hc1,hc2,hc3,hc4,hc5,hc6,hp1,hp2,hp3,hp4,hp5,hp6,
    hs1,hs2,hs3,hs4,hs5,hs6⟩ :=
    Actual196AZeroEarlierClock.actual_six_earlier t L d
      (by omega) (by omega) hcan hp
  have hprefix : wordPrefix (columnSum e6 (L-2)) 3=[9,9,11] := by
    rw [wordPrefix_eq_range_map]
    change [columnSum e6 (L-2) 0,columnSum e6 (L-2) 1,
      columnSum e6 (L-2) 2]=[9,9,11]
    rw [hp6.1,hp6.2.1,hp6.2.2]
  obtain ⟨j,e7,e8,e9,hj,he7,he8,he9,hc7,hp7,hsecond,hc8,hp8,hc9,hp9,
    hs7,hs8,hs9⟩ :=
    actual_three_before_nine_nine (t-6) (L-2) e6
      (by omega) (by omega) he6 hprefix
  have hjoined : Actual196AZeroTaggedClock.JoinedNine t L j
      d e1 e2 e3 e4 e5 e6 e7 e8 e9 := by
    exact ⟨⟨he1,he2,he3,he4,he5,he6,hc1,hc2,hc3,hc4,hc5,hc6,
      hp1,hp2,hp3,hp4,hp5,hp6,hs1,hs2,hs3,hs4,hs5,hs6⟩,
      ⟨hj,he7,he8,he9,hc7,hp7,hsecond,hc8,hp8,hc9,hp9,hs7,hs8,hs9⟩⟩
  exact joined_no_six_nines_nine_or_eleven t L j
    d e1 e2 e3 e4 e5 e6 e7 e8 e9 ht hL hjoined hhead hnines htail

end Actual196A11SixNines

#print axioms Actual196A11SixNines.joined_tag_two_no_six_nines_nine_or_eleven
#print axioms Actual196A11SixNines.ten_rows_no_six_nines_eleven
#print axioms Actual196A11SixNines.joined_tag_zero_no_six_nines_nine_or_eleven
#print axioms Actual196A11SixNines.joined_no_six_nines_nine_or_eleven
#print axioms Actual196A11SixNines.actual_six_nines_nine_or_eleven_impossible
