import P196.Actual196AZeroTagTwoFirstReturnCatalogue
import P196.Actual196AZeroTagTwoSmallReturnActual
import P196.Actual196AZeroSixHeadActual

/-! The remaining tag-two first return is impossible in sufficiently late
actual canonical histories. Every older carry and column link belongs
to the same history; columns after the first sixteen are unrestricted. -/

namespace Actual196AZeroTagTwoFirstReturnActual

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open Actual196AZeroEarlierInverse Actual196AZeroTagTwoPredecessor
open Actual196AZeroTagTwoEarlierGrowth Actual196FourteenBackwardSelector
open Actual196ThreeElevenPredecessor
open Actual196AZeroTagTwoFourteenClock Actual196AZeroTagTwoFourteenPhysical
open Actual196AZeroTagTwoFourteenActual Actual196AZeroTagTwoSmallReturnCatalogue
open Actual196AZeroTagTwoFirstReturnCatalogue

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem chain_input_bound (rs : List Spec) (qs : List Row)
    (out : Nat → Nat) (i : Nat) (hc : PhysicalChain rs qs out)
    (hne : qs≠[]) (hw : ∀ q,q∈qs → i<q.width) :
    chainInput qs out i≤18 := by
  cases qs with
  | nil => exact False.elim (hne rfl)
  | cons q qs =>
      cases rs with
      | nil => cases hc
      | cons r rs =>
          exact hc.1.1.2.2.1 i (hw q (by simp))

private theorem physical_no_first_other (j : Nat) (qs : List Row)
    (out : Nat → Nat) (hj : j=2 ∨ j=3 ∨ j=4)
    (hc : PhysicalChain (Actual196AZeroTagTwoFourteenClock.spec j) qs out)
    (hne : qs≠[])
    (hi : physicalCells (Actual196AZeroTagTwoFourteenClock.spec j) qs 1=
      Actual196AZeroTagTwoFourteenClock.initial j)
    (hw : ∀ q,q∈qs → 7≤q.width)
    (hnines : ∀ i,1≤i → i<4 → out i=9) : False := by
  let f := fun a => physicalCells (Actual196AZeroTagTwoFourteenClock.spec j) qs (a+1)
  have hstep (i : Nat) (hi0 : 0<i) (hi3 : i≤3) :
      Next (Actual196AZeroTagTwoFourteenClock.spec j) i (out i)
        (physicalCells (Actual196AZeroTagTwoFourteenClock.spec j) qs i)
        (physicalCells (Actual196AZeroTagTwoFourteenClock.spec j) qs (i+1)) := by
    have width : ∀ q,q∈qs → i<q.width := by
      intro q hq
      have hh := hw q hq
      omega
    have hb := chain_input_bound _ qs out i hc hne width
    refine ⟨⟨chainInput qs out i,by omega⟩,?_⟩
    exact physical_follow _ qs out i hc hi0 width
  apply Actual196AZeroTagTwoFirstReturnFinite.BaseOther.no_three_nines j hj f
  · exact hi
  · intro a ha
    have hs := hstep (a+1) (by omega) (by omega)
    simpa only [f,hnines (a+1) (by omega) (by omega)] using hs

private theorem physical_no_first_extended (j t K : Nat)
    (e : Nat → Nat) (qs : List Row) (out : Nat → Nat)
    (hj : j=1 ∨ j=5) (ht : 112≤t)
    (he : Canonical (orbit 196 t) e K)
    (hp : columnSum e K 0=16 ∧ columnSum e K 1=10)
    (hc : PhysicalChain (Actual196AZeroTagTwoFourteenClock.spec j) qs out)
    (hin : chainInput qs out=columnSum e K)
    (hi : physicalCells (Actual196AZeroTagTwoFourteenClock.spec j) qs 1=
      Actual196AZeroTagTwoFourteenClock.initial j)
    (hw : ∀ q,q∈qs → 7≤q.width)
    (hnines : ∀ i,1≤i → i<4 → out i=9)
    (hreturn : out 4=16) : False := by
  obtain ⟨k,us,hk,hune,hcans,huc,huw,hui,hallow⟩ :=
    actual_older_catalogue t K e (by omega) he hp
  have hleft : PhysicalChain (Actual196AZeroTagTwoSmallReturnFinite.older k)
      us (chainInput qs out) := by
    rw [hin]
    exact huc
  have hfull : PhysicalChain (Actual196AZeroTagTwoSmallReturnFinite.rows j k)
      (us++qs) out :=
    physical_chain_append _ _ _ _ _ hleft hc
  have hnonempty : us++qs≠[] := by
    cases us with
    | nil => exact False.elim (hune rfl)
    | cons u us => simp
  have hwide : ∀ q,q∈us++qs → 7≤q.width := by
    intro q hq
    rcases List.mem_append.mp hq with hu | hq
    · have hh := huw q hu
      omega
    · exact hw q hq
  have hallowed : ∀ i,Actual196AZeroTagTwoSmallReturnFinite.Allowed k i
      (chainInput (us++qs) out i) := by
    cases us with
    | nil => exact False.elim (hune rfl)
    | cons u us =>
        intro i
        exact hallow i
  have hstart : physicalCells (Actual196AZeroTagTwoSmallReturnFinite.rows j k)
      (us++qs) 1=Actual196AZeroTagTwoSmallReturnFinite.start j k := by
    change physicalCells (Actual196AZeroTagTwoSmallReturnFinite.older k++
      Actual196AZeroTagTwoFourteenClock.spec j) (us++qs) 1=_
    rw [physical_cells_append _ _ _ _ out 1 hleft,hui,hi]
    rfl
  let f := fun a => physicalCells (Actual196AZeroTagTwoSmallReturnFinite.rows j k)
    (us++qs) (a+1)
  have hstep (i : Nat) (hi0 : 0<i) (hi3 : i≤3) :
      Actual196AZeroTagTwoSmallReturnFinite.NextW3 j k i (out i)
        (physicalCells (Actual196AZeroTagTwoSmallReturnFinite.rows j k) (us++qs) i)
        (physicalCells (Actual196AZeroTagTwoSmallReturnFinite.rows j k) (us++qs) (i+1)) := by
    have width : ∀ q,q∈us++qs → i<q.width := by
      intro q hq
      have hh := hwide q hq
      omega
    have hb := chain_input_bound _ (us++qs) out i hfull hnonempty width
    refine ⟨⟨chainInput (us++qs) out i,by omega⟩,hallowed i,?_⟩
    exact physical_follow _ (us++qs) out i hfull hi0 width
  have hleaf : j=5 ∧ k=9 := by
    apply Actual196AZeroTagTwoFirstReturnFinite.Original.three_nines_forces_last_leaf
      j k hj hk f hstart
    intro a ha
    have hs := hstep (a+1) (by omega) (by omega)
    simpa only [f,hnines (a+1) (by omega) (by omega)] using hs
  rcases hleaf with ⟨rfl,rfl⟩
  cases us with
  | nil => exact False.elim (hune rfl)
  | cons u us =>
      have hlen := physical_chain_length
        (Actual196AZeroTagTwoSmallReturnFinite.older 9) (u::us) (columnSum e K) huc
      have hlen9 : us.length+1=9 := by
        simpa only [Actual196AZeroTagTwoSmallReturnFinite.older,List.length_cons,
          List.length_nil] using hlen
      obtain ⟨eold,heold,hcoeff⟩ := hcans.1
      have hcanold : Canonical (orbit 196 (t-9)) eold u.width := by
        simpa only [hlen9] using heold
      have huwide : 28≤u.width := huw u (by simp)
      have hfit : Compatible ⟨1,[11,5]⟩ u := huc.1
      have hpold : columnSum eold u.width 0=11 ∧
          columnSum eold u.width 1=5 := by
        have h0 := hfit.2.2.2 0 (by omega)
        have h1 := hfit.2.2.2 1 (by omega)
        change u.coefficients 0=11 at h0
        change u.coefficients 1=5 at h1
        rw [hcoeff] at h0 h1
        exact ⟨h0,h1⟩
      obtain ⟨l,vs,hl,hvne,_hvcans,hvc,hvw,hvi⟩ :=
        actual_eleven_five_before_four (t-9) u.width eold (by omega) hcanold hpold
      have hvleft : PhysicalChain
          (Actual196AZeroTagTwoFirstReturnFinite.Extended.extra l)
          vs (chainInput ((u::us)++qs) out) := by
        change PhysicalChain _ vs u.coefficients
        rw [hcoeff]
        exact hvc
      have hall : PhysicalChain
          (Actual196AZeroTagTwoFirstReturnFinite.Extended.rows l)
          (vs++((u::us)++qs)) out :=
        physical_chain_append _ _ _ _ _ hvleft hfull
      have hallne : vs++((u::us)++qs)≠[] := by
        cases vs with
        | nil => exact False.elim (hvne rfl)
        | cons v vs => simp
      have hallwide : ∀ q,q∈vs++((u::us)++qs) → 7≤q.width := by
        intro q hq
        rcases List.mem_append.mp hq with hv | hu
        · have hh := hvw q hv
          omega
        · exact hwide q hu
      have hallstart : physicalCells
          (Actual196AZeroTagTwoFirstReturnFinite.Extended.rows l)
          (vs++((u::us)++qs)) 1 =
          Actual196AZeroTagTwoFirstReturnFinite.Extended.start l := by
        change physicalCells
          (Actual196AZeroTagTwoFirstReturnFinite.Extended.extra l++
            Actual196AZeroTagTwoSmallReturnFinite.rows 5 9)
          (vs++((u::us)++qs)) 1=_
        rw [physical_cells_append _ _ _ _ out 1 hvleft,hvi,hstart]
        rfl
      let ff := fun a => physicalCells
        (Actual196AZeroTagTwoFirstReturnFinite.Extended.rows l)
        (vs++((u::us)++qs)) (a+1)
      have hallstep (i : Nat) (hi0 : 0<i) (hi4 : i≤4) :
          Next (Actual196AZeroTagTwoFirstReturnFinite.Extended.rows l) i (out i)
            (physicalCells (Actual196AZeroTagTwoFirstReturnFinite.Extended.rows l)
              (vs++((u::us)++qs)) i)
            (physicalCells (Actual196AZeroTagTwoFirstReturnFinite.Extended.rows l)
              (vs++((u::us)++qs)) (i+1)) := by
        have width : ∀ q,q∈vs++((u::us)++qs) → i<q.width := by
          intro q hq
          have hh := hallwide q hq
          omega
        have hb := chain_input_bound _ _ out i hall hallne width
        refine ⟨⟨chainInput (vs++((u::us)++qs)) out i,by omega⟩,?_⟩
        exact physical_follow _ _ out i hall hi0 width
      apply Actual196AZeroTagTwoFirstReturnFinite.Extended.no_third_nine_return l hl ff
      · exact hallstart
      · intro a ha
        have hs := hallstep (a+1) (by omega) (by omega)
        simpa only [ff,hnines (a+1) (by omega) (by omega)] using hs
      · have hs := hallstep 4 (by decide) (by decide)
        simpa only [ff,hreturn] using hs

private theorem first_case_1 (L : Nat)
    (p v1 v2 v3 v4 u w z y x r13 r12 r11 r10 : Nat → Nat)
    (t : Nat) (e13 : Nat → Nat)
    (htime : 112≤t)
    (hcan13 : Canonical (orbit 196 t) e13 (L-5))
    (hrow13 : r13=columnSum e13 (L-5))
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
    (hnines : ∀ i,1≤i → i<4 → p i=9) (hreturn : p 4=16) : False := by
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
    change [initialCell 1 (r13 0) (r12 0),initialCell 0 (r12 0) (r11 0),initialCell 1 (r11 0) (r10 0),initialCell 0 (r10 0) (x 0),initialCell 1 (x 0) (y 0),initialCell 0 (y 0) (z 0),initialCell 0 (z 0) (w 0),initialCell 1 (w 0) (u 0),initialCell 1 (u 0) (v4 0),initialCell 0 (v4 0) (v3 0),initialCell 0 (v3 0) (v2 0),initialCell 0 (v2 0) (v1 0),initialCell 0 (v1 0) (p 0)]=Actual196AZeroTagTwoFourteenClock.initial 1
    rw [hp_r13.1,hp_r12.1,hp_r11.1,hp_r10.1,hx0,hy0,hz0,hb.base.hw,hb.base.hu,hb.base.h4,hb.base.h3,hb.base.h2,hb.base.h1,hb.base.hp]
    rfl
  have hwidth : ∀ a,a∈qs → 7≤a.width := by
    intro a ha
    change a∈[⟨L-5,r13⟩,⟨L-4,r12⟩,⟨L-4,r11⟩,⟨L-3,r10⟩,⟨L-3,x⟩,⟨L-2,y⟩,⟨L-2,z⟩,⟨L-2,w⟩,⟨L-1,u⟩,⟨L,v4⟩,⟨L,v3⟩,⟨L,v2⟩,⟨L,v1⟩] at ha
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  have hp13 : columnSum e13 (L-5) 0=16 ∧ columnSum e13 (L-5) 1=10 := by
    rw [← hrow13]
    exact hp_r13
  have hin : chainInput qs p=columnSum e13 (L-5) := by
    change r13=columnSum e13 (L-5)
    exact hrow13
  exact physical_no_first_extended 1 t (L-5) e13 qs p (by decide)
    htime hcan13 hp13 hchain hin hinit hwidth hnines hreturn

private theorem first_case_2 (L : Nat)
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
    (hnines : ∀ i,1≤i → i<4 → p i=9) : False := by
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
    change [initialCell 1 (r13 0) (r12 0),initialCell 0 (r12 0) (r11 0),initialCell 1 (r11 0) (r10 0),initialCell 0 (r10 0) (x 0),initialCell 1 (x 0) (y 0),initialCell 0 (y 0) (z 0),initialCell 0 (z 0) (w 0),initialCell 1 (w 0) (u 0),initialCell 1 (u 0) (v4 0),initialCell 0 (v4 0) (v3 0),initialCell 0 (v3 0) (v2 0),initialCell 0 (v2 0) (v1 0),initialCell 0 (v1 0) (p 0)]=Actual196AZeroTagTwoFourteenClock.initial 2
    rw [hp_r13.1,hp_r12.1,hp_r11.1,hp_r10.1,hx0,hy0,hz0,hb.base.hw,hb.base.hu,hb.base.h4,hb.base.h3,hb.base.h2,hb.base.h1,hb.base.hp]
    rfl
  have hwidth : ∀ a,a∈qs → 7≤a.width := by
    intro a ha
    change a∈[⟨L-5,r13⟩,⟨L-4,r12⟩,⟨L-4,r11⟩,⟨L-3,r10⟩,⟨L-3,x⟩,⟨L-2,y⟩,⟨L-2,z⟩,⟨L-2,w⟩,⟨L-1,u⟩,⟨L,v4⟩,⟨L,v3⟩,⟨L,v2⟩,⟨L,v1⟩] at ha
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  exact physical_no_first_other 2 qs p (by decide) hchain
    (by simp [qs]) hinit hwidth hnines

private theorem first_case_3 (L : Nat)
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
    (hnines : ∀ i,1≤i → i<4 → p i=9) : False := by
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
    change [initialCell 1 (r14 0) (r13 0),initialCell 0 (r13 0) (r12 0),initialCell 0 (r12 0) (r11 0),initialCell 1 (r11 0) (r10 0),initialCell 0 (r10 0) (x 0),initialCell 1 (x 0) (y 0),initialCell 0 (y 0) (z 0),initialCell 0 (z 0) (w 0),initialCell 1 (w 0) (u 0),initialCell 1 (u 0) (v4 0),initialCell 0 (v4 0) (v3 0),initialCell 0 (v3 0) (v2 0),initialCell 0 (v2 0) (v1 0),initialCell 0 (v1 0) (p 0)]=Actual196AZeroTagTwoFourteenClock.initial 3
    rw [hp_r14,hp_r13.1,hp_r12.1,hp_r11.1,hp_r10.1,hx0,hy0,hz0,hb.base.hw,hb.base.hu,hb.base.h4,hb.base.h3,hb.base.h2,hb.base.h1,hb.base.hp]
    rfl
  have hwidth : ∀ a,a∈qs → 7≤a.width := by
    intro a ha
    change a∈[⟨L-5,r14⟩,⟨L-4,r13⟩,⟨L-4,r12⟩,⟨L-4,r11⟩,⟨L-3,r10⟩,⟨L-3,x⟩,⟨L-2,y⟩,⟨L-2,z⟩,⟨L-2,w⟩,⟨L-1,u⟩,⟨L,v4⟩,⟨L,v3⟩,⟨L,v2⟩,⟨L,v1⟩] at ha
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  exact physical_no_first_other 3 qs p (by decide) hchain
    (by simp [qs]) hinit hwidth hnines

private theorem first_case_4 (L : Nat)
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
    (hnines : ∀ i,1≤i → i<4 → p i=9) : False := by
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
    change [initialCell 1 (r13 0) (r12 0),initialCell 0 (r12 0) (r11 0),initialCell 1 (r11 0) (r10 0),initialCell 0 (r10 0) (x 0),initialCell 1 (x 0) (y 0),initialCell 0 (y 0) (z 0),initialCell 0 (z 0) (w 0),initialCell 1 (w 0) (u 0),initialCell 1 (u 0) (v4 0),initialCell 0 (v4 0) (v3 0),initialCell 0 (v3 0) (v2 0),initialCell 0 (v2 0) (v1 0),initialCell 0 (v1 0) (p 0)]=Actual196AZeroTagTwoFourteenClock.initial 4
    rw [hp_r13.1,hp_r12.1,hp_r11.1,hp_r10.1,hx0,hy0,hz0,hb.base.hw,hb.base.hu,hb.base.h4,hb.base.h3,hb.base.h2,hb.base.h1,hb.base.hp]
    rfl
  have hwidth : ∀ a,a∈qs → 7≤a.width := by
    intro a ha
    change a∈[⟨L-5,r13⟩,⟨L-4,r12⟩,⟨L-4,r11⟩,⟨L-3,r10⟩,⟨L-3,x⟩,⟨L-2,y⟩,⟨L-2,z⟩,⟨L-2,w⟩,⟨L-1,u⟩,⟨L,v4⟩,⟨L,v3⟩,⟨L,v2⟩,⟨L,v1⟩] at ha
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  exact physical_no_first_other 4 qs p (by decide) hchain
    (by simp [qs]) hinit hwidth hnines

private theorem first_case_5 (L : Nat)
    (p v1 v2 v3 v4 u w z y x r13 r12 r11 r10 : Nat → Nat)
    (t : Nat) (e13 : Nat → Nat)
    (htime : 112≤t)
    (hcan13 : Canonical (orbit 196 t) e13 (L-5))
    (hrow13 : r13=columnSum e13 (L-5))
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
    (hnines : ∀ i,1≤i → i<4 → p i=9) (hreturn : p 4=16) : False := by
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
    change [initialCell 1 (r13 0) (r12 0),initialCell 0 (r12 0) (r11 0),initialCell 1 (r11 0) (r10 0),initialCell 0 (r10 0) (x 0),initialCell 1 (x 0) (y 0),initialCell 0 (y 0) (z 0),initialCell 0 (z 0) (w 0),initialCell 1 (w 0) (u 0),initialCell 1 (u 0) (v4 0),initialCell 0 (v4 0) (v3 0),initialCell 0 (v3 0) (v2 0),initialCell 0 (v2 0) (v1 0),initialCell 0 (v1 0) (p 0)]=Actual196AZeroTagTwoFourteenClock.initial 5
    rw [hp_r13.1,hp_r12.1,hp_r11.1,hp_r10.1,hx0,hy0,hz0,hb.base.hw,hb.base.hu,hb.base.h4,hb.base.h3,hb.base.h2,hb.base.h1,hb.base.hp]
    rfl
  have hwidth : ∀ a,a∈qs → 7≤a.width := by
    intro a ha
    change a∈[⟨L-5,r13⟩,⟨L-4,r12⟩,⟨L-4,r11⟩,⟨L-3,r10⟩,⟨L-3,x⟩,⟨L-2,y⟩,⟨L-2,z⟩,⟨L-2,w⟩,⟨L-1,u⟩,⟨L,v4⟩,⟨L,v3⟩,⟨L,v2⟩,⟨L,v1⟩] at ha
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  have hp13 : columnSum e13 (L-5) 0=16 ∧ columnSum e13 (L-5) 1=10 := by
    rw [← hrow13]
    exact hp_r13
  have hin : chainInput qs p=columnSum e13 (L-5) := by
    change r13=columnSum e13 (L-5)
    exact hrow13
  exact physical_no_first_extended 5 t (L-5) e13 qs p (by decide)
    htime hcan13 hp13 hchain hin hinit hwidth hnines hreturn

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

private theorem small_actual_deep (t L : Nat) (d : Nat → Nat)
    (ht : 102≤t) (hL : 13≤L)
    (hcan : Canonical (orbit 196 t) d (L-4))
    (hp : FourteenPrefix (columnSum d (L-4))) :
    (columnSum d (L-4) 1=7 ∧
      ∃ r12 r13 r14 : Nat → Nat,
        SevenRows L (columnSum d (L-4)) r12 r13 r14) ∨
    (columnSum d (L-4) 1=16 ∧
      ∃ r12 r13 e13 : Nat → Nat,
        Canonical (orbit 196 (t-2)) e13 (L-5) ∧
        r13=columnSum e13 (L-5) ∧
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
    refine ⟨h16,columnSum e (L-4),columnSum f (L-5),f,hf,rfl,?_⟩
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

private theorem small_eleventh_six (N z : Nat) (q : Nat → Nat)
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

theorem joined_tag_two_no_first (t L : Nat)
    (d e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat)
    (ht : 125≤t) (hL : 13≤L)
    (hjoined : Actual196AZeroTaggedClock.JoinedNine t L 2
      d e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (hhead : columnSum d L 0=16)
    (hnines : ∀ i,1≤i → i<4 → columnSum d L i=9)
    (hreturn : columnSum d L 4=16) : False := by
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
  have hdeep := small_actual_deep (t-11) L e11 (by omega) hL he11 h14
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
  have hcases := small_eleventh_six (L-4) (r10 2) r11 hp11
  rcases hcases with hc | hc | hc | hc | hc | hc
  · exact Actual196AZeroSixHeadActual.joined_tag_two_case_zero_impossible
      t L d e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 (by omega)
      hjoined hhead hnines he11 ⟨hc.2.1,hc.2.2⟩
  · rcases hdeep with hd | hd
    · exact False.elim ((by decide : ¬(16:Nat)=7) (hc.2.1.symm.trans hd.1))
    · obtain ⟨_h16,r12,r13,e13,he13,hr13,hd⟩ := hd
      exact first_case_1 L p v1 v2 v3 v4 u w z y x r13 r12 r11 r10
        (t-13) e13 (by omega)
        (by simpa only [show t-11-2=t-13 by omega] using he13)
        hr13 hL hb (hx10 hc.1)
        hd.a13 hd.c13 hd.p13 hd.l13
        hd.a12 hd.c12 hd.p12 hd.l12
        ha11 hc11 ⟨r110,hc.2.1,hc.2.2⟩ hs11
        ha10 hc10 ⟨r100,r101,hc.1⟩ hs10 hnines hreturn
  · rcases hdeep with hd | hd
    · exact False.elim ((by decide : ¬(16:Nat)=7) (hc.2.1.symm.trans hd.1))
    · obtain ⟨_h16,r12,r13,_e13,_he13,_hr13,hd⟩ := hd
      exact first_case_2 L p v1 v2 v3 v4 u w z y x r13 r12 r11 r10 hL hb (hx10 hc.1)
        hd.a13 hd.c13 hd.p13 hd.l13
        hd.a12 hd.c12 hd.p12 hd.l12
        ha11 hc11 ⟨r110,hc.2.1,hc.2.2⟩ hs11
        ha10 hc10 ⟨r100,r101,hc.1⟩ hs10 hnines
  · rcases hdeep with hd | hd
    · obtain ⟨_h7,r12,r13,r14,hd⟩ := hd
      exact first_case_3 L p v1 v2 v3 v4 u w z y x r14 r13 r12 r11 r10 hL hb (hx15 hc.1)
        hd.a14 hd.c14 hd.p14 hd.l14
        hd.a13 hd.c13 hd.p13 hd.l13
        hd.a12 hd.c12 hd.p12 hd.l12
        ha11 hc11 ⟨r110,hc.2.1,hc.2.2⟩ hs11
        ha10 hc10 ⟨r100,r101,hc.1⟩ hs10 hnines
    · exact False.elim ((by decide : ¬(7:Nat)=16) (hc.2.1.symm.trans hd.1))
  · rcases hdeep with hd | hd
    · exact False.elim ((by decide : ¬(16:Nat)=7) (hc.2.1.symm.trans hd.1))
    · obtain ⟨_h16,r12,r13,_e13,_he13,_hr13,hd⟩ := hd
      exact first_case_4 L p v1 v2 v3 v4 u w z y x r13 r12 r11 r10 hL hb (hx15 hc.1)
        hd.a13 hd.c13 hd.p13 hd.l13
        hd.a12 hd.c12 hd.p12 hd.l12
        ha11 hc11 ⟨r110,hc.2.1,hc.2.2⟩ hs11
        ha10 hc10 ⟨r100,r101,hc.1⟩ hs10 hnines
  · rcases hdeep with hd | hd
    · exact False.elim ((by decide : ¬(16:Nat)=7) (hc.2.1.symm.trans hd.1))
    · obtain ⟨_h16,r12,r13,e13,he13,hr13,hd⟩ := hd
      exact first_case_5 L p v1 v2 v3 v4 u w z y x r13 r12 r11 r10
        (t-13) e13 (by omega)
        (by simpa only [show t-11-2=t-13 by omega] using he13)
        hr13 hL hb (hx15 hc.1)
        hd.a13 hd.c13 hd.p13 hd.l13
        hd.a12 hd.c12 hd.p12 hd.l12
        ha11 hc11 ⟨r110,hc.2.1,hc.2.2⟩ hs11
        ha10 hc10 ⟨r100,r101,hc.1⟩ hs10 hnines hreturn

/-- The same actual A0 witnesses must use tag zero, with gap at most three.
This excludes tag two only; it is not an exclusion of the remaining tag-zero histories. -/
theorem actual_A0_tag_zero (t L m : Nat) (d : Nat → Nat)
    (ht : 129 ≤ t) (hm : 1 ≤ m) (hwide : 2 * m + 9 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m 0) :
    ∃ e f g h : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      Canonical (orbit 196 (t - 2)) f (L - 1) ∧
      Canonical (orbit 196 (t - 3)) g (L - 1) ∧
      Canonical (orbit 196 (t - 4)) h (L - 2) ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 ∧
      DecimalDigits.carry (columnSum g (L - 1)) (L - 1) = 0 ∧
      DecimalDigits.carry (columnSum h (L - 2)) (L - 2) = 1 ∧
      wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10 ∧
      wordPrefix (columnSum f (L - 1)) (m + 5) =
        Actual196AZeroNineRun.middleRow m 14 14 ∧
      columnSum h (L - 2) 0 = 16 ∧
      (∀ i, 1 ≤ i → i < m + 3 →
        columnSum h (L - 2) i = 9 ∧
        DecimalDigits.carry (columnSum h (L - 2)) (i + 1) = 1 ∧
        DecimalDigits.carry (columnSum h (L - 2)) (L - 2 - i) = 1 ∧
        DecimalDigits.carry (columnSum h (L - 2)) (L - 2 - 1 - i) = 1) ∧
      columnSum h (L - 2) (m + 3) = 16 ∧
      (∀ i, i < L → nextColumns (columnSum e L) L i = columnSum d L i) ∧
      (∀ i, i < L →
        nextColumns (columnSum f (L - 1)) (L - 1) i = columnSum e L i) ∧
      (∀ i, i < L - 1 →
        nextColumns (columnSum g (L - 1)) (L - 1) i = columnSum f (L - 1) i) ∧
      (∀ i, i < L - 1 →
        nextColumns (columnSum h (L - 2)) (L - 2) i = columnSum g (L - 1) i) ∧
      ∃ e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat,
        Actual196AZeroTaggedClock.JoinedNine (t-4) (L-2) 0 h e1 e2 e3 e4 e5 e6 e7 e8 e9 ∧
        m≤3 := by
  obtain ⟨e,f,g,h,he,hf,hg,hh,hce,hcf,hcg,hch,
    hsource,hrow,hh0,hrun,hreturn,hse,hsf,hsg,hsh,
    j,e1,e2,e3,e4,e5,e6,e7,e8,e9,hjoined,htags,hm3⟩ :=
    Actual196AZeroTagTwoSmallReturnActual.actual_A0_tag_two_gap_one t L m d
      (by omega) hm hwide hcan hp
  have hwidth : 28≤L-2 :=
    Actual196SmallPairPredecessors.canonical_late_width (t-4) (L-2) h
      (by omega) hh
  have hjzero : j=0 := by
    rcases htags with hz | ⟨rfl,hmone⟩
    · exact hz
    · have hr : columnSum h (L-2) 4=16 := by
        simpa only [hmone,Nat.reduceAdd] using hreturn
      exact False.elim (joined_tag_two_no_first (t-4) (L-2)
        h e1 e2 e3 e4 e5 e6 e7 e8 e9 (by omega) (by omega)
        hjoined hh0
        (fun i hi him => (hrun i hi (by omega)).1) hr)
  subst j
  exact ⟨e,f,g,h,he,hf,hg,hh,hce,hcf,hcg,hch,
    hsource,hrow,hh0,hrun,hreturn,hse,hsf,hsg,hsh,
    e1,e2,e3,e4,e5,e6,e7,e8,e9,hjoined,hm3⟩

#print axioms joined_tag_two_no_first
#print axioms actual_A0_tag_zero
end Actual196AZeroTagTwoFirstReturnActual
