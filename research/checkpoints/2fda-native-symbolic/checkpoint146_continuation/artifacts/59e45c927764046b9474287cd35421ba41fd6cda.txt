import P196.Actual196AZeroTagTwoFourteenActual
import P196.Actual196TwelveSixThreeBackward
import P196.Actual196AZeroSixHeadClock

/-! Same-canonical-row exclusion of the [14,7,3] eleventh ancestor.
The fourteen-row core is the existing case0. Only its genuine older
predecessors are added, and every physical cell uses that fixed row.
All finite enumeration is imported from SixHeadClock. -/

namespace Actual196AZeroSixHeadActual

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open Actual196AZeroEarlierInverse Actual196AZeroTagTwoPredecessor
open Actual196AZeroTagTwoEarlierGrowth Actual196FourteenBackwardSelector
open Actual196ThreeElevenPredecessor Actual196TwelveSixThreeBackward
open Actual196AZeroTagTwoFourteenClock Actual196AZeroTagTwoFourteenPhysical
open Actual196AZeroTagTwoFourteenActual

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem physical_no_three (j : Nat) (hj : j≤1)
    (r : Spec) (rs : List Spec) (q : Row) (qs : List Row)
    (out : Nat → Nat)
    (hs : Actual196AZeroSixHeadClock.spec j=r::rs)
    (hchain : PhysicalChain (r::rs) (q::qs) out)
    (hinit : physicalCells (r::rs) (q::qs) 1 =
      Actual196AZeroSixHeadClock.initial j)
    (hwidth : ∀ a, a∈q::qs → 4≤a.width)
    (hnines : ∀ i, 1≤i → i<4 → out i=9) : False := by
  let f := fun n => physicalCells (r::rs) (q::qs) (n+1)
  apply Actual196AZeroSixHeadClock.no_three_nines j hj f
  · exact hinit
  · intro n hn
    rw [hs]
    have hp := physical_next r rs q qs out (n+1) hchain (by omega)
      (fun a ha => by have hw := hwidth a ha; omega)
    simpa only [f,hnines (n+1) (by omega) (by omega)] using hp

/-- The existing case0 core cannot start at a late actual [12,8/17] row
and emit three nines. Its two exhaustive earlier-history branches are
the sixteen-row and seventeen-row certificates. -/
theorem canonical_case_zero_chain_no_three_nines
    (t N : Nat) (d : Nat → Nat) (qs : List Row) (out : Nat → Nat)
    (ht : 101≤t) (hN : 5≤N)
    (hcan : Canonical (orbit 196 t) d N)
    (hp : columnSum d N 0=12 ∧
      (columnSum d N 1=8 ∨ columnSum d N 1=17))
    (hchain : PhysicalChain (Actual196AZeroTagTwoFourteenClock.spec 0)
      (⟨N,columnSum d N⟩::qs) out)
    (hinit : physicalCells (Actual196AZeroTagTwoFourteenClock.spec 0)
      (⟨N,columnSum d N⟩::qs) 1 =
        Actual196AZeroTagTwoFourteenClock.initial 0)
    (hwidth : ∀ a, a∈⟨N,columnSum d N⟩::qs → 4≤a.width)
    (hnines : ∀ i, 1≤i → i<4 → out i=9) : False := by
  obtain ⟨e15,he15,hc15,h150,h151,hs15⟩ :=
    actual_twelve_before t N d ht (by omega) hcan hp
  let r14 := columnSum d N
  let r15 := columnSum e15 N
  have ha15 : Admissible N r15 := canonical_admissible _ _ _ he15
  have hi15 : physicalCell r15 N 0 1=⟨0,0,0⟩ := by
    have hi := physical_initial_cell r15 N 0 6 12 ha15
      (Or.inl rfl) hc15 h150 ((hs15 0 (by omega)).trans hp.1)
    simpa [initialCell] using hi
  obtain ⟨e16,K,he16,hcases,hs16⟩ :=
    actual_six_eight_before (t-1) N e15 (by omega) (by omega)
      he15 ⟨h150,h151⟩
  rcases hcases with ⟨hK,hc16,h160,h161⟩ | ⟨hK,hc16,h160⟩
  · subst K
    let r16 := columnSum e16 N
    have ha16 : Admissible N r16 := canonical_admissible _ _ _ he16
    obtain ⟨e17,he17,hc17,h170,hs17⟩ :=
      actual_three_four_before (t-1-1) N e16 (by omega) (by omega)
        he16 ⟨h160,h161⟩
    let r17 := columnSum e17 (N-1)
    have ha17 : Admissible (N-1) r17 := canonical_admissible _ _ _ he17
    let allRows : List Row :=
      ⟨N-1,r17⟩::⟨N,r16⟩::⟨N,r15⟩::⟨N,r14⟩::qs
    have hchain' : PhysicalChain (Actual196AZeroSixHeadClock.spec 1)
        allRows out := by
      refine ⟨fit_one_api (N-1) 1 12 r17 ha17
        (Or.inr rfl) hc17 h170,?_,?_⟩
      · intro i hi
        exact hs17 i (by dsimp only at hi; omega)
      refine ⟨fit_two_api N 0 3 4 r16 ha16
        (Or.inl rfl) hc16 h160 h161,?_,?_⟩
      · intro i hi
        exact hs16 i (by dsimp only at hi; omega)
      refine ⟨fit_two_api N 0 6 8 r15 ha15
        (Or.inl rfl) hc15 h150 h151,?_,?_⟩
      · intro i hi
        exact hs15 i (by dsimp only at hi; omega)
      exact hchain
    have hi16 : physicalCell r16 N 0 1=⟨0,0,0⟩ := by
      have hi := physical_initial_cell r16 N 0 3 6 ha16
        (Or.inl rfl) hc16 h160 ((hs16 0 (by omega)).trans h150)
      simpa [initialCell] using hi
    have hi17 : physicalCell r17 (N-1) 1 1=⟨12,1,1⟩ := by
      have hi := physical_initial_cell r17 (N-1) 1 12 3 ha17
        (Or.inr rfl) hc17 h170 ((hs17 0 (by omega)).trans h160)
      simpa [initialCell] using hi
    have hinit' : physicalCells (Actual196AZeroSixHeadClock.spec 1)
        allRows 1=Actual196AZeroSixHeadClock.initial 1 := by
      change physicalCell r17 (N-1) 1 1 ::
        physicalCell r16 N 0 1 :: physicalCell r15 N 0 1 ::
        physicalCells (Actual196AZeroTagTwoFourteenClock.spec 0)
          (⟨N,r14⟩::qs) 1=Actual196AZeroSixHeadClock.initial 1
      rw [hi17,hi16,hi15,hinit]
      rfl
    refine physical_no_three 1 (by decide) _ _ _ _ out rfl
      hchain' hinit' ?_ hnines
    intro a ha
    change a∈⟨N-1,r17⟩::⟨N,r16⟩::⟨N,r15⟩::⟨N,r14⟩::qs at ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | rfl | rfl | rfl | ha
    · dsimp only
      omega
    · dsimp only
      omega
    · dsimp only
      omega
    · dsimp only
      omega
    · exact hwidth a (by simp only [List.mem_cons]; exact Or.inr ha)
  · have hKeq : K=N-1 := by omega
    subst K
    let r16 := columnSum e16 (N-1)
    have ha16 : Admissible (N-1) r16 := canonical_admissible _ _ _ he16
    let allRows : List Row := ⟨N-1,r16⟩::⟨N,r15⟩::⟨N,r14⟩::qs
    have hchain' : PhysicalChain (Actual196AZeroSixHeadClock.spec 0)
        allRows out := by
      refine ⟨fit_one_api (N-1) 1 15 r16 ha16
        (Or.inr rfl) hc16 h160,?_,?_⟩
      · intro i hi
        exact hs16 i (by dsimp only at hi; omega)
      refine ⟨fit_two_api N 0 6 8 r15 ha15
        (Or.inl rfl) hc15 h150 h151,?_,?_⟩
      · intro i hi
        exact hs15 i (by dsimp only at hi; omega)
      exact hchain
    have hi16 : physicalCell r16 (N-1) 1 1=⟨15,1,1⟩ := by
      have hi := physical_initial_cell r16 (N-1) 1 15 6 ha16
        (Or.inr rfl) hc16 h160 ((hs16 0 (by omega)).trans h150)
      simpa [initialCell] using hi
    have hinit' : physicalCells (Actual196AZeroSixHeadClock.spec 0)
        allRows 1=Actual196AZeroSixHeadClock.initial 0 := by
      change physicalCell r16 (N-1) 1 1 :: physicalCell r15 N 0 1 ::
        physicalCells (Actual196AZeroTagTwoFourteenClock.spec 0)
          (⟨N,r14⟩::qs) 1=Actual196AZeroSixHeadClock.initial 0
      rw [hi16,hi15,hinit]
      rfl
    refine physical_no_three 0 (by decide) _ _ _ _ out rfl
      hchain' hinit' ?_ hnines
    intro a ha
    change a∈⟨N-1,r16⟩::⟨N,r15⟩::⟨N,r14⟩::qs at ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | rfl | rfl | ha
    · dsimp only
      omega
    · dsimp only
      omega
    · dsimp only
      omega
    · exact hwidth a (by simp only [List.mem_cons]; exact Or.inr ha)

/-- The [14,7,3] eleventh row, with the original case0 links, is
incompatible with three nines. The e12/e13/e14 witnesses remain canonical
until the earlier six-head selector has been applied. -/
theorem actual_case_zero_no_three_nines (t L : Nat) (d11 : Nat → Nat)
    (p v1 v2 v3 v4 u w z y x r10 : Nat → Nat)
    (ht : 104≤t) (hL : 10≤L)
    (hcan : Canonical (orbit 196 t) d11 (L-4))
    (hb : Actual196AZeroTaggedClock.NineRows 2 L p v1 v2 v3 v4 u w z y x)
    (hx : x 2=2)
    (ha10 : Admissible (L-3) r10)
    (hc10 : carry r10 (L-3)=0)
    (hp10 : r10 0=5 ∧ r10 1=12 ∧ r10 2=10)
    (hs10 : ∀ i, i<L-3 → nextColumns r10 (L-3) i=x i)
    (hc11 : carry (columnSum d11 (L-4)) (L-4)=1)
    (hp11 : columnSum d11 (L-4) 0=14 ∧
      columnSum d11 (L-4) 1=7 ∧ columnSum d11 (L-4) 2=3)
    (hs11 : ∀ i, i<L-3 →
      nextColumns (columnSum d11 (L-4)) (L-4) i=r10 i)
    (hnines : ∀ i, 1≤i → i<4 → p i=9) : False := by
  let r11 := columnSum d11 (L-4)
  obtain ⟨e12,e13,K,he12,he13,hc12,hpe,hpf,hwidth,hs12,hs13⟩ :=
    actual_fourteen_two_before t (L-4) d11 (by omega) (by omega)
      hcan ⟨hp11.1,Or.inl hp11.2.1⟩
  have hK : K=L-4 := by
    rcases hwidth with ⟨_h7,hK⟩ | ⟨h16,_hK⟩
    · exact hK
    · have h7 := hp11.2.1
      omega
  subst K
  have h12second : columnSum e12 (L-4) 1=3 := by
    rcases hpe.2.2.2.2 with ⟨_hu,h3,_hr⟩ | ⟨hu,_h8,_hr⟩
    · exact h3
    · have h7 := hp11.2.1
      omega
  have h13prefix : carry (columnSum e13 (L-4)) (L-4)=0 ∧
      columnSum e13 (L-4) 0=3 ∧ columnSum e13 (L-4) 1=11 := by
    rcases hpf with h3 | h8
    · exact ⟨h3.2.1,h3.2.2.1,h3.2.2.2.1⟩
    · have h8' := h8.1
      omega
  obtain ⟨e14,he14,hc14,hgp14,hs14⟩ :=
    actual_three_eleven_before (t-2) (L-4) e13
      (by omega) (by omega) he13 h13prefix.2
  rw [show L-4-1=L-5 by omega] at he14 hc14 hgp14 hs14
  rw [show t-2-1=t-3 by omega] at he14
  let r12 := columnSum e12 (L-4)
  let r13 := columnSum e13 (L-4)
  let r14 := columnSum e14 (L-5)
  have ha11 : Admissible (L-4) r11 := canonical_admissible _ _ _ hcan
  have ha12 : Admissible (L-4) r12 := canonical_admissible _ _ _ he12
  have ha13 : Admissible (L-4) r13 := canonical_admissible _ _ _ he13
  have ha14 : Admissible (L-5) r14 := canonical_admissible _ _ _ he14
  have hp12 : r12 0=7 ∧ r12 1=3 := ⟨hpe.1,h12second⟩
  have hp13 : r13 0=3 ∧ r13 1=11 := h13prefix.2
  have hp14 : r14 0=12 ∧ (r14 1=8 ∨ r14 1=17) := by
    refine ⟨hgp14.1,?_⟩
    rcases hgp14.2.2 with h8 | h17
    · exact Or.inl h8.1
    · exact Or.inr h17.1
  let qs : List Row :=
    ⟨L-5,r14⟩::⟨L-4,r13⟩::⟨L-4,r12⟩::⟨L-4,r11⟩::⟨L-3,r10⟩::
      tailRows_api L v1 v2 v3 v4 u w z y x
  have htail := tail_chain_api L 2 p v1 v2 v3 v4 u w z y x hb hx
  have hchain : PhysicalChain (Actual196AZeroTagTwoFourteenClock.spec 0)
      qs p := by
    refine ⟨fit_one_api (L-5) 1 12 r14 ha14
      (Or.inr rfl) hc14 hp14.1,?_,?_⟩
    · intro i hi
      exact hs14 i (by dsimp only at hi; omega)
    refine ⟨fit_two_api (L-4) 0 3 11 r13 ha13
      (Or.inl rfl) h13prefix.1 hp13.1 hp13.2,?_,?_⟩
    · intro i hi
      exact hs13 i (by dsimp only at hi; omega)
    refine ⟨fit_two_api (L-4) 0 7 3 r12 ha12
      (Or.inl rfl) hc12 hp12.1 hp12.2,?_,?_⟩
    · intro i hi
      exact hs12 i (by dsimp only at hi; omega)
    refine ⟨fit_three_api (L-4) 1 14 7 3 r11 ha11
      (Or.inr rfl) hc11 hp11.1 hp11.2.1 hp11.2.2,?_,?_⟩
    · intro i hi
      exact hs11 i (by dsimp only at hi; omega)
    refine ⟨fit_three_api (L-3) 0 5 12 10 r10 ha10
      (Or.inl rfl) hc10 hp10.1 hp10.2.1 hp10.2.2,?_,?_⟩
    · intro i hi
      exact hs10 i (by dsimp only at hi; omega)
    exact htail
  have hinit : physicalCells (Actual196AZeroTagTwoFourteenClock.spec 0)
      qs 1=Actual196AZeroTagTwoFourteenClock.initial 0 := by
    rw [physical_initials_api _ _ _ hchain]
    change [initialCell 1 (r14 0) (r13 0),
      initialCell 0 (r13 0) (r12 0),initialCell 0 (r12 0) (r11 0),
      initialCell 1 (r11 0) (r10 0),initialCell 0 (r10 0) (x 0),
      initialCell 1 (x 0) (y 0),initialCell 0 (y 0) (z 0),
      initialCell 0 (z 0) (w 0),initialCell 1 (w 0) (u 0),
      initialCell 1 (u 0) (v4 0),initialCell 0 (v4 0) (v3 0),
      initialCell 0 (v3 0) (v2 0),initialCell 0 (v2 0) (v1 0),
      initialCell 0 (v1 0) (p 0)] =
        Actual196AZeroTagTwoFourteenClock.initial 0
    have hr11zero : r11 0=14 := hp11.1
    rw [hp14.1,hp13.1,hp12.1,hr11zero,hp10.1,
      hb.upper.px.1,hb.upper.py.1,hb.upper.pz.1,
      hb.base.hw,hb.base.hu,hb.base.h4,hb.base.h3,
      hb.base.h2,hb.base.h1,hb.base.hp]
    rfl
  have hwidth' : ∀ a, a∈qs → 4≤a.width := by
    intro a ha
    change a∈[⟨L-5,r14⟩,⟨L-4,r13⟩,⟨L-4,r12⟩,⟨L-4,r11⟩,
      ⟨L-3,r10⟩,⟨L-3,x⟩,⟨L-2,y⟩,⟨L-2,z⟩,⟨L-2,w⟩,
      ⟨L-1,u⟩,⟨L,v4⟩,⟨L,v3⟩,⟨L,v2⟩,⟨L,v1⟩] at ha
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  exact canonical_case_zero_chain_no_three_nines (t-3) (L-5) e14
    (⟨L-4,r13⟩::⟨L-4,r12⟩::⟨L-4,r11⟩::⟨L-3,r10⟩::
      tailRows_api L v1 v2 v3 v4 u w z y x)
    p (by omega) (by omega) he14 hp14 hchain hinit hwidth' hnines

/-- In a fixed actual tag2 history with three nines, its canonical
eleventh ancestor cannot have second/third coefficients [7,3].
No additional width assumption is needed: the accepted numerical
width bound is applied to that same canonical ancestor. -/
theorem joined_tag_two_case_zero_impossible (t L : Nat)
    (d e1 e2 e3 e4 e5 e6 e7 e8 e9 d11 : Nat → Nat)
    (ht : 115≤t)
    (hjoined : Actual196AZeroTaggedClock.JoinedNine t L 2
      d e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (hhead : columnSum d L 0=16)
    (hnines : ∀ i, 1≤i → i<4 → columnSum d L i=9)
    (hcan11 : Canonical (orbit 196 (t-11)) d11 (L-4))
    (hcase : columnSum d11 (L-4) 1=7 ∧
      columnSum d11 (L-4) 2=3) : False := by
  obtain ⟨eW,W,heW,hlo,_hhi⟩ := numeric196_width_bounds (t-11)
  have hW := (SevenColumnKernel.PalindromeBridge.canonical_unique hcan11 heW).1
  have hL : 10≤L := by omega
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
  obtain ⟨e10,f11,he10,he11,hc10,hc11,hp10,hp11,hs10,hs11⟩ :=
    actual_tag_two_two_before (t-9) (L-3) e9 (by omega) (by omega) he9c hp9c
  rw [show L-3-1=L-4 by omega] at he11 hc11 hp11 hs11
  rw [show t-9-2=t-11 by omega] at he11
  let r10 := columnSum e10 (L-3)
  let r11 := columnSum f11 (L-4)
  change carry r10 (L-3)=0 at hc10
  change carry r11 (L-4)=1 at hc11
  change TenthPorts r10 (L-3) (x 2) at hp10
  change EleventhPorts r11 (L-4) (r10 2) at hp11
  change (∀ i, i<L-3 → nextColumns r10 (L-3) i=x i) at hs10
  change (∀ i, i<L-3 → nextColumns r11 (L-4) i=r10 i) at hs11
  have hdigits := (SevenColumnKernel.PalindromeBridge.canonical_unique he11 hcan11).2
  have hsame (i : Nat) (hi : i<L-4) :
      r11 i=columnSum d11 (L-4) i := by
    change f11 i+f11 (L-4-1-i)=d11 i+d11 (L-4-1-i)
    rw [hdigits i hi,hdigits (L-4-1-i) (by omega)]
  have h7 : r11 1=7 := (hsame 1 (by omega)).trans hcase.1
  have h3 : r11 2=3 := (hsame 2 (by omega)).trans hcase.2
  have h10 : r10 2=10 := by
    rcases hp11.2.2.2 with ⟨h10,_hlo⟩ | ⟨_h15,hhi⟩
    · exact h10
    · rcases hhi with ⟨h8,_hc3,_hr2⟩ | ⟨_h16,h17,_hc3,_hr2⟩ <;> omega
  obtain ⟨r100,r101,_hc1,_hc2,_hc3,_hr1,_hr2,hxthird⟩ := hp10
  have hx2 : x 2=2 := by
    rcases hxthird with ⟨h2,_h10,_hc⟩ | ⟨_h11,h15,_hc⟩
    · exact h2
    · omega
  have ha10 : Admissible (L-3) r10 := canonical_admissible _ _ _ he10
  exact actual_case_zero_no_three_nines (t-11) L f11
    p v1 v2 v3 v4 u w z y x r10 (by omega) hL he11 hb hx2
    ha10 hc10 ⟨r100,r101,h10⟩ hs10 hc11 ⟨hp11.1,h7,h3⟩ hs11 hnines

#print axioms canonical_case_zero_chain_no_three_nines
#print axioms actual_case_zero_no_three_nines
#print axioms joined_tag_two_case_zero_impossible

end Actual196AZeroSixHeadActual
