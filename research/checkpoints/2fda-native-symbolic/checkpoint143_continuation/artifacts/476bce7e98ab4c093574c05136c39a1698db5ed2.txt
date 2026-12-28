import P196.Actual196AZeroTagTwoFourteenPhysical
import P196.Actual196AZeroTagTwoFourteenClock
import P196.Actual196AZeroTaggedClock
import P196.Actual196AZeroTagTwoEarlierGrowth
import P196.Actual196FourteenBackwardSelector
import P196.Actual196ThreeElevenPredecessor

/-! Same-row interpretation of the fourteen-row finite obstruction.
The oldest predecessors are selected from the actual orbit, with their
canonical widths and full ordinary addition links retained. -/

namespace Actual196AZeroTagTwoFourteenActual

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

private theorem fit_one (N g a : Nat) (q : Nat → Nat)
    (ha : Admissible N q) (hg : g=0 ∨ g=1)
    (hc : carry q N=g) (h0 : q 0=a) :
    Compatible ⟨g,[a]⟩ ⟨N,q⟩ := by
  refine ⟨ha,hg,hc,?_⟩
  intro i _hi
  cases i with
  | zero => exact h0
  | succ i => simp [PrefixOK]

private theorem fit_two (N g a b : Nat) (q : Nat → Nat)
    (ha : Admissible N q) (hg : g=0 ∨ g=1)
    (hc : carry q N=g) (h0 : q 0=a) (h1 : q 1=b) :
    Compatible ⟨g,[a,b]⟩ ⟨N,q⟩ := by
  refine ⟨ha,hg,hc,?_⟩
  intro i _hi
  cases i with
  | zero => exact h0
  | succ i =>
      cases i with
      | zero => exact h1
      | succ i => simp [PrefixOK]

private theorem fit_three (N g a b c : Nat) (q : Nat → Nat)
    (ha : Admissible N q) (hg : g=0 ∨ g=1)
    (hc : carry q N=g) (h0 : q 0=a) (h1 : q 1=b) (h2 : q 2=c) :
    Compatible ⟨g,[a,b,c]⟩ ⟨N,q⟩ := by
  refine ⟨ha,hg,hc,?_⟩
  intro i _hi
  cases i with
  | zero => exact h0
  | succ i =>
      cases i with
      | zero => exact h1
      | succ i =>
          cases i with
          | zero => exact h2
          | succ i => simp [PrefixOK]

private def headCells : List Spec → List Row → (Nat → Nat) → List Cell
  | [], [], _ => []
  | r::rs, q::qs, out =>
      initialCell r.grow (q.coefficients 0) (chainInput qs out 0) ::
        headCells rs qs out
  | _, _, _ => []

private theorem physical_initials (rs : List Spec) (qs : List Row)
    (out : Nat → Nat) (h : PhysicalChain rs qs out) :
    physicalCells rs qs 1 = headCells rs qs out := by
  induction rs generalizing qs with
  | nil =>
      cases qs with
      | nil => rfl
      | cons q qs => cases h
  | cons r rs ih =>
      cases qs with
      | nil => cases h
      | cons q qs =>
          rcases h with ⟨hfit,hlink,hrest⟩
          have h0 : 0 < q.width+r.grow := by
            have hw := hfit.1.1
            omega
          have hi := physical_initial_cell q.coefficients q.width r.grow
            (q.coefficients 0) (chainInput qs out 0)
            hfit.1 hfit.2.1 hfit.2.2.1 rfl (hlink 0 h0)
          change physicalCell q.coefficients q.width r.grow 1 ::
              physicalCells rs qs 1 =
            initialCell r.grow (q.coefficients 0) (chainInput qs out 0) ::
              headCells rs qs out
          rw [hi,ih qs hrest]

private theorem physical_no_seventh (j : Nat) (hj : j≤5)
    (r : Spec) (rs : List Spec) (q : Row) (qs : List Row)
    (out : Nat → Nat) (hs : Actual196AZeroTagTwoFourteenClock.spec j=r::rs)
    (hchain : PhysicalChain (r::rs) (q::qs) out)
    (hinit : physicalCells (r::rs) (q::qs) 1 =
      Actual196AZeroTagTwoFourteenClock.initial j)
    (hwidth : ∀ a, a∈q::qs → 8≤a.width)
    (hnines : ∀ i, 1≤i → i<7 → out i=9) (hreturn : out 7=16) : False := by
  let f := fun n => physicalCells (r::rs) (q::qs) (n+1)
  have hstep (i : Nat) (hi : 0<i) (hi7 : i≤7) :=
    physical_next r rs q qs out i hchain hi
      (fun a ha => by have hw := hwidth a ha; omega)
  apply Actual196AZeroTagTwoFourteenClock.no_seventh_return j hj f
  · exact hinit
  · intro n hn
    rw [hs]
    have hp := hstep (n+1) (by omega) (by omega)
    simpa only [f,hnines (n+1) (by omega) (by omega)] using hp
  · rw [hs]
    have hp := hstep 7 (by decide) (by decide)
    simpa only [f,Nat.reduceAdd,hreturn] using hp

private def tailSpecs (a : Nat) : List Spec :=
  [⟨1,[11,5,a]⟩,⟨0,[2,7,7]⟩,⟨0,[4,14,15]⟩,
    ⟨1,[9]⟩,⟨1,[10]⟩,⟨0,[1]⟩,⟨0,[2]⟩,⟨0,[4]⟩,⟨0,[8]⟩]

private def tailRows (L : Nat)
    (v1 v2 v3 v4 u w z y x : Nat → Nat) : List Row :=
  [⟨L-3,x⟩,⟨L-2,y⟩,⟨L-2,z⟩,⟨L-2,w⟩,⟨L-1,u⟩,
    ⟨L,v4⟩,⟨L,v3⟩,⟨L,v2⟩,⟨L,v1⟩]

private theorem tail_chain (L a : Nat)
    (p v1 v2 v3 v4 u w z y x : Nat → Nat)
    (h : Actual196AZeroTaggedClock.NineRows 2 L p v1 v2 v3 v4 u w z y x)
    (hx : x 2=a) :
    PhysicalChain (tailSpecs a) (tailRows L v1 v2 v3 v4 u w z y x) p := by
  have hL := h.base.width
  have wx : L-2-eighthGrowth 2-ninthGrowth 2=L-3 := by
    change L-2-0-1=L-3
    omega
  have wy : L-2-eighthGrowth 2=L-2 := by
    change L-2-0=L-2
    rfl
  have ax := h.upper.ax
  have ay := h.upper.ay
  have cx := h.upper.cx
  have cy := h.upper.cy
  have xy := h.upper.xy
  have yz := h.upper.yz
  rw [wx] at ax cx xy
  rw [wy] at ay cy xy yz
  have px : x 0=11 ∧ x 1=5 ∧ (x 2=2 ∨ x 2=11) := h.upper.px
  have py : y 0=2 ∧ y 1=7 ∧ y 2=7 := h.upper.py
  have z1 : z 1=14 := h.upper.second
  refine ⟨fit_three (L-3) 1 11 5 a x ax (Or.inr rfl) cx
    px.1 px.2.1 hx,?_,?_⟩
  · intro i hi
    change i < (L - 3) + 1 at hi
    exact xy i (by omega)
  refine ⟨fit_three (L-2) 0 2 7 7 y ay (Or.inl rfl) cy
    py.1 py.2.1 py.2.2,?_,?_⟩
  · intro i hi
    change i < (L - 2) + 0 at hi
    exact yz i (by omega)
  refine ⟨fit_three (L-2) 0 4 14 15 z h.upper.az (Or.inl rfl)
    h.upper.cz h.upper.pz.1 z1 h.upper.pz.2.1,?_,?_⟩
  · intro i hi
    change i < (L - 2) + 0 at hi
    exact h.upper.zw i (by omega)
  refine ⟨fit_one (L-2) 1 9 w h.base.aw (Or.inr rfl)
    h.base.cw h.base.hw,?_,?_⟩
  · intro i hi
    change i < (L - 2) + 1 at hi
    exact h.base.wu i (by omega)
  refine ⟨fit_one (L-1) 1 10 u h.base.au (Or.inr rfl)
    h.base.cu h.base.hu,?_,?_⟩
  · intro i hi
    change i < (L - 1) + 1 at hi
    exact h.base.u4 i (by omega)
  refine ⟨fit_one L 0 1 v4 h.base.a4 (Or.inl rfl)
    h.base.c4 h.base.h4,?_,?_⟩
  · intro i hi
    change i < (L) + 0 at hi
    exact h.base.v43 i (by omega)
  refine ⟨fit_one L 0 2 v3 h.base.a3 (Or.inl rfl)
    h.base.c3 h.base.h3,?_,?_⟩
  · intro i hi
    change i < (L) + 0 at hi
    exact h.base.v32 i (by omega)
  refine ⟨fit_one L 0 4 v2 h.base.a2 (Or.inl rfl)
    h.base.c2 h.base.h2,?_,?_⟩
  · intro i hi
    change i < (L) + 0 at hi
    exact h.base.v21 i (by omega)
  refine ⟨fit_one L 0 8 v1 h.base.a1 (Or.inl rfl)
    h.base.c1 h.base.h1,?_,True.intro⟩
  intro i hi
  change i < (L) + 0 at hi
  exact h.base.v1p i (by omega)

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
    (hnines : ∀ i, 1≤i → i<7 → p i=9) (hreturn : p 7=16) : False := by
  let qs : List Row :=
    ⟨L-5,r14⟩::⟨L-4,r13⟩::⟨L-4,r12⟩::⟨L-4,r11⟩::⟨L-3,r10⟩::tailRows L v1 v2 v3 v4 u w z y x
  have ht := tail_chain L 2 p v1 v2 v3 v4 u w z y x hb hx
  have hchain : PhysicalChain (Actual196AZeroTagTwoFourteenClock.spec 0) qs p := by
    refine ⟨fit_one (L-5) 1 12 r14 ha_r14
      (Or.inr rfl) hc_r14 hp_r14,?_,?_⟩
    · intro i hi
      change i < (L - 5) + 1 at hi
      exact hl_r14 i (by omega)
    refine ⟨fit_two (L-4) 0 3 11 r13 ha_r13
      (Or.inl rfl) hc_r13 hp_r13.1 hp_r13.2,?_,?_⟩
    · intro i hi
      change i < (L - 4) + 0 at hi
      exact hl_r13 i (by omega)
    refine ⟨fit_two (L-4) 0 7 3 r12 ha_r12
      (Or.inl rfl) hc_r12 hp_r12.1 hp_r12.2,?_,?_⟩
    · intro i hi
      change i < (L - 4) + 0 at hi
      exact hl_r12 i (by omega)
    refine ⟨fit_three (L-4) 1 14 7 3 r11 ha_r11
      (Or.inr rfl) hc_r11 hp_r11.1 hp_r11.2.1 hp_r11.2.2,?_,?_⟩
    · intro i hi
      change i < (L - 4) + 1 at hi
      exact hl_r11 i (by omega)
    refine ⟨fit_three (L-3) 0 5 12 10 r10 ha_r10
      (Or.inl rfl) hc_r10 hp_r10.1 hp_r10.2.1 hp_r10.2.2,?_,?_⟩
    · intro i hi
      change i < (L - 3) + 0 at hi
      exact hl_r10 i (by omega)
    exact ht
  have hx0 : x 0=11 := hb.upper.px.1
  have hy0 : y 0=2 := hb.upper.py.1
  have hz0 : z 0=4 := hb.upper.pz.1
  have hinit : physicalCells (Actual196AZeroTagTwoFourteenClock.spec 0) qs 1 =
      Actual196AZeroTagTwoFourteenClock.initial 0 := by
    rw [physical_initials _ _ _ hchain]
    simp [headCells,qs,tailRows,chainInput,initialCell,
      Actual196AZeroTagTwoFourteenClock.spec,Actual196AZeroTagTwoFourteenClock.initial,
      hp_r14,hp_r13.1,hp_r12.1,hp_r11.1,hp_r10.1,hx0,hy0,hz0,
      hb.base.hw,hb.base.hu,hb.base.h4,hb.base.h3,hb.base.h2,hb.base.h1,hb.base.hp]
  refine physical_no_seventh 0 (by decide) _ _ _ _ p rfl hchain hinit ?_ hnines hreturn
  intro a ha
  dsimp only [qs,tailRows] at ha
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
    (hnines : ∀ i, 1≤i → i<7 → p i=9) (hreturn : p 7=16) : False := by
  let qs : List Row :=
    ⟨L-5,r13⟩::⟨L-4,r12⟩::⟨L-4,r11⟩::⟨L-3,r10⟩::tailRows L v1 v2 v3 v4 u w z y x
  have ht := tail_chain L 2 p v1 v2 v3 v4 u w z y x hb hx
  have hchain : PhysicalChain (Actual196AZeroTagTwoFourteenClock.spec 1) qs p := by
    refine ⟨fit_two (L-5) 1 16 10 r13 ha_r13
      (Or.inr rfl) hc_r13 hp_r13.1 hp_r13.2,?_,?_⟩
    · intro i hi
      change i < (L - 5) + 1 at hi
      exact hl_r13 i (by omega)
    refine ⟨fit_two (L-4) 0 7 8 r12 ha_r12
      (Or.inl rfl) hc_r12 hp_r12.1 hp_r12.2,?_,?_⟩
    · intro i hi
      change i < (L - 4) + 0 at hi
      exact hl_r12 i (by omega)
    refine ⟨fit_three (L-4) 1 14 16 3 r11 ha_r11
      (Or.inr rfl) hc_r11 hp_r11.1 hp_r11.2.1 hp_r11.2.2,?_,?_⟩
    · intro i hi
      change i < (L - 4) + 1 at hi
      exact hl_r11 i (by omega)
    refine ⟨fit_three (L-3) 0 5 12 10 r10 ha_r10
      (Or.inl rfl) hc_r10 hp_r10.1 hp_r10.2.1 hp_r10.2.2,?_,?_⟩
    · intro i hi
      change i < (L - 3) + 0 at hi
      exact hl_r10 i (by omega)
    exact ht
  have hx0 : x 0=11 := hb.upper.px.1
  have hy0 : y 0=2 := hb.upper.py.1
  have hz0 : z 0=4 := hb.upper.pz.1
  have hinit : physicalCells (Actual196AZeroTagTwoFourteenClock.spec 1) qs 1 =
      Actual196AZeroTagTwoFourteenClock.initial 1 := by
    rw [physical_initials _ _ _ hchain]
    simp [headCells,qs,tailRows,chainInput,initialCell,
      Actual196AZeroTagTwoFourteenClock.spec,Actual196AZeroTagTwoFourteenClock.initial,
      hp_r13.1,hp_r12.1,hp_r11.1,hp_r10.1,hx0,hy0,hz0,
      hb.base.hw,hb.base.hu,hb.base.h4,hb.base.h3,hb.base.h2,hb.base.h1,hb.base.hp]
  refine physical_no_seventh 1 (by decide) _ _ _ _ p rfl hchain hinit ?_ hnines hreturn
  intro a ha
  dsimp only [qs,tailRows] at ha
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
    (hnines : ∀ i, 1≤i → i<7 → p i=9) (hreturn : p 7=16) : False := by
  let qs : List Row :=
    ⟨L-5,r13⟩::⟨L-4,r12⟩::⟨L-4,r11⟩::⟨L-3,r10⟩::tailRows L v1 v2 v3 v4 u w z y x
  have ht := tail_chain L 2 p v1 v2 v3 v4 u w z y x hb hx
  have hchain : PhysicalChain (Actual196AZeroTagTwoFourteenClock.spec 2) qs p := by
    refine ⟨fit_two (L-5) 1 16 10 r13 ha_r13
      (Or.inr rfl) hc_r13 hp_r13.1 hp_r13.2,?_,?_⟩
    · intro i hi
      change i < (L - 5) + 1 at hi
      exact hl_r13 i (by omega)
    refine ⟨fit_two (L-4) 0 7 8 r12 ha_r12
      (Or.inl rfl) hc_r12 hp_r12.1 hp_r12.2,?_,?_⟩
    · intro i hi
      change i < (L - 4) + 0 at hi
      exact hl_r12 i (by omega)
    refine ⟨fit_three (L-4) 1 14 16 12 r11 ha_r11
      (Or.inr rfl) hc_r11 hp_r11.1 hp_r11.2.1 hp_r11.2.2,?_,?_⟩
    · intro i hi
      change i < (L - 4) + 1 at hi
      exact hl_r11 i (by omega)
    refine ⟨fit_three (L-3) 0 5 12 10 r10 ha_r10
      (Or.inl rfl) hc_r10 hp_r10.1 hp_r10.2.1 hp_r10.2.2,?_,?_⟩
    · intro i hi
      change i < (L - 3) + 0 at hi
      exact hl_r10 i (by omega)
    exact ht
  have hx0 : x 0=11 := hb.upper.px.1
  have hy0 : y 0=2 := hb.upper.py.1
  have hz0 : z 0=4 := hb.upper.pz.1
  have hinit : physicalCells (Actual196AZeroTagTwoFourteenClock.spec 2) qs 1 =
      Actual196AZeroTagTwoFourteenClock.initial 2 := by
    rw [physical_initials _ _ _ hchain]
    simp [headCells,qs,tailRows,chainInput,initialCell,
      Actual196AZeroTagTwoFourteenClock.spec,Actual196AZeroTagTwoFourteenClock.initial,
      hp_r13.1,hp_r12.1,hp_r11.1,hp_r10.1,hx0,hy0,hz0,
      hb.base.hw,hb.base.hu,hb.base.h4,hb.base.h3,hb.base.h2,hb.base.h1,hb.base.hp]
  refine physical_no_seventh 2 (by decide) _ _ _ _ p rfl hchain hinit ?_ hnines hreturn
  intro a ha
  dsimp only [qs,tailRows] at ha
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
    (hnines : ∀ i, 1≤i → i<7 → p i=9) (hreturn : p 7=16) : False := by
  let qs : List Row :=
    ⟨L-5,r14⟩::⟨L-4,r13⟩::⟨L-4,r12⟩::⟨L-4,r11⟩::⟨L-3,r10⟩::tailRows L v1 v2 v3 v4 u w z y x
  have ht := tail_chain L 11 p v1 v2 v3 v4 u w z y x hb hx
  have hchain : PhysicalChain (Actual196AZeroTagTwoFourteenClock.spec 3) qs p := by
    refine ⟨fit_one (L-5) 1 12 r14 ha_r14
      (Or.inr rfl) hc_r14 hp_r14,?_,?_⟩
    · intro i hi
      change i < (L - 5) + 1 at hi
      exact hl_r14 i (by omega)
    refine ⟨fit_two (L-4) 0 3 11 r13 ha_r13
      (Or.inl rfl) hc_r13 hp_r13.1 hp_r13.2,?_,?_⟩
    · intro i hi
      change i < (L - 4) + 0 at hi
      exact hl_r13 i (by omega)
    refine ⟨fit_two (L-4) 0 7 3 r12 ha_r12
      (Or.inl rfl) hc_r12 hp_r12.1 hp_r12.2,?_,?_⟩
    · intro i hi
      change i < (L - 4) + 0 at hi
      exact hl_r12 i (by omega)
    refine ⟨fit_three (L-4) 1 14 7 8 r11 ha_r11
      (Or.inr rfl) hc_r11 hp_r11.1 hp_r11.2.1 hp_r11.2.2,?_,?_⟩
    · intro i hi
      change i < (L - 4) + 1 at hi
      exact hl_r11 i (by omega)
    refine ⟨fit_three (L-3) 0 5 12 15 r10 ha_r10
      (Or.inl rfl) hc_r10 hp_r10.1 hp_r10.2.1 hp_r10.2.2,?_,?_⟩
    · intro i hi
      change i < (L - 3) + 0 at hi
      exact hl_r10 i (by omega)
    exact ht
  have hx0 : x 0=11 := hb.upper.px.1
  have hy0 : y 0=2 := hb.upper.py.1
  have hz0 : z 0=4 := hb.upper.pz.1
  have hinit : physicalCells (Actual196AZeroTagTwoFourteenClock.spec 3) qs 1 =
      Actual196AZeroTagTwoFourteenClock.initial 3 := by
    rw [physical_initials _ _ _ hchain]
    simp [headCells,qs,tailRows,chainInput,initialCell,
      Actual196AZeroTagTwoFourteenClock.spec,Actual196AZeroTagTwoFourteenClock.initial,
      hp_r14,hp_r13.1,hp_r12.1,hp_r11.1,hp_r10.1,hx0,hy0,hz0,
      hb.base.hw,hb.base.hu,hb.base.h4,hb.base.h3,hb.base.h2,hb.base.h1,hb.base.hp]
  refine physical_no_seventh 3 (by decide) _ _ _ _ p rfl hchain hinit ?_ hnines hreturn
  intro a ha
  dsimp only [qs,tailRows] at ha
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
    (hnines : ∀ i, 1≤i → i<7 → p i=9) (hreturn : p 7=16) : False := by
  let qs : List Row :=
    ⟨L-5,r13⟩::⟨L-4,r12⟩::⟨L-4,r11⟩::⟨L-3,r10⟩::tailRows L v1 v2 v3 v4 u w z y x
  have ht := tail_chain L 11 p v1 v2 v3 v4 u w z y x hb hx
  have hchain : PhysicalChain (Actual196AZeroTagTwoFourteenClock.spec 4) qs p := by
    refine ⟨fit_two (L-5) 1 16 10 r13 ha_r13
      (Or.inr rfl) hc_r13 hp_r13.1 hp_r13.2,?_,?_⟩
    · intro i hi
      change i < (L - 5) + 1 at hi
      exact hl_r13 i (by omega)
    refine ⟨fit_two (L-4) 0 7 8 r12 ha_r12
      (Or.inl rfl) hc_r12 hp_r12.1 hp_r12.2,?_,?_⟩
    · intro i hi
      change i < (L - 4) + 0 at hi
      exact hl_r12 i (by omega)
    refine ⟨fit_three (L-4) 1 14 16 8 r11 ha_r11
      (Or.inr rfl) hc_r11 hp_r11.1 hp_r11.2.1 hp_r11.2.2,?_,?_⟩
    · intro i hi
      change i < (L - 4) + 1 at hi
      exact hl_r11 i (by omega)
    refine ⟨fit_three (L-3) 0 5 12 15 r10 ha_r10
      (Or.inl rfl) hc_r10 hp_r10.1 hp_r10.2.1 hp_r10.2.2,?_,?_⟩
    · intro i hi
      change i < (L - 3) + 0 at hi
      exact hl_r10 i (by omega)
    exact ht
  have hx0 : x 0=11 := hb.upper.px.1
  have hy0 : y 0=2 := hb.upper.py.1
  have hz0 : z 0=4 := hb.upper.pz.1
  have hinit : physicalCells (Actual196AZeroTagTwoFourteenClock.spec 4) qs 1 =
      Actual196AZeroTagTwoFourteenClock.initial 4 := by
    rw [physical_initials _ _ _ hchain]
    simp [headCells,qs,tailRows,chainInput,initialCell,
      Actual196AZeroTagTwoFourteenClock.spec,Actual196AZeroTagTwoFourteenClock.initial,
      hp_r13.1,hp_r12.1,hp_r11.1,hp_r10.1,hx0,hy0,hz0,
      hb.base.hw,hb.base.hu,hb.base.h4,hb.base.h3,hb.base.h2,hb.base.h1,hb.base.hp]
  refine physical_no_seventh 4 (by decide) _ _ _ _ p rfl hchain hinit ?_ hnines hreturn
  intro a ha
  dsimp only [qs,tailRows] at ha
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
    (hnines : ∀ i, 1≤i → i<7 → p i=9) (hreturn : p 7=16) : False := by
  let qs : List Row :=
    ⟨L-5,r13⟩::⟨L-4,r12⟩::⟨L-4,r11⟩::⟨L-3,r10⟩::tailRows L v1 v2 v3 v4 u w z y x
  have ht := tail_chain L 11 p v1 v2 v3 v4 u w z y x hb hx
  have hchain : PhysicalChain (Actual196AZeroTagTwoFourteenClock.spec 5) qs p := by
    refine ⟨fit_two (L-5) 1 16 10 r13 ha_r13
      (Or.inr rfl) hc_r13 hp_r13.1 hp_r13.2,?_,?_⟩
    · intro i hi
      change i < (L - 5) + 1 at hi
      exact hl_r13 i (by omega)
    refine ⟨fit_two (L-4) 0 7 8 r12 ha_r12
      (Or.inl rfl) hc_r12 hp_r12.1 hp_r12.2,?_,?_⟩
    · intro i hi
      change i < (L - 4) + 0 at hi
      exact hl_r12 i (by omega)
    refine ⟨fit_three (L-4) 1 14 16 17 r11 ha_r11
      (Or.inr rfl) hc_r11 hp_r11.1 hp_r11.2.1 hp_r11.2.2,?_,?_⟩
    · intro i hi
      change i < (L - 4) + 1 at hi
      exact hl_r11 i (by omega)
    refine ⟨fit_three (L-3) 0 5 12 15 r10 ha_r10
      (Or.inl rfl) hc_r10 hp_r10.1 hp_r10.2.1 hp_r10.2.2,?_,?_⟩
    · intro i hi
      change i < (L - 3) + 0 at hi
      exact hl_r10 i (by omega)
    exact ht
  have hx0 : x 0=11 := hb.upper.px.1
  have hy0 : y 0=2 := hb.upper.py.1
  have hz0 : z 0=4 := hb.upper.pz.1
  have hinit : physicalCells (Actual196AZeroTagTwoFourteenClock.spec 5) qs 1 =
      Actual196AZeroTagTwoFourteenClock.initial 5 := by
    rw [physical_initials _ _ _ hchain]
    simp [headCells,qs,tailRows,chainInput,initialCell,
      Actual196AZeroTagTwoFourteenClock.spec,Actual196AZeroTagTwoFourteenClock.initial,
      hp_r13.1,hp_r12.1,hp_r11.1,hp_r10.1,hx0,hy0,hz0,
      hb.base.hw,hb.base.hu,hb.base.h4,hb.base.h3,hb.base.h2,hb.base.h1,hb.base.hp]
  refine physical_no_seventh 5 (by decide) _ _ _ _ p rfl hchain hinit ?_ hnines hreturn
  intro a ha
  dsimp only [qs,tailRows] at ha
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

/-- A tag-two JoinedNine history cannot contain six nines followed
by sixteen. All older rows are genuine predecessors of its same e9. -/
theorem joined_tag_two_no_fourth (t L : Nat)
    (d e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat)
    (ht : 113≤t) (hL : 13≤L)
    (hjoined : Actual196AZeroTaggedClock.JoinedNine t L 2
      d e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (hhead : columnSum d L 0=16)
    (hnines : ∀ i, 1≤i → i<7 → columnSum d L i=9)
    (hreturn : columnSum d L 7=16) : False := by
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

/-- The same actual A0 witnesses retain tag0 or tag2 with gap at most three.
The all-nongrowing tag0 branch is not excluded here. -/
theorem actual_A0_tagged_gap_three (t L m : Nat) (d : Nat → Nat)
    (ht : 117 ≤ t) (hm : 1 ≤ m) (hwide : 2 * m + 9 ≤ L)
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
      ∃ j : Nat, ∃ e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat,
        Actual196AZeroTaggedClock.JoinedNine (t-4) (L-2) j h e1 e2 e3 e4 e5 e6 e7 e8 e9 ∧
        (j=0 ∨ (j=2 ∧ m≤3)) ∧ m≤6 := by
  obtain ⟨e,f,g,h,he,hf,hg,hh,hce,hcf,hcg,hch,
    hsource,hrow,hh0,hrun,hreturn,hse,hsf,hsg,hsh,
    j,e1,e2,e3,e4,e5,e6,e7,e8,e9,hjoined,htags,hm6⟩ :=
    Actual196AZeroTaggedClock.actual_A0_tagged_earlier t L m d
      (by omega) hm hwide hcan hp
  have htags3 : j=0 ∨ (j=2 ∧ m≤3) := by
    rcases htags with hz | ⟨htwo,hm4⟩
    · exact Or.inl hz
    · right
      refine ⟨htwo,?_⟩
      subst j
      by_cases heq : m=4
      · subst m
        exact False.elim (joined_tag_two_no_fourth (t-4) (L-2)
          h e1 e2 e3 e4 e5 e6 e7 e8 e9 (by omega) (by omega)
          hjoined hh0 (fun i hi hi7 => (hrun i hi hi7).1) hreturn)
      · omega
  exact ⟨e,f,g,h,he,hf,hg,hh,hce,hcf,hcg,hch,
    hsource,hrow,hh0,hrun,hreturn,hse,hsf,hsg,hsh,
    j,e1,e2,e3,e4,e5,e6,e7,e8,e9,hjoined,htags3,hm6⟩

#print axioms joined_tag_two_no_fourth
#print axioms actual_A0_tagged_gap_three

/-! Public aliases for reuse of the unchanged physical assembly helpers. -/

abbrev fit_one_api := @fit_one
abbrev fit_two_api := @fit_two
abbrev fit_three_api := @fit_three
abbrev headCells_api := @headCells
abbrev physical_initials_api := @physical_initials
abbrev tailSpecs_api := @tailSpecs
abbrev tailRows_api := @tailRows
abbrev tail_chain_api := @tail_chain


end Actual196AZeroTagTwoFourteenActual
