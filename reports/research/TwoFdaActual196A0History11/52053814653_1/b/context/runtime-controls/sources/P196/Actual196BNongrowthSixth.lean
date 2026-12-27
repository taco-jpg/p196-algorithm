import P196.Actual196BSourceHistory
import P196.Actual196BNongrowthSixthPredecessors
import P196.Actual196BNongrowthSixthFinite
import P196.Actual196AZeroTagTwoFourteenPhysical

/-!
One genuinely additional B-history branch is impossible uniformly in m.
The historical four-row source support is reused without claiming novelty.
Three elementary physical helpers below are attributed verbatim copies
from Actual196AZeroTagTwoFourteenActual, source89b7a058.
Every finite path here is built from the chosen canonical ordinary rows.
Strict compilation and imported axiom audit remain pending.
-/
namespace Actual196BNongrowthSixth

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open Actual196AZeroTagTwoFourteenClock Actual196AZeroTagTwoFourteenPhysical
open Actual196BNongrowthSixthPredecessors Actual196BNongrowthSixthFinite

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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

private theorem prefix_values (q : Nat → Nat) (a b c : Nat)
    (hp : wordPrefix q 3 = [a,b,c]) :
    q 0=a ∧ q 1=b ∧ q 2=c := by
  exact ⟨by simpa using ZeroGapBWhole.prefix_value q 3 _ hp 0 (by decide),
    by simpa using ZeroGapBWhole.prefix_value q 3 _ hp 1 (by decide),
    by simpa using ZeroGapBWhole.prefix_value q 3 _ hp 2 (by decide)⟩

private theorem fit_prefix (N g a b c : Nat) (q : Nat → Nat)
    (ha : Admissible N q) (hg : g=0 ∨ g=1) (hc : carry q N=g)
    (hp : wordPrefix q 3=[a,b,c]) :
    Compatible ⟨g,[a,b,c]⟩ ⟨N,q⟩ := by
  obtain ⟨h0,h1,h2⟩ := prefix_values q a b c hp
  exact fit_three N g a b c q ha hg hc h0 h1 h2

private theorem small_carry (q : Nat → Nat) (N : Nat)
    (ha : Admissible N q) (h0 : q 0 ≤ 8) : carry q N=0 := by
  have he := (folded_carry_transition q N 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at he
  have hb := carry_bounded q N ha.2.2.1 (N-1) (by omega)
  have hz : (q 0 + carry q (N-1))/10=0 := Nat.div_eq_of_lt (by omega)
  exact he.trans hz

private theorem link_columns (q r : Nat → Nat) (N M g : Nat)
    (hg : g=0 ∨ g=1) (hc : carry q N=g)
    (h : ImageLink q N r M) :
    ∀ i, i < N+g → nextColumns q N i=r i := by
  have hw : N+g=M := by
    rcases hg with rfl | rfl
    · simpa only [nextWidth,hc,if_true,Nat.add_zero] using h.1
    · simpa only [nextWidth,hc,show (1:Nat) ≠ 0 by decide,if_false] using h.1
  intro i hi
  exact h.2 i (by omega)

private theorem source_three (q : Nat → Nat) (m : Nat) (hm : 1 ≤ m)
    (hp : wordPrefix q (m+4)=ZeroGapB.source m) :
    wordPrefix q 3=[5,15,9] := by
  cases m with
  | zero => omega
  | succ n =>
      have h0 : q 0=5 := by
        simpa [ZeroGapB.source] using ZeroGapBWhole.prefix_value q (n+1+4) _ hp 0 (by omega)
      have h1 : q 1=15 := by
        simpa [ZeroGapB.source] using ZeroGapBWhole.prefix_value q (n+1+4) _ hp 1 (by omega)
      have h2 : q 2=9 := by
        simpa [ZeroGapB.source,List.replicate_succ] using
          ZeroGapBWhole.prefix_value q (n+1+4) _ hp 2 (by omega)
      change [q 0,q 1,q 2]=[5,15,9]
      rw [h0,h1,h2]

private theorem target_values (q : Nat → Nat) (m : Nat)
    (hp : wordPrefix q (m+4)=ZeroGapB.target m 11) :
    q 0=11 ∧ q 1=11 ∧
      (∀ i, 2≤i → i<m+2 → q i=0) ∧ q (m+2)=11 ∧ q (m+3)=11 := by
  have h0 : q 0=11 := by
    simpa [ZeroGapB.target] using ZeroGapBWhole.prefix_value q (m+4) _ hp 0 (by omega)
  have h1 : q 1=11 := by
    simpa [ZeroGapB.target] using ZeroGapBWhole.prefix_value q (m+4) _ hp 1 (by omega)
  have hz : ∀ i, 2≤i → i<m+2 → q i=0 := by
    intro i hi hlo
    have hv := ZeroGapBWhole.prefix_value q (m+4) _ hp i (by omega)
    have he : (ZeroGapB.target m 11).getD i 0=0 := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
      have hij : i=j+1+1 := by omega
      rw [hij]
      change (List.replicate m 0 ++ [11,11]).getD j 0=0
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp only [List.length_replicate]; omega)]
      simp [List.getElem?_replicate,show j<m by omega]
    exact hv.trans he
  have hr0 := ZeroGapBWhole.prefix_value q (m+4) _ hp (m+2) (by omega)
  have hr1 := ZeroGapBWhole.prefix_value q (m+4) _ hp (m+3) (by omega)
  have he0 : (ZeroGapB.target m 11).getD (m+2) 0=11 := by
    change (List.replicate m 0 ++ [11,11]).getD m 0=11
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
    simp
  have he1 : (ZeroGapB.target m 11).getD (m+3) 0=11 := by
    change (List.replicate m 0 ++ [11,11]).getD (m+1) 0=11
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
    simp [show m+1-m=1 by omega]
  exact ⟨h0,h1,hz,hr0.trans he0,hr1.trans he1⟩

private def tailSpec : List Spec :=
  [⟨1,[9,17,10]⟩,⟨1,[10,7,9]⟩,⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]

private def tailRows (L : Nat) (e f g h j : Nat → Nat) : List Row :=
  [⟨L-2,columnSum j (L-2)⟩,⟨L-1,columnSum h (L-1)⟩,
    ⟨L,columnSum g L⟩,⟨L,columnSum f L⟩,⟨L,columnSum e L⟩]

private theorem tail_chain (t L m : Nat) (d e f g h j : Nat → Nat)
    (hm : 1≤m) (hist : Actual196BSourceHistory.FourRows (t-1) L m e f g h j)
    (hjp : wordPrefix (columnSum j (L-2)) 3=[9,17,10])
    (hed : ImageLink (columnSum e L) L (columnSum d L) L) :
    PhysicalChain tailSpec (tailRows L e f g h j) (columnSum d L) := by
  have hep := source_three (columnSum e L) m hm hist.e_prefix
  refine ⟨fit_prefix (L-2) 1 9 17 10 _ (canonical_admissible _ _ _ hist.j_can)
    (Or.inr rfl) hist.j_carry hjp,?_,
    fit_prefix (L-1) 1 10 7 9 _ (canonical_admissible _ _ _ hist.h_can)
      (Or.inr rfl) hist.h_carry hist.h_prefix,?_,
    fit_prefix L 0 1 8 17 _ (canonical_admissible _ _ _ hist.g_can)
      (Or.inl rfl) hist.g_carry hist.g_prefix,?_,
    fit_prefix L 0 2 17 14 _ (canonical_admissible _ _ _ hist.f_can)
      (Or.inl rfl) hist.f_carry hist.f_prefix,?_,
    fit_prefix L 0 5 15 9 _ (canonical_admissible _ _ _ hist.e_can)
      (Or.inl rfl) hist.e_carry hep,?_,True.intro⟩
  · exact link_columns _ _ _ _ 1 (Or.inr rfl) hist.j_carry hist.jh
  · exact link_columns _ _ _ _ 1 (Or.inr rfl) hist.h_carry hist.hg
  · exact link_columns _ _ _ _ 0 (Or.inl rfl) hist.g_carry hist.gf
  · exact link_columns _ _ _ _ 0 (Or.inl rfl) hist.f_carry hist.fe
  · exact link_columns _ _ _ _ 0 (Or.inl rfl) hist.e_carry hed

/-- This six-row case cannot occur before a nonfull B return. The extra
canonical predecessors are selected from this same k, never independently. -/
theorem sixth_four_eighteen_fourteen_impossible
    (t L m : Nat) (d e f g h j k : Nat → Nat)
    (ht : 108≤t) (hm : 4≤m) (hwide : m+7≤L)
    (hp : wordPrefix (columnSum d L) (m+4)=ZeroGapB.target m 11)
    (hist : Actual196BSourceHistory.FourRows (t-1) L m e f g h j)
    (hed : ImageLink (columnSum e L) L (columnSum d L) L)
    (hk : Canonical (orbit 196 (t-6)) k (L-2))
    (hkp : wordPrefix (columnSum k (L-2)) 3=[4,18,14])
    (hkj : ImageLink (columnSum k (L-2)) (L-2) (columnSum j (L-2)) (L-2)) :
    False := by
  obtain ⟨hk0,hk1,hk2⟩ := prefix_values _ 4 18 14 hkp
  have hak := canonical_admissible _ _ _ hk
  have hkc : carry (columnSum k (L-2)) (L-2)=0 :=
    small_carry _ _ hak (by omega)
  have hjp : wordPrefix (columnSum j (L-2)) 3=[9,17,10] := by
    rcases hist.j_prefix with hbad | hgood
    · have hj2 := (prefix_values _ 9 17 1 hbad).2.2
      have hl1 : carry (columnSum k (L-2)) 1=0 := by
        change (columnSum k (L-2) 0+0)/10=0
        rw [hk0]
      have hl2 : carry (columnSum k (L-2)) 2=1 := by
        change (columnSum k (L-2) 1+carry (columnSum k (L-2)) 1)/10=1
        rw [hk1,hl1]
      have hi := carry_bounded (columnSum k (L-2)) (L-2)
        hak.2.2.1 (L-2-1-2) (by omega)
      have he := folded_emission_no_overflow (columnSum k (L-2)) (L-2) 2
        (by omega) hak.2.2.2.1 hkc
      rw [hk2,hl2] at he
      have hx := hkj.2 2 (by omega)
      rw [hj2] at hx
      have hm14 : (14+carry (columnSum k (L-2)) (L-2-1-2))%10 =
          4+carry (columnSum k (L-2)) (L-2-1-2) := by omega
      rw [hm14] at he
      omega
    · exact hgood
  have htail := tail_chain t L m d e f g h j (by omega) hist hjp hed
  have hfitK := fit_prefix (L-2) 0 4 18 14 _ hak (Or.inl rfl) hkc hkp
  obtain ⟨r,hr,hrc,hrp,hlinkR⟩ :=
    previous_four_eighteen_fourteen (t-6) (L-2) k
      (by omega) (by omega) hk hkp
  rw [show (t-6)-1=t-7 by omega] at hr
  have hfitR := fit_prefix (L-2) 0 2 9 7 _ (canonical_admissible _ _ _ hr)
    (Or.inl rfl) hrc hrp
  obtain ⟨hd0,hd1,hdz,hdr0,hdr1⟩ := target_values (columnSum d L) m hp
  have he0 := (prefix_values _ 5 15 9 (source_three _ m (by omega) hist.e_prefix)).1
  have hf0 := (prefix_values _ 2 17 14 hist.f_prefix).1
  have hg0 := (prefix_values _ 1 8 17 hist.g_prefix).1
  have hh0 := (prefix_values _ 10 7 9 hist.h_prefix).1
  have hj0 := (prefix_values _ 9 17 10 hjp).1
  have hr0 := (prefix_values _ 2 9 7 hrp).1
  rcases previous_two_nine_seven (t-7) (L-2) r (by omega) (by omega) hr hrp with
    ⟨v,hv,hvc,hvp,hlinkV⟩ | ⟨v,hv,hvc,hvp,hlinkV⟩
  · rw [show (t-7)-1=t-8 by omega] at hv
    obtain ⟨w,hw,hwc,hwp,hlinkW⟩ :=
      previous_one_four_thirteen (t-8) (L-2) v (by omega) (by omega) hv hvp
    rw [show (t-8)-1=t-9 by omega] at hw
    rw [show L-2-1=L-3 by omega] at hw hwc hwp hlinkW
    have hfitV := fit_prefix (L-2) 0 1 4 13 _ (canonical_admissible _ _ _ hv)
      (Or.inl rfl) hvc hvp
    have hfitW := fit_prefix (L-3) 1 10 3 9 _ (canonical_admissible _ _ _ hw)
      (Or.inr rfl) hwc hwp
    let qs : List Row := ⟨L-3,columnSum w (L-3)⟩ ::
      ⟨L-2,columnSum v (L-2)⟩ :: ⟨L-2,columnSum r (L-2)⟩ ::
      ⟨L-2,columnSum k (L-2)⟩ :: tailRows L e f g h j
    have hchain : PhysicalChain nineSpec qs (columnSum d L) := by
      exact ⟨hfitW,link_columns _ _ _ _ 1 (Or.inr rfl) hwc hlinkW,
        hfitV,link_columns _ _ _ _ 0 (Or.inl rfl) hvc hlinkV,
        hfitR,link_columns _ _ _ _ 0 (Or.inl rfl) hrc hlinkR,
        hfitK,link_columns _ _ _ _ 0 (Or.inl rfl) hkc hkj,htail⟩
    have hv0 := (prefix_values _ 1 4 13 hvp).1
    have hw0 := (prefix_values _ 10 3 9 hwp).1
    have hinit : physicalCells nineSpec qs 1=nineInitial := by
      rw [physical_initials nineSpec qs (columnSum d L) hchain]
      simp [nineSpec,qs,headCells,tailRows,chainInput,initialCell,nineInitial,
        hw0,hv0,hr0,hk0,hj0,hh0,hg0,hf0,he0,hd0]
    have hstep (i : Nat) (hi0 : 0<i) (hi : i<m+4) :
        Next nineSpec i (columnSum d L i)
          (physicalCells nineSpec qs i) (physicalCells nineSpec qs (i+1)) := by
      apply physical_next _ _ _ _ _ i hchain hi0
      intro a ha
      simp only [qs,tailRows,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only <;> omega
    have h1 := hstep 1 (by omega) (by omega)
    have h2 := hstep 2 (by omega) (by omega)
    have h3 := hstep 3 (by omega) (by omega)
    rw [hd1] at h1
    rw [hdz 2 (by omega) (by omega)] at h2
    rw [hdz 3 (by omega) (by omega)] at h3
    exact nine_prefix_impossible (fun i => physicalCells nineSpec qs i)
      hinit h1 h2 h3
  · rw [show (t-7)-1=t-8 by omega] at hv
    rw [show L-2-1=L-3 by omega] at hv hvc hvp hlinkV
    have hfitV := fit_prefix (L-3) 1 11 7 0 _ (canonical_admissible _ _ _ hv)
      (Or.inr rfl) hvc hvp
    let qs : List Row := ⟨L-3,columnSum v (L-3)⟩ ::
      ⟨L-2,columnSum r (L-2)⟩ :: ⟨L-2,columnSum k (L-2)⟩ ::
      tailRows L e f g h j
    have hchain : PhysicalChain eightSpec qs (columnSum d L) := by
      exact ⟨hfitV,link_columns _ _ _ _ 1 (Or.inr rfl) hvc hlinkV,
        hfitR,link_columns _ _ _ _ 0 (Or.inl rfl) hrc hlinkR,
        hfitK,link_columns _ _ _ _ 0 (Or.inl rfl) hkc hkj,htail⟩
    have hv0 := (prefix_values _ 11 7 0 hvp).1
    have hinit : physicalCells eightSpec qs 1=eightInitial := by
      rw [physical_initials eightSpec qs (columnSum d L) hchain]
      simp [eightSpec,qs,headCells,tailRows,chainInput,initialCell,eightInitial,
        hv0,hr0,hk0,hj0,hh0,hg0,hf0,he0,hd0]
    have hstep (i : Nat) (hi0 : 0<i) (hi : i<m+4) :
        Next eightSpec i (columnSum d L i)
          (physicalCells eightSpec qs i) (physicalCells eightSpec qs (i+1)) := by
      apply physical_next _ _ _ _ _ i hchain hi0
      intro a ha
      simp only [qs,tailRows,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only <;> omega
    have h1 := hstep 1 (by omega) (by omega)
    rw [hd1] at h1
    have hz : ∀ i, 2≤i → i<m+2 →
        Next eightSpec i 0 (physicalCells eightSpec qs i)
          (physicalCells eightSpec qs (i+1)) := by
      intro i hi hlo
      have hnext := hstep i (by omega) (by omega)
      rw [hdz i hi hlo] at hnext
      exact hnext
    have hfirst := hstep (m+2) (by omega) (by omega)
    have hlast := hstep (m+3) (by omega) (by omega)
    rw [hdr0] at hfirst
    rw [hdr1] at hlast
    exact eight_B_return_impossible m (fun i => physicalCells eightSpec qs i)
      hm hinit h1 hz hfirst hlast

/-- The original nonfull B branch admits the old five predecessors and
one genuine further predecessor, but that same sixth row cannot have
prefix [4,18,14]. The other sixth-row possibilities are not excluded here. -/
theorem actual_B11_sixth_restriction
    (t L m : Nat) (d : Nat → Nat)
    (ht : 108≤t) (hm : 4≤m) (hwide : 2*m+8≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m+4)=ZeroGapB.target m 11) :
    ∃ e f g h j k : Nat → Nat, ∃ K : Nat,
      Actual196BSourceHistory.FourRows (t-1) L m e f g h j ∧
      ImageLink (columnSum e L) L (columnSum d L) L ∧
      Canonical (orbit 196 (t-6)) k K ∧
      ImageLink (columnSum k K) K (columnSum j (L-2)) (L-2) ∧
      wordPrefix (columnSum k K) 3 ≠ [4,18,14] := by
  obtain ⟨e,f,g,h,j,hist,hed,_hwidth⟩ :=
    Actual196BSourceHistory.actual_B_five_rows t L m d
      (by omega) hm (by omega) hd hp
  have hj : Canonical (orbit 196 (t-5)) j (L-2) := by
    simpa only [show (t-1)-4=t-5 by omega] using hist.j_can
  obtain ⟨k,K,hk,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns (t-5) (L-2) j (by omega) hj
  rw [show (t-5)-1=t-6 by omega] at hk
  have hlink : ImageLink (columnSum k K) K (columnSum j (L-2)) (L-2) :=
    ⟨hW,hcols⟩
  have hnot : wordPrefix (columnSum k K) 3 ≠ [4,18,14] := by
    intro hbad
    have hk0 := (prefix_values _ 4 18 14 hbad).1
    have hkc := small_carry (columnSum k K) K
      (canonical_admissible _ _ _ hk) (by omega)
    have hK : K=L-2 := by
      simpa only [nextWidth,hkc,if_true] using hW
    subst K
    exact sixth_four_eighteen_fourteen_impossible t L m d e f g h j k
      ht hm (by omega) hp hist hed hk hbad hlink
  exact ⟨e,f,g,h,j,k,K,hist,hed,hk,hlink,hnot⟩

#print axioms sixth_four_eighteen_fourteen_impossible
#print axioms actual_B11_sixth_restriction

end Actual196BNongrowthSixth
