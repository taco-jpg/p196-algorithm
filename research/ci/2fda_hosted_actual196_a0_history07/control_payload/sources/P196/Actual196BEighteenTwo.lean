import P196.Actual196BSourceHistory
import P196.Actual196BEighteenTwoPredecessors
import P196.Actual196BEighteenTwoFinite
import P196.Actual196AZeroTagTwoFourteenPhysical

/-!
The retained B sixth prefix [18,17,2] is incompatible with the actual
first three output columns. The eleven/thirteen-row paths are selected
from the same canonical sixth row and retain every full image link.
No W3 exclusion is used for the extra predecessors, including [10,11,18].
The historical five-row B support is reused without a novelty claim.
Eleven physical/prefix adapters below are attributed exact copies from
Actual196BNongrowthSixth (825eef1f), whose source review is preserved.
This source and all pending prerequisites still require the strict gate.
-/
namespace Actual196BEighteenTwo

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open Actual196AZeroTagTwoFourteenClock Actual196AZeroTagTwoFourteenPhysical
open Actual196BEighteenTwoPredecessors Actual196BEighteenTwoFinite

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

/-- The same sixth canonical row is extended backwards in every branch.
Only its actual first three output columns are needed for the contradiction. -/
theorem sixth_eighteen_seventeen_two_impossible
    (t L m K : Nat) (d e f g h j k : Nat → Nat)
    (ht : 13≤t) (hm : 4≤m) (hwide : 2*m+8≤L)
    (hp : wordPrefix (columnSum d L) (m+4)=ZeroGapB.target m 11)
    (hist : Actual196BSourceHistory.FourRows (t-1) L m e f g h j)
    (hed : ImageLink (columnSum e L) L (columnSum d L) L)
    (hk : Canonical (orbit 196 (t-6)) k K)
    (hkp : wordPrefix (columnSum k K) 3=[18,17,2])
    (hkj : ImageLink (columnSum k K) K (columnSum j (L-2)) (L-2)) :
    False := by
  obtain ⟨hk0,hk1,hk2⟩ := prefix_values _ 18 17 2 hkp
  have hak := canonical_admissible _ _ _ hk
  have hkc : carry (columnSum k K) K=1 := by
    have he := (folded_carry_transition (columnSum k K) K 0
      hak.1 hak.2.2.2.1).2
    simp only [Nat.sub_zero] at he
    rw [hk0] at he
    have hb := carry_bounded (columnSum k K) K hak.2.2.1 (K-1) (by omega)
    have hdiv : (18+carry (columnSum k K) (K-1))/10=1 := by omega
    exact he.trans hdiv
  have hK : K+1=L-2 := by
    simpa only [nextWidth,hkc,show (1:Nat)≠0 by decide,if_false] using hkj.1
  have hjp : wordPrefix (columnSum j (L-2)) 3=[9,17,10] := by
    rcases hist.j_prefix with hbad | hgood
    · have hj2 := (prefix_values _ 9 17 1 hbad).2.2
      have hl1 : carry (columnSum k K) 1=1 := by
        change (columnSum k K 0+0)/10=1
        rw [hk0]
      have hl2 : carry (columnSum k K) 2=1 := by
        change (columnSum k K 1+carry (columnSum k K) 1)/10=1
        rw [hk1,hl1]
      have hl3 : carry (columnSum k K) 3=0 := by
        change (columnSum k K 2+carry (columnSum k K) 2)/10=0
        rw [hk2,hl2]
      have he := next_column_overflow_interior (columnSum k K) K 2
        (by decide) (by omega) hak.2.2.2.1 hkc
      rw [hk2,hk1,hl2,hl3] at he
      have hb := carry_bounded (columnSum k K) K hak.2.2.1 (K-2+1) (by omega)
      have hx := hkj.2 2 (by omega)
      rw [hj2] at hx
      omega
    · exact hgood
  have htail := tail_chain t L m d e f g h j (by omega) hist hjp hed
  have hfitK := fit_prefix K 1 18 17 2 _ hak (Or.inr rfl) hkc hkp
  obtain ⟨hd0,hd1,hdz,_hdr0,_hdr1⟩ := target_values (columnSum d L) m hp
  have he0 := (prefix_values _ 5 15 9 (source_three _ m (by omega) hist.e_prefix)).1
  have hf0 := (prefix_values _ 2 17 14 hist.f_prefix).1
  have hg0 := (prefix_values _ 1 8 17 hist.g_prefix).1
  have hh0 := (prefix_values _ 10 7 9 hist.h_prefix).1
  have hj0 := (prefix_values _ 9 17 10 hjp).1
  obtain ⟨r,R,hr,hrw,hrc,hrp,hrk⟩ :=
    previous_eighteen_seventeen_two (t-6) K k (by omega) (by omega) hk hkp
  have hfitR := fit_prefix R 0 9 8 11 _ (canonical_admissible _ _ _ hr)
    (Or.inl rfl) hrc hrp
  have hr0 := (prefix_values _ 9 8 11 hrp).1
  rcases previous_nine_eight_eleven (t-6-1) R r
      (by omega) (by omega) hr hrp with hs | hs
  · obtain ⟨s,S,hs,hsw,hsc,hsp,hsr⟩ := hs
    have hfitS := fit_prefix S 0 4 14 5 _ (canonical_admissible _ _ _ hs)
      (Or.inl rfl) hsc hsp
    have hs0 := (prefix_values _ 4 14 5 hsp).1
    obtain ⟨u,U,hu,huw,huc,hup,hus⟩ :=
      previous_four_fourteen_five (t-6-1-1) S s
        (by omega) (by omega) hs hsp
    have hfitU := fit_prefix U 0 2 7 2 _ (canonical_admissible _ _ _ hu)
      (Or.inl rfl) huc hup
    have hu0 := (prefix_values _ 2 7 2 hup).1
    obtain ⟨v,V,hv,hvw,hvc,hvp,hvu⟩ :=
      previous_two_seven_two (t-6-1-1-1) U u
        (by omega) (by omega) hu hup
    have hfitV := fit_prefix V 0 1 3 11 _ (canonical_admissible _ _ _ hv)
      (Or.inl rfl) hvc hvp
    have hv0 := (prefix_values _ 1 3 11 hvp).1
    rcases previous_one_three_eleven (t-6-1-1-1-1) V v
        (by omega) (by omega) hv hvp with hw | hw | hw
    · obtain ⟨w,W,hw,hww,hwc,hwp,hwv⟩ := hw
      have hfitW := fit_prefix W 1 10 2 9 _ (canonical_admissible _ _ _ hw)
        (Or.inr rfl) hwc hwp
      have hw0 := (prefix_values _ 10 2 9 hwp).1
      let qs : List Row := ⟨W,columnSum w W⟩ ::
          ⟨V,columnSum v V⟩ ::
          ⟨U,columnSum u U⟩ ::
          ⟨S,columnSum s S⟩ ::
          ⟨R,columnSum r R⟩ ::
          ⟨K,columnSum k K⟩ :: tailRows L e f g h j
      have hchain : PhysicalChain (spec 0) qs (columnSum d L) := by
        exact ⟨hfitW,link_columns _ _ _ _ 1 (Or.inr rfl) hwc hwv,
          hfitV,link_columns _ _ _ _ 0 (Or.inl rfl) hvc hvu,
          hfitU,link_columns _ _ _ _ 0 (Or.inl rfl) huc hus,
          hfitS,link_columns _ _ _ _ 0 (Or.inl rfl) hsc hsr,
          hfitR,link_columns _ _ _ _ 0 (Or.inl rfl) hrc hrk,
          hfitK,link_columns _ _ _ _ 1 (Or.inr rfl) hkc hkj,htail⟩
      have hinit : physicalCells (spec 0) qs 1=initial 0 := by
        rw [physical_initials (spec 0) qs (columnSum d L) hchain]
        simp [spec,qs,headCells,tailRows,chainInput,initialCell,initial,
          hw0,hv0,hu0,hs0,hr0,hk0,hj0,hh0,hg0,hf0,he0,hd0]
      have hstep (i : Nat) (hi0 : 0<i) (hi : i≤3) :
          Next (spec 0) i (columnSum d L i)
            (physicalCells (spec 0) qs i) (physicalCells (spec 0) qs (i+1)) := by
        apply physical_next _ _ _ _ _ i hchain hi0
        intro a ha
        simp only [qs,tailRows,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only <;> omega
      have h1 := hstep 1 (by decide) (by decide)
      have h2 := hstep 2 (by decide) (by decide)
      have h3 := hstep 3 (by decide) (by decide)
      rw [hd1] at h1
      rw [hdz 2 (by decide) (by omega)] at h2
      rw [hdz 3 (by decide) (by omega)] at h3
      exact three_columns_impossible 0 (Or.inl rfl)
        (fun i => physicalCells (spec 0) qs i) hinit h1 h2 h3
    · obtain ⟨w,W,hw,hww,hwc,hwp,hwv⟩ := hw
      have hfitW := fit_prefix W 1 10 2 18 _ (canonical_admissible _ _ _ hw)
        (Or.inr rfl) hwc hwp
      have hw0 := (prefix_values _ 10 2 18 hwp).1
      let qs : List Row := ⟨W,columnSum w W⟩ ::
          ⟨V,columnSum v V⟩ ::
          ⟨U,columnSum u U⟩ ::
          ⟨S,columnSum s S⟩ ::
          ⟨R,columnSum r R⟩ ::
          ⟨K,columnSum k K⟩ :: tailRows L e f g h j
      have hchain : PhysicalChain (spec 1) qs (columnSum d L) := by
        exact ⟨hfitW,link_columns _ _ _ _ 1 (Or.inr rfl) hwc hwv,
          hfitV,link_columns _ _ _ _ 0 (Or.inl rfl) hvc hvu,
          hfitU,link_columns _ _ _ _ 0 (Or.inl rfl) huc hus,
          hfitS,link_columns _ _ _ _ 0 (Or.inl rfl) hsc hsr,
          hfitR,link_columns _ _ _ _ 0 (Or.inl rfl) hrc hrk,
          hfitK,link_columns _ _ _ _ 1 (Or.inr rfl) hkc hkj,htail⟩
      have hinit : physicalCells (spec 1) qs 1=initial 1 := by
        rw [physical_initials (spec 1) qs (columnSum d L) hchain]
        simp [spec,qs,headCells,tailRows,chainInput,initialCell,initial,
          hw0,hv0,hu0,hs0,hr0,hk0,hj0,hh0,hg0,hf0,he0,hd0]
      have hstep (i : Nat) (hi0 : 0<i) (hi : i≤3) :
          Next (spec 1) i (columnSum d L i)
            (physicalCells (spec 1) qs i) (physicalCells (spec 1) qs (i+1)) := by
        apply physical_next _ _ _ _ _ i hchain hi0
        intro a ha
        simp only [qs,tailRows,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only <;> omega
      have h1 := hstep 1 (by decide) (by decide)
      have h2 := hstep 2 (by decide) (by decide)
      have h3 := hstep 3 (by decide) (by decide)
      rw [hd1] at h1
      rw [hdz 2 (by decide) (by omega)] at h2
      rw [hdz 3 (by decide) (by omega)] at h3
      exact three_columns_impossible 1 (Or.inr (Or.inl rfl))
        (fun i => physicalCells (spec 1) qs i) hinit h1 h2 h3
    · obtain ⟨w,W,hw,hww,hwc,hwp,hwv⟩ := hw
      have hfitW := fit_prefix W 1 10 11 18 _ (canonical_admissible _ _ _ hw)
        (Or.inr rfl) hwc hwp
      have hw0 := (prefix_values _ 10 11 18 hwp).1
      let qs : List Row := ⟨W,columnSum w W⟩ ::
          ⟨V,columnSum v V⟩ ::
          ⟨U,columnSum u U⟩ ::
          ⟨S,columnSum s S⟩ ::
          ⟨R,columnSum r R⟩ ::
          ⟨K,columnSum k K⟩ :: tailRows L e f g h j
      have hchain : PhysicalChain (spec 2) qs (columnSum d L) := by
        exact ⟨hfitW,link_columns _ _ _ _ 1 (Or.inr rfl) hwc hwv,
          hfitV,link_columns _ _ _ _ 0 (Or.inl rfl) hvc hvu,
          hfitU,link_columns _ _ _ _ 0 (Or.inl rfl) huc hus,
          hfitS,link_columns _ _ _ _ 0 (Or.inl rfl) hsc hsr,
          hfitR,link_columns _ _ _ _ 0 (Or.inl rfl) hrc hrk,
          hfitK,link_columns _ _ _ _ 1 (Or.inr rfl) hkc hkj,htail⟩
      have hinit : physicalCells (spec 2) qs 1=initial 2 := by
        rw [physical_initials (spec 2) qs (columnSum d L) hchain]
        simp [spec,qs,headCells,tailRows,chainInput,initialCell,initial,
          hw0,hv0,hu0,hs0,hr0,hk0,hj0,hh0,hg0,hf0,he0,hd0]
      have hstep (i : Nat) (hi0 : 0<i) (hi : i≤3) :
          Next (spec 2) i (columnSum d L i)
            (physicalCells (spec 2) qs i) (physicalCells (spec 2) qs (i+1)) := by
        apply physical_next _ _ _ _ _ i hchain hi0
        intro a ha
        simp only [qs,tailRows,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only <;> omega
      have h1 := hstep 1 (by decide) (by decide)
      have h2 := hstep 2 (by decide) (by decide)
      have h3 := hstep 3 (by decide) (by decide)
      rw [hd1] at h1
      rw [hdz 2 (by decide) (by omega)] at h2
      rw [hdz 3 (by decide) (by omega)] at h3
      exact three_columns_impossible 2 (Or.inr (Or.inr (Or.inl rfl)))
        (fun i => physicalCells (spec 2) qs i) hinit h1 h2 h3
  · obtain ⟨s,S,hs,hsw,hsc,hsp,hsr⟩ := hs
    have hfitS := fit_prefix S 1 18 9 1 _ (canonical_admissible _ _ _ hs)
      (Or.inr rfl) hsc hsp
    have hs0 := (prefix_values _ 18 9 1 hsp).1
    obtain ⟨u,U,hu,huw,huc,hup,hus⟩ :=
      previous_eighteen_nine_one (t-6-1-1) S s
        (by omega) (by omega) hs hsp
    have hfitU := fit_prefix U 0 9 4 10 _ (canonical_admissible _ _ _ hu)
      (Or.inl rfl) huc hup
    have hu0 := (prefix_values _ 9 4 10 hup).1
    obtain ⟨v,V,hv,hvw,hvc,hvp,hvu⟩ :=
      previous_nine_four_ten (t-6-1-1-1) U u
        (by omega) (by omega) hu hup
    have hfitV := fit_prefix V 0 4 12 4 _ (canonical_admissible _ _ _ hv)
      (Or.inl rfl) hvc hvp
    have hv0 := (prefix_values _ 4 12 4 hvp).1
    obtain ⟨w,W,hw,hww,hwc,hwp,hwv⟩ :=
      previous_four_twelve_four (t-6-1-1-1-1) V v
        (by omega) (by omega) hv hvp
    have hfitW := fit_prefix W 0 2 6 2 _ (canonical_admissible _ _ _ hw)
      (Or.inl rfl) hwc hwp
    have hw0 := (prefix_values _ 2 6 2 hwp).1
    obtain ⟨x,X,hx,hxw,hxc,hxp,hxwlink⟩ :=
      previous_two_six_two (t-6-1-1-1-1-1) W w
        (by omega) (by omega) hw hwp
    have hfitX := fit_prefix X 0 1 3 1 _ (canonical_admissible _ _ _ hx)
      (Or.inl rfl) hxc hxp
    have hx0 := (prefix_values _ 1 3 1 hxp).1
    have hy := previous_one_three_one (t-6-1-1-1-1-1-1) X x
      (by omega) (by omega) hx hxp
    obtain ⟨y,Y,hy,hyw,hyc,hyp,hyx⟩ := hy
    have hfitY := fit_prefix Y 1 10 11 9 _ (canonical_admissible _ _ _ hy)
      (Or.inr rfl) hyc hyp
    have hy0 := (prefix_values _ 10 11 9 hyp).1
    let qs : List Row := ⟨Y,columnSum y Y⟩ ::
        ⟨X,columnSum x X⟩ ::
        ⟨W,columnSum w W⟩ ::
        ⟨V,columnSum v V⟩ ::
        ⟨U,columnSum u U⟩ ::
        ⟨S,columnSum s S⟩ ::
        ⟨R,columnSum r R⟩ ::
        ⟨K,columnSum k K⟩ :: tailRows L e f g h j
    have hchain : PhysicalChain (spec 3) qs (columnSum d L) := by
      exact ⟨hfitY,link_columns _ _ _ _ 1 (Or.inr rfl) hyc hyx,
        hfitX,link_columns _ _ _ _ 0 (Or.inl rfl) hxc hxwlink,
        hfitW,link_columns _ _ _ _ 0 (Or.inl rfl) hwc hwv,
        hfitV,link_columns _ _ _ _ 0 (Or.inl rfl) hvc hvu,
        hfitU,link_columns _ _ _ _ 0 (Or.inl rfl) huc hus,
        hfitS,link_columns _ _ _ _ 1 (Or.inr rfl) hsc hsr,
        hfitR,link_columns _ _ _ _ 0 (Or.inl rfl) hrc hrk,
        hfitK,link_columns _ _ _ _ 1 (Or.inr rfl) hkc hkj,htail⟩
    have hinit : physicalCells (spec 3) qs 1=initial 3 := by
      rw [physical_initials (spec 3) qs (columnSum d L) hchain]
      simp [spec,qs,headCells,tailRows,chainInput,initialCell,initial,
        hy0,hx0,hw0,hv0,hu0,hs0,hr0,hk0,hj0,hh0,hg0,hf0,he0,hd0]
    have hstep (i : Nat) (hi0 : 0<i) (hi : i≤3) :
        Next (spec 3) i (columnSum d L i)
          (physicalCells (spec 3) qs i) (physicalCells (spec 3) qs (i+1)) := by
      apply physical_next _ _ _ _ _ i hchain hi0
      intro a ha
      simp only [qs,tailRows,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only <;> omega
    have h1 := hstep 1 (by decide) (by decide)
    have h2 := hstep 2 (by decide) (by decide)
    have h3 := hstep 3 (by decide) (by decide)
    rw [hd1] at h1
    rw [hdz 2 (by decide) (by omega)] at h2
    rw [hdz 3 (by decide) (by omega)] at h3
    exact three_columns_impossible 3 (Or.inr (Or.inr (Or.inr rfl)))
      (fun i => physicalCells (spec 3) qs i) hinit h1 h2 h3

/-- The original nonfull B target retains its exact historical five rows
and a sixth actual predecessor, but that same sixth row is not [18,17,2].
This does not exclude the other retained sixth prefixes. -/
theorem actual_B11_sixth_not_eighteen_two
    (t L m : Nat) (d : Nat → Nat)
    (ht : 105≤t) (hm : 4≤m) (hwide : 2*m+8≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m+4)=ZeroGapB.target m 11) :
    ∃ e f g h j k : Nat → Nat, ∃ K : Nat,
      Actual196BSourceHistory.FourRows (t-1) L m e f g h j ∧
      ImageLink (columnSum e L) L (columnSum d L) L ∧
      Canonical (orbit 196 (t-6)) k K ∧
      ImageLink (columnSum k K) K (columnSum j (L-2)) (L-2) ∧
      wordPrefix (columnSum k K) 3≠[18,17,2] := by
  obtain ⟨e,f,g,h,j,hist,hed,_hwidth⟩ :=
    Actual196BSourceHistory.actual_B_five_rows t L m d
      ht hm (by omega) hd hp
  have hj : Canonical (orbit 196 (t-5)) j (L-2) := by
    simpa only [show (t-1)-4=t-5 by omega] using hist.j_can
  obtain ⟨k,K,hk,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns (t-5) (L-2) j (by omega) hj
  rw [show (t-5)-1=t-6 by omega] at hk
  have hlink : ImageLink (columnSum k K) K (columnSum j (L-2)) (L-2) :=
    ⟨hW,hcols⟩
  have hnot : wordPrefix (columnSum k K) 3≠[18,17,2] := by
    intro hbad
    exact sixth_eighteen_seventeen_two_impossible t L m K d e f g h j k
      (by omega) hm hwide hp hist hed hk hbad hlink
  exact ⟨e,f,g,h,j,k,K,hist,hed,hk,hlink,hnot⟩

#print axioms sixth_eighteen_seventeen_two_impossible
#print axioms actual_B11_sixth_not_eighteen_two

end Actual196BEighteenTwo
