import P196.Actual196BFiveTwoSixHistory
import P196.Actual196BFirstGapFourContinuationFinite

/-!
The first retained B gap4 history has no actual continuation at column8.
No binary-output or next-palindrome hypothesis is required. All selected
canonical rows, widths, carries and full image links remain the original
parent witnesses. The second [2,10,16] history remains explicit.
Fourteen elementary helpers are exact attributed copies of the current
BFiveTwoSixHistory. Independent review, strict compilation and dependency
audit remain pending. No full B or decimal196 exclusion is claimed.
-/
namespace Actual196BFirstGapFourContinuationHistory
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open Actual196AZeroTagTwoFourteenClock Actual196AZeroTagTwoFourteenPhysical
open Actual196BEighteenTwoPredecessors
open Actual196BTwoTenFourteenHistory Actual196BFiveTwoSixHistory
open Actual196BFirstGapFourContinuationFinite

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
  [⟨1,[9,17,1]⟩,⟨1,[10,7,9]⟩,⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]

private def tailRows (L : Nat) (e f g h j : Nat → Nat) : List Row :=
  [⟨L-2,columnSum j (L-2)⟩,⟨L-1,columnSum h (L-1)⟩,
    ⟨L,columnSum g L⟩,⟨L,columnSum f L⟩,⟨L,columnSum e L⟩]

private theorem tail_chain (t L m : Nat) (d e f g h j : Nat → Nat)
    (hm : 1≤m) (hist : Actual196BSourceHistory.FourRows (t-1) L m e f g h j)
    (hjp : wordPrefix (columnSum j (L-2)) 3=[9,17,1])
    (hed : ImageLink (columnSum e L) L (columnSum d L) L) :
    PhysicalChain tailSpec (tailRows L e f g h j) (columnSum d L) := by
  have hep := source_three (columnSum e L) m hm hist.e_prefix
  refine ⟨fit_prefix (L-2) 1 9 17 1 _ (canonical_admissible _ _ _ hist.j_can)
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

private def baseSpec : List Spec :=
  [⟨0,[2,10,14]⟩,⟨0,[5,1,9]⟩,⟨1,[10,3,9]⟩,⟨0,[1,4,12]⟩,
   ⟨0,[2,9,5]⟩,⟨0,[4,18,10]⟩,⟨1,[9,17,1]⟩,⟨1,[10,7,9]⟩,
   ⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]

private def baseRows (L W : Nat) (e f g h j k r s u v w : Nat → Nat) : List Row :=
  ⟨W,columnSum w W⟩ :: ⟨W,columnSum v W⟩ :: ⟨W,columnSum u W⟩ ::
  ⟨L-2,columnSum s (L-2)⟩ :: ⟨L-2,columnSum r (L-2)⟩ ::
  ⟨L-2,columnSum k (L-2)⟩ :: tailRows L e f g h j

private theorem base_chain (t L m W : Nat) (d e f g h j k r s u v w : Nat → Nat)
    (hm : 1≤m) (H : FourteenRows t L m W d e f g h j k r s u v w) :
    PhysicalChain baseSpec (baseRows L W e f g h j k r s u v w) (columnSum d L) := by
  refine ⟨fit_prefix W 0 2 10 14 _ (canonical_admissible _ _ _ H.w_can)
    (Or.inl rfl) H.w_carry H.w_prefix,?_,
    fit_prefix W 0 5 1 9 _ (canonical_admissible _ _ _ H.v_can)
      (Or.inl rfl) H.v_carry H.v_prefix,?_,
    fit_prefix W 1 10 3 9 _ (canonical_admissible _ _ _ H.u_can)
      (Or.inr rfl) H.u_carry H.u_prefix,?_,
    fit_prefix (L-2) 0 1 4 12 _ (canonical_admissible _ _ _ H.s_can)
      (Or.inl rfl) H.s_carry H.s_prefix,?_,
    fit_prefix (L-2) 0 2 9 5 _ (canonical_admissible _ _ _ H.r_can)
      (Or.inl rfl) H.r_carry H.r_prefix,?_,
    fit_prefix (L-2) 0 4 18 10 _ (canonical_admissible _ _ _ H.k_can)
      (Or.inl rfl) H.k_carry H.k_prefix,?_,
    tail_chain t L m d e f g h j hm H.four H.j_prefix H.ed⟩
  · exact link_columns _ _ _ _ 0 (Or.inl rfl) H.w_carry H.wv
  · exact link_columns _ _ _ _ 0 (Or.inl rfl) H.v_carry H.vu
  · exact link_columns _ _ _ _ 1 (Or.inr rfl) H.u_carry H.us
  · exact link_columns _ _ _ _ 0 (Or.inl rfl) H.s_carry H.sr
  · exact link_columns _ _ _ _ 0 (Or.inl rfl) H.r_carry H.rk
  · exact link_columns _ _ _ _ 0 (Or.inl rfl) H.k_carry H.kj

private theorem physical_case0_impossible
    (t L W Y X : Nat) (d e f g h j k r s u v w z y x : Nat → Nat)
    (hwide : 16≤L)
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11)
    (H : FourteenRows t L 4 W d e f g h j k r s u v w)
    (hz : Canonical (orbit 196 (t-12)) z W)
    (hzc : carry (columnSum z W) W=0)
    (hzp : wordPrefix (columnSum z W) 3=[1,5,7])
    (hzw : ImageLink (columnSum z W) W (columnSum w W) W)
    (hy : Canonical (orbit 196 (t-13)) y Y)
    (hYW : Y+1=W) (hyc : carry (columnSum y Y) Y=1)
    (hyp : wordPrefix (columnSum y Y) 3=[10,4,12])
    (hyz : ImageLink (columnSum y Y) Y (columnSum z W) W)
    (hx : Canonical (orbit 196 (t-14)) x X)
    (hXY : X+1=Y) (hxc : carry (columnSum x X) X=1)
    (hxp : wordPrefix (columnSum x X) 3=[9,14,7])
    (hxy : ImageLink (columnSum x X) X (columnSum y Y) Y) : False := by
  have hW := H.width
  have hfitX := fit_prefix X 1 9 14 7 _ (canonical_admissible _ _ _ hx)
    (Or.inr rfl) hxc hxp
  have hfitY := fit_prefix Y 1 10 4 12 _ (canonical_admissible _ _ _ hy)
    (Or.inr rfl) hyc hyp
  have hfitZ := fit_prefix W 0 1 5 7 _ (canonical_admissible _ _ _ hz)
    (Or.inl rfl) hzc hzp
  have hbase := base_chain t L 4 W d e f g h j k r s u v w (by decide) H
  obtain ⟨hd0,hd1,hdz,hd6,hd7⟩ := target_values (columnSum d L) 4 hp
  have he0 := (prefix_values _ 5 15 9
    (source_three _ 4 (by decide) H.four.e_prefix)).1
  have hf0 := (prefix_values _ 2 17 14 H.four.f_prefix).1
  have hg0 := (prefix_values _ 1 8 17 H.four.g_prefix).1
  have hh0 := (prefix_values _ 10 7 9 H.four.h_prefix).1
  have hj0 := (prefix_values _ 9 17 1 H.j_prefix).1
  have hk0 := (prefix_values _ 4 18 10 H.k_prefix).1
  have hr0 := (prefix_values _ 2 9 5 H.r_prefix).1
  have hs0 := (prefix_values _ 1 4 12 H.s_prefix).1
  have hu0 := (prefix_values _ 10 3 9 H.u_prefix).1
  have hv0 := (prefix_values _ 5 1 9 H.v_prefix).1
  have hw0 := (prefix_values _ 2 10 14 H.w_prefix).1
  have hz0 := (prefix_values _ 1 5 7 hzp).1
  have hy0 := (prefix_values _ 10 4 12 hyp).1
  have hx0 := (prefix_values _ 9 14 7 hxp).1
  let qs : List Row :=
    ⟨X,columnSum x X⟩ :: ⟨Y,columnSum y Y⟩ :: ⟨W,columnSum z W⟩ ::
      baseRows L W e f g h j k r s u v w
  have hchain : PhysicalChain spec0 qs (columnSum d L) := by
    exact ⟨hfitX,link_columns _ _ _ _ 1 (Or.inr rfl) hxc hxy,
      hfitY,link_columns _ _ _ _ 1 (Or.inr rfl) hyc hyz,
      hfitZ,link_columns _ _ _ _ 0 (Or.inl rfl) hzc hzw,hbase⟩
  have hinit : physicalCells spec0 qs 1=initial0 := by
    rw [physical_initials spec0 qs (columnSum d L) hchain]
    simp [spec0,qs,baseRows,headCells,tailRows,chainInput,initialCell,
      initial0,hx0,hy0,hz0,hw0,hv0,hu0,hs0,hr0,hk0,hj0,hh0,hg0,hf0,he0,hd0]
  have hwidth (i : Nat) (hi : i≤8) :
      ∀ b, b∈qs → i<b.width := by
    intro b hb
    simp only [qs,baseRows,tailRows,List.mem_cons,List.mem_singleton,
      List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> omega
  have hstep (i : Nat) (hi0 : 0<i) (hi : i≤8) :
      Next spec0 i (columnSum d L i)
        (physicalCells spec0 qs i)
        (physicalCells spec0 qs (i+1)) := by
    exact physical_next _ _ _ _ _ i hchain hi0 (hwidth i hi)
  have h1 := hstep 1 (by decide) (by decide)
  rw [hd1] at h1
  have h2 := hstep 2 (by decide) (by decide)
  rw [hdz 2 (by decide) (by decide)] at h2
  have h3 := hstep 3 (by decide) (by decide)
  rw [hdz 3 (by decide) (by decide)] at h3
  have h4 := hstep 4 (by decide) (by decide)
  rw [hdz 4 (by decide) (by decide)] at h4
  have h5 := hstep 5 (by decide) (by decide)
  rw [hdz 5 (by decide) (by decide)] at h5
  have h6 := hstep 6 (by decide) (by decide)
  rw [hd6] at h6
  have h7 := hstep 7 (by decide) (by decide)
  rw [hd7] at h7
  have h8 := hstep 8 (by decide) (by decide)
  exact case0_continuation_impossible (fun i => physicalCells spec0 qs i)
    (columnSum d L 8) hinit h1 h2 h3 h4 h5 h6 h7 h8

private theorem physical_case1_impossible
    (t L W Y X : Nat) (d e f g h j k r s u v w z y x : Nat → Nat)
    (hwide : 16≤L)
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11)
    (H : FourteenRows t L 4 W d e f g h j k r s u v w)
    (hz : Canonical (orbit 196 (t-12)) z W)
    (hzc : carry (columnSum z W) W=0)
    (hzp : wordPrefix (columnSum z W) 3=[1,5,7])
    (hzw : ImageLink (columnSum z W) W (columnSum w W) W)
    (hy : Canonical (orbit 196 (t-13)) y Y)
    (hYW : Y+1=W) (hyc : carry (columnSum y Y) Y=1)
    (hyp : wordPrefix (columnSum y Y) 3=[10,4,12])
    (hyz : ImageLink (columnSum y Y) Y (columnSum z W) W)
    (hx : Canonical (orbit 196 (t-14)) x X)
    (hXY : X+1=Y) (hxc : carry (columnSum x X) X=1)
    (hxp : wordPrefix (columnSum x X) 3=[9,14,16])
    (hxy : ImageLink (columnSum x X) X (columnSum y Y) Y) : False := by
  have hW := H.width
  have hfitX := fit_prefix X 1 9 14 16 _ (canonical_admissible _ _ _ hx)
    (Or.inr rfl) hxc hxp
  have hfitY := fit_prefix Y 1 10 4 12 _ (canonical_admissible _ _ _ hy)
    (Or.inr rfl) hyc hyp
  have hfitZ := fit_prefix W 0 1 5 7 _ (canonical_admissible _ _ _ hz)
    (Or.inl rfl) hzc hzp
  have hbase := base_chain t L 4 W d e f g h j k r s u v w (by decide) H
  obtain ⟨hd0,hd1,hdz,hd6,hd7⟩ := target_values (columnSum d L) 4 hp
  have he0 := (prefix_values _ 5 15 9
    (source_three _ 4 (by decide) H.four.e_prefix)).1
  have hf0 := (prefix_values _ 2 17 14 H.four.f_prefix).1
  have hg0 := (prefix_values _ 1 8 17 H.four.g_prefix).1
  have hh0 := (prefix_values _ 10 7 9 H.four.h_prefix).1
  have hj0 := (prefix_values _ 9 17 1 H.j_prefix).1
  have hk0 := (prefix_values _ 4 18 10 H.k_prefix).1
  have hr0 := (prefix_values _ 2 9 5 H.r_prefix).1
  have hs0 := (prefix_values _ 1 4 12 H.s_prefix).1
  have hu0 := (prefix_values _ 10 3 9 H.u_prefix).1
  have hv0 := (prefix_values _ 5 1 9 H.v_prefix).1
  have hw0 := (prefix_values _ 2 10 14 H.w_prefix).1
  have hz0 := (prefix_values _ 1 5 7 hzp).1
  have hy0 := (prefix_values _ 10 4 12 hyp).1
  have hx0 := (prefix_values _ 9 14 16 hxp).1
  let qs : List Row :=
    ⟨X,columnSum x X⟩ :: ⟨Y,columnSum y Y⟩ :: ⟨W,columnSum z W⟩ ::
      baseRows L W e f g h j k r s u v w
  have hchain : PhysicalChain spec1 qs (columnSum d L) := by
    exact ⟨hfitX,link_columns _ _ _ _ 1 (Or.inr rfl) hxc hxy,
      hfitY,link_columns _ _ _ _ 1 (Or.inr rfl) hyc hyz,
      hfitZ,link_columns _ _ _ _ 0 (Or.inl rfl) hzc hzw,hbase⟩
  have hinit : physicalCells spec1 qs 1=initial1 := by
    rw [physical_initials spec1 qs (columnSum d L) hchain]
    simp [spec1,qs,baseRows,headCells,tailRows,chainInput,initialCell,
      initial1,hx0,hy0,hz0,hw0,hv0,hu0,hs0,hr0,hk0,hj0,hh0,hg0,hf0,he0,hd0]
  have hwidth (i : Nat) (hi : i≤8) :
      ∀ b, b∈qs → i<b.width := by
    intro b hb
    simp only [qs,baseRows,tailRows,List.mem_cons,List.mem_singleton,
      List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> omega
  have hstep (i : Nat) (hi0 : 0<i) (hi : i≤8) :
      Next spec1 i (columnSum d L i)
        (physicalCells spec1 qs i)
        (physicalCells spec1 qs (i+1)) := by
    exact physical_next _ _ _ _ _ i hchain hi0 (hwidth i hi)
  have h1 := hstep 1 (by decide) (by decide)
  rw [hd1] at h1
  have h2 := hstep 2 (by decide) (by decide)
  rw [hdz 2 (by decide) (by decide)] at h2
  have h3 := hstep 3 (by decide) (by decide)
  rw [hdz 3 (by decide) (by decide)] at h3
  have h4 := hstep 4 (by decide) (by decide)
  rw [hdz 4 (by decide) (by decide)] at h4
  have h5 := hstep 5 (by decide) (by decide)
  rw [hdz 5 (by decide) (by decide)] at h5
  have h6 := hstep 6 (by decide) (by decide)
  rw [hd6] at h6
  have h7 := hstep 7 (by decide) (by decide)
  rw [hd7] at h7
  have h8 := hstep 8 (by decide) (by decide)
  exact case1_continuation_impossible (fun i => physicalCells spec1 qs i)
    (columnSum d L 8) hinit h1 h2 h3 h4 h5 h6 h7 h8

private theorem physical_case2_impossible
    (t L W Y X : Nat) (d e f g h j k r s u v w z y x : Nat → Nat)
    (hwide : 16≤L)
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11)
    (H : FourteenRows t L 4 W d e f g h j k r s u v w)
    (hz : Canonical (orbit 196 (t-12)) z W)
    (hzc : carry (columnSum z W) W=0)
    (hzp : wordPrefix (columnSum z W) 3=[1,5,7])
    (hzw : ImageLink (columnSum z W) W (columnSum w W) W)
    (hy : Canonical (orbit 196 (t-13)) y Y)
    (hYW : Y+1=W) (hyc : carry (columnSum y Y) Y=1)
    (hyp : wordPrefix (columnSum y Y) 3=[10,13,12])
    (hyz : ImageLink (columnSum y Y) Y (columnSum z W) W)
    (hx : Canonical (orbit 196 (t-14)) x X)
    (hXY : X+0=Y) (hxc : carry (columnSum x X) X=0)
    (hxp : wordPrefix (columnSum x X) 3=[5,6,16])
    (hxy : ImageLink (columnSum x X) X (columnSum y Y) Y) : False := by
  have hW := H.width
  have hfitX := fit_prefix X 0 5 6 16 _ (canonical_admissible _ _ _ hx)
    (Or.inl rfl) hxc hxp
  have hfitY := fit_prefix Y 1 10 13 12 _ (canonical_admissible _ _ _ hy)
    (Or.inr rfl) hyc hyp
  have hfitZ := fit_prefix W 0 1 5 7 _ (canonical_admissible _ _ _ hz)
    (Or.inl rfl) hzc hzp
  have hbase := base_chain t L 4 W d e f g h j k r s u v w (by decide) H
  obtain ⟨hd0,hd1,hdz,hd6,hd7⟩ := target_values (columnSum d L) 4 hp
  have he0 := (prefix_values _ 5 15 9
    (source_three _ 4 (by decide) H.four.e_prefix)).1
  have hf0 := (prefix_values _ 2 17 14 H.four.f_prefix).1
  have hg0 := (prefix_values _ 1 8 17 H.four.g_prefix).1
  have hh0 := (prefix_values _ 10 7 9 H.four.h_prefix).1
  have hj0 := (prefix_values _ 9 17 1 H.j_prefix).1
  have hk0 := (prefix_values _ 4 18 10 H.k_prefix).1
  have hr0 := (prefix_values _ 2 9 5 H.r_prefix).1
  have hs0 := (prefix_values _ 1 4 12 H.s_prefix).1
  have hu0 := (prefix_values _ 10 3 9 H.u_prefix).1
  have hv0 := (prefix_values _ 5 1 9 H.v_prefix).1
  have hw0 := (prefix_values _ 2 10 14 H.w_prefix).1
  have hz0 := (prefix_values _ 1 5 7 hzp).1
  have hy0 := (prefix_values _ 10 13 12 hyp).1
  have hx0 := (prefix_values _ 5 6 16 hxp).1
  let qs : List Row :=
    ⟨X,columnSum x X⟩ :: ⟨Y,columnSum y Y⟩ :: ⟨W,columnSum z W⟩ ::
      baseRows L W e f g h j k r s u v w
  have hchain : PhysicalChain spec2 qs (columnSum d L) := by
    exact ⟨hfitX,link_columns _ _ _ _ 0 (Or.inl rfl) hxc hxy,
      hfitY,link_columns _ _ _ _ 1 (Or.inr rfl) hyc hyz,
      hfitZ,link_columns _ _ _ _ 0 (Or.inl rfl) hzc hzw,hbase⟩
  have hinit : physicalCells spec2 qs 1=initial2 := by
    rw [physical_initials spec2 qs (columnSum d L) hchain]
    simp [spec2,qs,baseRows,headCells,tailRows,chainInput,initialCell,
      initial2,hx0,hy0,hz0,hw0,hv0,hu0,hs0,hr0,hk0,hj0,hh0,hg0,hf0,he0,hd0]
  have hwidth (i : Nat) (hi : i≤8) :
      ∀ b, b∈qs → i<b.width := by
    intro b hb
    simp only [qs,baseRows,tailRows,List.mem_cons,List.mem_singleton,
      List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> omega
  have hstep (i : Nat) (hi0 : 0<i) (hi : i≤8) :
      Next spec2 i (columnSum d L i)
        (physicalCells spec2 qs i)
        (physicalCells spec2 qs (i+1)) := by
    exact physical_next _ _ _ _ _ i hchain hi0 (hwidth i hi)
  have h1 := hstep 1 (by decide) (by decide)
  rw [hd1] at h1
  have h2 := hstep 2 (by decide) (by decide)
  rw [hdz 2 (by decide) (by decide)] at h2
  have h3 := hstep 3 (by decide) (by decide)
  rw [hdz 3 (by decide) (by decide)] at h3
  have h4 := hstep 4 (by decide) (by decide)
  rw [hdz 4 (by decide) (by decide)] at h4
  have h5 := hstep 5 (by decide) (by decide)
  rw [hdz 5 (by decide) (by decide)] at h5
  have h6 := hstep 6 (by decide) (by decide)
  rw [hd6] at h6
  have h7 := hstep 7 (by decide) (by decide)
  rw [hd7] at h7
  have h8 := hstep 8 (by decide) (by decide)
  exact case2_continuation_impossible (fun i => physicalCells spec2 qs i)
    (columnSum d L 8) hinit h1 h2 h3 h4 h5 h6 h7 h8

/-- The supplied first history has no genuine continuation at column8. -/
theorem first_tail_fourteenth_continuation_impossible
    (t L W : Nat) (d e f g h j k r s u v w : Nat → Nat)
    (hwide : 16≤L)
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11)
    (H : FourteenRows t L 4 W d e f g h j k r s u v w)
    (hprevious : FirstTailFourteenth t W w) : False := by
  obtain ⟨z,y,Y,hz,hzc,hzp,hzw,hy,hYW,hyc,hcases,hyz⟩ := hprevious
  rcases hcases with ⟨hyp,holder⟩ | ⟨hyp,holder⟩
  · rcases holder with hseven | hsixteen
    · obtain ⟨x,X,hx,hXY,hxc,hxp,hxy⟩ := hseven
      have hx' : Canonical (orbit 196 (t-14)) x X := by
        simpa only [show t-13-1=t-14 by omega] using hx
      have hxy' : ImageLink (columnSum x X) X (columnSum y Y) Y := ⟨hxy.1,hxy.2⟩
      exact physical_case0_impossible t L W Y X d e f g h j k r s u v w z y x
        hwide hp H hz hzc hzp hzw hy hYW hyc hyp hyz hx' hXY hxc hxp hxy'
    · obtain ⟨x,X,hx,hXY,hxc,hxp,hxy⟩ := hsixteen
      have hx' : Canonical (orbit 196 (t-14)) x X := by
        simpa only [show t-13-1=t-14 by omega] using hx
      have hxy' : ImageLink (columnSum x X) X (columnSum y Y) Y := ⟨hxy.1,hxy.2⟩
      exact physical_case1_impossible t L W Y X d e f g h j k r s u v w z y x
        hwide hp H hz hzc hzp hzw hy hYW hyc hyp hyz hx' hXY hxc hxp hxy'
  · obtain ⟨x,X,hx,hXY,hxc,hxp,hxy⟩ := holder
    have hx' : Canonical (orbit 196 (t-14)) x X := by
      simpa only [show t-13-1=t-14 by omega] using hx
    have hxy' : ImageLink (columnSum x X) X (columnSum y Y) Y := ⟨hxy.1,hxy.2⟩
    exact physical_case2_impossible t L W Y X d e f g h j k r s u v w z y x
      hwide hp H hz hzc hzp hzw hy hYW hyc hyp hyz hx' hXY hxc hxp hxy'

/-- The unchanged separate second history, with its original witnesses. -/
def SecondTail (t K : Nat) (s : Nat → Nat) : Prop :=
  ∃ u v w : Nat → Nat,
    Canonical (orbit 196 (t-9)) u (K-1) ∧
    Canonical (orbit 196 (t-10)) v (K-1) ∧
    Canonical (orbit 196 (t-11)) w (K-1) ∧
    carry (columnSum u (K-1)) (K-1)=1 ∧
    carry (columnSum v (K-1)) (K-1)=0 ∧
    carry (columnSum w (K-1)) (K-1)=0 ∧
    wordPrefix (columnSum u (K-1)) 3=[10,3,9] ∧
    wordPrefix (columnSum v (K-1)) 3=[5,1,14] ∧
    wordPrefix (columnSum w (K-1)) 3=[2,10,16] ∧
    (Actual196BTwoTenPredecessors.Previous (t-11) (K-1) w 0 [1,5,8] ∨
     Actual196BTwoTenPredecessors.Previous (t-11) (K-1) w 1 [11,8,8] ∨
     Actual196BTwoTenPredecessors.Previous (t-11) (K-1) w 1 [11,8,17]) ∧
    ImageLink (columnSum u (K-1)) (K-1) (columnSum s K) K ∧
    ImageLink (columnSum v (K-1)) (K-1) (columnSum u (K-1)) (K-1) ∧
    ImageLink (columnSum w (K-1)) (K-1) (columnSum v (K-1)) (K-1)

theorem actual_B11_gap_four_second_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 108≤t) (hwide : 16≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11) :
    ∃ e f g h j k r s : Nat → Nat,
      Actual196BSourceHistory.FourRows (t-1) L 4 e f g h j ∧
      ImageLink (columnSum e L) L (columnSum d L) L ∧
      Canonical (orbit 196 (t-6)) k (L-2) ∧
      ImageLink (columnSum k (L-2)) (L-2) (columnSum j (L-2)) (L-2) ∧
      carry (columnSum k (L-2)) (L-2)=0 ∧
      wordPrefix (columnSum k (L-2)) 3=[4,18,10] ∧
      wordPrefix (columnSum j (L-2)) 3=[9,17,1] ∧
      Canonical (orbit 196 (t-7)) r (L-2) ∧
      Canonical (orbit 196 (t-8)) s (L-2) ∧
      carry (columnSum r (L-2)) (L-2)=0 ∧
      carry (columnSum s (L-2)) (L-2)=0 ∧
      wordPrefix (columnSum r (L-2)) 3=[2,9,5] ∧
      wordPrefix (columnSum s (L-2)) 3=[1,4,12] ∧
      ImageLink (columnSum r (L-2)) (L-2) (columnSum k (L-2)) (L-2) ∧
      ImageLink (columnSum s (L-2)) (L-2) (columnSum r (L-2)) (L-2) ∧
      SecondTail t (L-2) s := by
  obtain ⟨e,f,g,h,j,k,r,s,hist,hed,hk,hkj,hkc,hkp,hjp,
    hr,hs,hrc,hsc,hrp,hsp,hrk,hsr,htail⟩ :=
    Actual196BFiveTwoSixHistory.actual_B11_gap_four_fourteenth_histories
      t L d ht hwide hd hp
  have hretained : SecondTail t (L-2) s := by
    obtain ⟨u,v,w,hu,hv,hw,huc,hvc,hwc,hup,hcases,hus,hvu,hwv⟩ := htail
    rcases hcases with ⟨hvp,hwp,hprevious⟩ | ⟨hvp,hwp,hprevious⟩
    ·
      have H : FourteenRows t L 4 ((L-2)-1) d e f g h j k r s u v w :=
        { width := by omega
          four := hist
          ed := hed
          k_can := hk
          r_can := hr
          s_can := hs
          u_can := hu
          v_can := hv
          w_can := hw
          k_carry := hkc
          r_carry := hrc
          s_carry := hsc
          u_carry := huc
          v_carry := hvc
          w_carry := hwc
          k_prefix := hkp
          r_prefix := hrp
          s_prefix := hsp
          u_prefix := hup
          v_prefix := hvp
          w_prefix := hwp
          j_prefix := hjp
          kj := hkj
          rk := hrk
          sr := hsr
          us := hus
          vu := hvu
          wv := hwv }
      exact False.elim (first_tail_fourteenth_continuation_impossible
        t L ((L-2)-1) d e f g h j k r s u v w hwide hp H hprevious)
    · exact ⟨u,v,w,hu,hv,hw,huc,hvc,hwc,hup,hvp,hwp,hprevious,hus,hvu,hwv⟩
  exact ⟨e,f,g,h,j,k,r,s,hist,hed,hk,hkj,hkc,hkp,hjp,
    hr,hs,hrc,hsc,hrp,hsp,hrk,hsr,hretained⟩

#print axioms first_tail_fourteenth_continuation_impossible
#print axioms actual_B11_gap_four_second_history

end Actual196BFirstGapFourContinuationHistory
