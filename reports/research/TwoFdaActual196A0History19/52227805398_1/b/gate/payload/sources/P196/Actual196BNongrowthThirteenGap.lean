import P196.Actual196BLateTwoHistory
import P196.Actual196BSeventeenShortGaps
import P196.Actual196BNongrowthThirteenGapFinite
import P196.Actual196BTwoThirteenPredecessors

/-!
The retained tenth [5,6,9] branch cannot produce B gap four.
The same original eleven-row witnesses are retained. Only their oldest
actual [2,13,9] row is extended by the two genuine predecessors supplied
by BTwoThirteenPredecessors; no additional W3 or late-age premise is used.

The original orbit endpoint consequently keeps exactly the two nongrowing
tenth/eleventh alternatives ([5,1,9],[2,10,14]) and
([5,1,14],[2,10,16]) when m=4. Growing m=4 is excluded through the already
authored same-witness BG45 lower bound. All prerequisites remain pending
their own independent review and strict validation.

Thirteen physical/prefix helpers are exact attributed copies from
BLateTwoHistory315bb519. fit_head is copied from BNongrowthFiveGap aee56e68,
and prefix_two from NineFive61aabb. No helper novelty is claimed.
No global B, first-hit, or decimal196 conclusion is claimed.
-/
namespace Actual196BNongrowthThirteenGap

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open Actual196AZeroTagTwoFourteenClock Actual196AZeroTagTwoFourteenPhysical
open Actual196BEighteenTwoPredecessors
open Actual196BLateTwoHistory Actual196BLateTwoFinite
open Actual196BNongrowthThirteenGapFinite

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

private def baseRows (L W : Nat) (e f g h j k r s u v : Nat → Nat) : List Row :=
  ⟨W,columnSum v W⟩ :: ⟨W,columnSum u W⟩ ::
    ⟨L-2,columnSum s (L-2)⟩ :: ⟨L-2,columnSum r (L-2)⟩ ::
    ⟨L-2,columnSum k (L-2)⟩ :: tailRows L e f g h j

private theorem base_chain (t L m W : Nat) (d e f g h j k r s u v : Nat → Nat)
    (hm : 1≤m) (H : TenRows t L m W d e f g h j k r s u v) :
    PhysicalChain baseSpec (baseRows L W e f g h j k r s u v) (columnSum d L) := by
  have htail := tail_chain t L m d e f g h j hm H.four H.j_prefix H.ed
  exact ⟨fit_prefix W 0 5 6 9 _ (canonical_admissible _ _ _ H.v_can)
      (Or.inl rfl) H.v_carry H.v_prefix,
    link_columns _ _ _ _ 0 (Or.inl rfl) H.v_carry H.vu,
    fit_prefix W 1 10 12 18 _ (canonical_admissible _ _ _ H.u_can)
      (Or.inr rfl) H.u_carry H.u_prefix,
    link_columns _ _ _ _ 1 (Or.inr rfl) H.u_carry H.us,
    fit_prefix (L-2) 0 1 4 12 _ (canonical_admissible _ _ _ H.s_can)
      (Or.inl rfl) H.s_carry H.s_prefix,
    link_columns _ _ _ _ 0 (Or.inl rfl) H.s_carry H.sr,
    fit_prefix (L-2) 0 2 9 5 _ (canonical_admissible _ _ _ H.r_can)
      (Or.inl rfl) H.r_carry H.r_prefix,
    link_columns _ _ _ _ 0 (Or.inl rfl) H.r_carry H.rk,
    fit_prefix (L-2) 0 4 18 10 _ (canonical_admissible _ _ _ H.k_can)
      (Or.inl rfl) H.k_carry H.k_prefix,
    link_columns _ _ _ _ 0 (Or.inl rfl) H.k_carry H.kj,htail⟩

private theorem fit_head (N g a : Nat) (q : Nat → Nat)
    (ha : Admissible N q) (hg : g=0 ∨ g=1)
    (hc : carry q N=g) (h0 : q 0=a) :
    Compatible ⟨g,[a]⟩ ⟨N,q⟩ := by
  refine ⟨ha,hg,hc,?_⟩
  intro i _hi
  cases i with
  | zero => exact h0
  | succ i => simp [PrefixOK]

private theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2=[q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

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


theorem coupled_thirteen_gap_four_impossible
    (t L W : Nat) (d e f g h j k r s u v w : Nat → Nat)
    (ht : 13≤t) (hwide : 16≤L)
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11)
    (H : TenRows t L 4 W d e f g h j k r s u v)
    (hw : Canonical (orbit 196 (t-11)) w W)
    (hwc : carry (columnSum w W) W=0)
    (hwp : wordPrefix (columnSum w W) 3=[2,13,9])
    (hwv : ImageLink (columnSum w W) W (columnSum v W) W) : False := by
  have hW := H.width
  have hwvals := prefix_values (columnSum w W) 2 13 9 hwp
  have hwp2 : wordPrefix (columnSum w W) 2=[2,13] := by
    rw [prefix_two,hwvals.1,hwvals.2.1]
  obtain ⟨y,z,Z,hy,hz,_hZlarge,hZW,hyc,hyp,hzc,hz0,hyw,hzy⟩ :=
    Actual196BTwoThirteenPredecessors.actual_two_thirteen_previous
      (t-11) W w (by omega) (by omega) hw hwp2
  have hy' : Canonical (orbit 196 (t-12)) y W := by
    simpa only [show t-11-1=t-12 by omega] using hy
  have hz' : Canonical (orbit 196 (t-13)) z Z := by
    simpa only [show t-11-2=t-13 by omega] using hz
  have hyv : columnSum y W 0=1 ∧ columnSum y W 1=6 := by
    have heq := (prefix_two (columnSum y W)).symm.trans hyp
    simpa using heq
  have hyw' : ImageLink (columnSum y W) W (columnSum w W) W :=
    ⟨hyw.1,hyw.2⟩
  have hzy' : ImageLink (columnSum z Z) Z (columnSum y W) W :=
    ⟨hzy.1,hzy.2⟩
  have hfitW := fit_prefix W 0 2 13 9 _ (canonical_admissible _ _ _ hw)
    (Or.inl rfl) hwc hwp
  have hfitY := fit_two W 0 1 6 _ (canonical_admissible _ _ _ hy')
    (Or.inl rfl) hyc hyv.1 hyv.2
  have hfitZ := fit_head Z 1 10 _ (canonical_admissible _ _ _ hz')
    (Or.inr rfl) hzc hz0
  have hbase := base_chain t L 4 W d e f g h j k r s u v (by decide) H
  obtain ⟨hd0,hd1,hdz,hdr0,hdr1⟩ := target_values (columnSum d L) 4 hp
  have he0 := (prefix_values _ 5 15 9
    (source_three _ 4 (by decide) H.four.e_prefix)).1
  have hf0 := (prefix_values _ 2 17 14 H.four.f_prefix).1
  have hg0 := (prefix_values _ 1 8 17 H.four.g_prefix).1
  have hh0 := (prefix_values _ 10 7 9 H.four.h_prefix).1
  have hj0 := (prefix_values _ 9 17 1 H.j_prefix).1
  have hk0 := (prefix_values _ 4 18 10 H.k_prefix).1
  have hr0 := (prefix_values _ 2 9 5 H.r_prefix).1
  have hs0 := (prefix_values _ 1 4 12 H.s_prefix).1
  have hu0 := (prefix_values _ 10 12 18 H.u_prefix).1
  have hv0 := (prefix_values _ 5 6 9 H.v_prefix).1
  let qs : List Row :=
    ⟨Z,columnSum z Z⟩ :: ⟨W,columnSum y W⟩ :: ⟨W,columnSum w W⟩ ::
      baseRows L W e f g h j k r s u v
  have hchain : PhysicalChain specThirteen qs (columnSum d L) := by
    exact ⟨hfitZ,link_columns _ _ _ _ 1 (Or.inr rfl) hzc hzy',
      hfitY,link_columns _ _ _ _ 0 (Or.inl rfl) hyc hyw',
      hfitW,link_columns _ _ _ _ 0 (Or.inl rfl) hwc hwv,hbase⟩
  have hinit : physicalCells specThirteen qs 1=initialThirteen := by
    rw [physical_initials specThirteen qs (columnSum d L) hchain]
    simp [specThirteen,qs,baseRows,headCells,tailRows,chainInput,initialCell,
      initialThirteen,hz0,hyv.1,hwvals.1,hv0,hu0,hs0,hr0,hk0,
      hj0,hh0,hg0,hf0,he0,hd0]
  have hstep (i : Nat) (hi0 : 0<i) (hi : i≤7) :
      Next specThirteen i (columnSum d L i)
        (physicalCells specThirteen qs i)
        (physicalCells specThirteen qs (i+1)) := by
    apply physical_next _ _ _ _ _ i hchain hi0
    intro a ha
    simp only [qs,baseRows,tailRows,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> omega
  have h1 := hstep 1 (by decide) (by decide)
  rw [hd1] at h1
  have hzout (i : Nat) (hlo : 2≤i) (hhi : i≤5) :
      Next specThirteen i 0
        (physicalCells specThirteen qs i)
        (physicalCells specThirteen qs (i+1)) := by
    have hh := hstep i (by omega) (by omega)
    rw [hdz i hlo (by omega)] at hh
    exact hh
  have hrout0 := hstep 6 (by decide) (by decide)
  have hrout1 := hstep 7 (by decide) (by decide)
  rw [hdr0] at hrout0
  rw [hdr1] at hrout1
  exact thirteen_gap_impossible
    (fun i => physicalCells specThirteen qs i) hinit h1 hzout hrout0 hrout1

theorem ten_rows_gap_four_impossible
    (t L W : Nat) (d e f g h j k r s u v : Nat → Nat)
    (ht : 13≤t) (hwide : 16≤L)
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11)
    (H : TenRows t L 4 W d e f g h j k r s u v) : False := by
  obtain ⟨w,Z,hw,hZ,hwc,hwp,hwv⟩ :=
    Actual196BLateTwoHistory.tenth_five_six_predecessor
      t L 4 W d e f g h j k r s u v ht (by decide) (by omega) hp H
  have hZW : Z=W := by omega
  subst Z
  rw [show (t-10)-1=t-11 by omega] at hw
  exact coupled_thirteen_gap_four_impossible
    t L W d e f g h j k r s u v w ht hwide hp H hw hwc hwp hwv


def RetainedFourTail (t K : Nat) (s : Nat → Nat) : Prop :=
  ∃ u v w : Nat → Nat,
    Canonical (orbit 196 (t-9)) u (K-1) ∧
    Canonical (orbit 196 (t-10)) v (K-1) ∧
    Canonical (orbit 196 (t-11)) w (K-1) ∧
    carry (columnSum u (K-1)) (K-1)=1 ∧
    carry (columnSum v (K-1)) (K-1)=0 ∧
    carry (columnSum w (K-1)) (K-1)=0 ∧
    wordPrefix (columnSum u (K-1)) 3=[10,3,9] ∧
    ((wordPrefix (columnSum v (K-1)) 3=[5,1,9] ∧
      wordPrefix (columnSum w (K-1)) 3=[2,10,14]) ∨
     (wordPrefix (columnSum v (K-1)) 3=[5,1,14] ∧
      wordPrefix (columnSum w (K-1)) 3=[2,10,16])) ∧
    ImageLink (columnSum u (K-1)) (K-1) (columnSum s K) K ∧
    ImageLink (columnSum v (K-1)) (K-1) (columnSum u (K-1)) (K-1) ∧
    ImageLink (columnSum w (K-1)) (K-1) (columnSum v (K-1)) (K-1)

/-- The selected original witnesses remain coupled; two nongrowing alternatives remain. -/
theorem actual_B11_gap_four_two_histories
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
      RetainedFourTail t (L-2) s := by
  obtain ⟨e,f,g,h,j,k,K,hist,hed,hk,hkj,hcases⟩ :=
    Actual196BLateTwoHistory.actual_B11_eleventh_histories
      t L 4 d ht (by decide) (by omega) hd hp
  rcases hcases with hn | ⟨hK,hkc,hkp,hjp,hgrowth⟩
  · obtain ⟨hK,hkc,hkp,hjp,r,s,hr,hs,hrc,hsc,hrp,hsp,hrk,hsr,htail⟩ := hn
    subst K
    have hretained : RetainedFourTail t (L-2) s := by
      obtain ⟨u,v,w,hu,hv,hw,huc,hvc,hwc,hprefix,hus,hvu,hwv⟩ := htail
      rcases hprefix with ⟨hup,hvp,hwp⟩ | ⟨hup,hvp,hwp⟩ | ⟨hup,hvp,hwp⟩
      · exact ⟨u,v,w,hu,hv,hw,huc,hvc,hwc,hup,
          Or.inl ⟨hvp,hwp⟩,hus,hvu,hwv⟩
      · exact ⟨u,v,w,hu,hv,hw,huc,hvc,hwc,hup,
          Or.inr ⟨hvp,hwp⟩,hus,hvu,hwv⟩
      · have H : TenRows t L 4 ((L-2)-1) d e f g h j k r s u v :=
          { width := by omega
            four := hist
            ed := hed
            k_can := hk
            r_can := hr
            s_can := hs
            u_can := hu
            v_can := hv
            k_carry := hkc
            r_carry := hrc
            s_carry := hsc
            u_carry := huc
            v_carry := hvc
            k_prefix := hkp
            r_prefix := hrp
            s_prefix := hsp
            u_prefix := hup
            v_prefix := hvp
            j_prefix := hjp
            kj := hkj
            rk := hrk
            sr := hsr
            us := hus
            vu := hvu }
        exact False.elim (coupled_thirteen_gap_four_impossible
          t L ((L-2)-1) d e f g h j k r s u v w
          (by omega) hwide hp H hw hwc hwp hwv)
    exact ⟨e,f,g,h,j,k,r,s,hist,hed,hk,hkj,hkc,hkp,hjp,
      hr,hs,hrc,hsc,hrp,hsp,hrk,hsr,hretained⟩
  · have hbound := Actual196BSeventeenShortGaps.growing_sixth_gap_lower
      t L 4 K d e f g h j k (by decide) (by omega)
      hp hist hed hk hK hkc hkp hjp hkj hgrowth
    omega

#print axioms coupled_thirteen_gap_four_impossible
#print axioms ten_rows_gap_four_impossible
#print axioms actual_B11_gap_four_two_histories

end Actual196BNongrowthThirteenGap
