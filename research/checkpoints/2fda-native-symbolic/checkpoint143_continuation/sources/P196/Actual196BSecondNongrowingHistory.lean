import P196.Actual196BGapFourNongrowingSecondHistory
import P196.Actual196BOneFivePredecessors
import P196.Actual196BSecondNongrowingHistoryFinite

/-!
The current combined second-nongrowing endpoint is called once.
Its canonical rows, both carry directions, exact widths, and all
forward links are retained in the same thirteen-row tuple.
The finite bridge needs the ninth output coefficient to be binary.
The final endpoint derives that condition from the same actual row,
its overflow carry, and its next palindrome.
All new source conclusions remain pending independent review and
strict compilation.
-/
namespace Actual196BSecondNongrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open Actual196AZeroTagTwoFourteenClock Actual196AZeroTagTwoFourteenPhysical
open Actual196BEighteenTwoPredecessors
open Actual196BSecondGrowingSeventeenHistory (SixteenRows)
open Actual196BSecondNongrowingHistoryFinite
open Actual196BSecondNongrowingDepthFiveExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

structure ThirteenRows (t L W Y b c : Nat)
    (d e f g h j k r s u v w z y : Nat → Nat) : Prop where
  history : SixteenRows t L 4 W d e f g h j k r s u v w
  z_can : Canonical (orbit 196 (t-12)) z W
  y_can : Canonical (orbit 196 (t-13)) y Y
  width : Y+1=W
  z_carry : carry (columnSum z W) W=0
  y_carry : carry (columnSum y Y) Y=1
  z_prefix : wordPrefix (columnSum z W) 3=[1,5,8]
  y_prefix : wordPrefix (columnSum y Y) 3=[10,b,c]
  second : b=4 ∨ b=13
  third : c=4 ∨ c=13
  zw : ImageLink (columnSum z W) W (columnSum w W) W
  yz : ImageLink (columnSum y Y) Y (columnSum z W) W

def SurvivingHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ W Y b c : Nat, ∃ e f g h j k r s u v w z y : Nat → Nat,
    ThirteenRows t L W Y b c d e f g h j k r s u v w z y ∧
    wordPrefix (columnSum y Y) 9∈survivors b c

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
  [⟨0,[2,10,16]⟩,⟨0,[5,1,14]⟩,⟨1,[10,3,9]⟩,⟨0,[1,4,12]⟩,
   ⟨0,[2,9,5]⟩,⟨0,[4,18,10]⟩,⟨1,[9,17,1]⟩,⟨1,[10,7,9]⟩,
   ⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]

private def baseRows (L W : Nat) (e f g h j k r s u v w : Nat → Nat) : List Row :=
  ⟨W,columnSum w W⟩ :: ⟨W,columnSum v W⟩ :: ⟨W,columnSum u W⟩ ::
  ⟨L-2,columnSum s (L-2)⟩ :: ⟨L-2,columnSum r (L-2)⟩ ::
  ⟨L-2,columnSum k (L-2)⟩ :: tailRows L e f g h j

private theorem base_chain (t L m W : Nat) (d e f g h j k r s u v w : Nat → Nat)
    (hm : 1≤m) (H : SixteenRows t L m W d e f g h j k r s u v w) :
    PhysicalChain baseSpec (baseRows L W e f g h j k r s u v w) (columnSum d L) := by
  refine ⟨fit_prefix W 0 2 10 16 _ (canonical_admissible _ _ _ H.w_can)
    (Or.inl rfl) H.w_carry H.w_prefix,?_,
    fit_prefix W 0 5 1 14 _ (canonical_admissible _ _ _ H.v_can)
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

/-- Eight emissions retain the same oldest row and the complete carry state. -/
theorem supplied_history_restricted
    (t L W Y b c : Nat) (d e f g h j k r s u v w z y : Nat → Nat)
    (ht : 108≤t) (hwide : 16≤L)
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11)
    (hbinary8 : columnSum d L 8=0 ∨ columnSum d L 8=11)
    (R : ThirteenRows t L W Y b c d e f g h j k r s u v w z y) :
    wordPrefix (columnSum y Y) 9∈survivors b c := by
  have H := R.history
  have hW := H.width
  have hY := R.width
  have hfitY := fit_prefix Y 1 10 b c _ (canonical_admissible _ _ _ R.y_can)
    (Or.inr rfl) R.y_carry R.y_prefix
  have hfitZ := fit_prefix W 0 1 5 8 _ (canonical_admissible _ _ _ R.z_can)
    (Or.inl rfl) R.z_carry R.z_prefix
  have hbase := base_chain t L 4 W d e f g h j k r s u v w (by omega) H
  obtain ⟨hd0,hd1,hdz,hdr0,hdr1⟩ := target_values (columnSum d L) 4 hp
  have he0 := (prefix_values _ 5 15 9
    (source_three _ 4 (by omega) H.four.e_prefix)).1
  have hf0 := (prefix_values _ 2 17 14 H.four.f_prefix).1
  have hg0 := (prefix_values _ 1 8 17 H.four.g_prefix).1
  have hh0 := (prefix_values _ 10 7 9 H.four.h_prefix).1
  have hj0 := (prefix_values _ 9 17 1 H.j_prefix).1
  have hk0 := (prefix_values _ 4 18 10 H.k_prefix).1
  have hr0 := (prefix_values _ 2 9 5 H.r_prefix).1
  have hs0 := (prefix_values _ 1 4 12 H.s_prefix).1
  have hu0 := (prefix_values _ 10 3 9 H.u_prefix).1
  have hv0 := (prefix_values _ 5 1 14 H.v_prefix).1
  have hw0 := (prefix_values _ 2 10 16 H.w_prefix).1
  have hz0 := (prefix_values _ 1 5 8 R.z_prefix).1
  obtain ⟨hy0,hy1,hy2⟩ := prefix_values _ 10 b c R.y_prefix
  let qs : List Row :=
    ⟨Y,columnSum y Y⟩ :: ⟨W,columnSum z W⟩ ::
      baseRows L W e f g h j k r s u v w
  have hchain : PhysicalChain (specs b c) qs (columnSum d L) := by
    exact ⟨hfitY,link_columns _ _ _ _ 1 (Or.inr rfl) R.y_carry R.yz,
      hfitZ,link_columns _ _ _ _ 0 (Or.inl rfl) R.z_carry R.zw,hbase⟩
  have hinit : physicalCells (specs b c) qs 1=initial := by
    rw [physical_initials (specs b c) qs (columnSum d L) hchain]
    change
      [initialCell 1 (columnSum y Y 0) (columnSum z W 0),
       initialCell 0 (columnSum z W 0) (columnSum w W 0),
       initialCell 0 (columnSum w W 0) (columnSum v W 0),
       initialCell 0 (columnSum v W 0) (columnSum u W 0),
       initialCell 1 (columnSum u W 0) (columnSum s (L-2) 0),
       initialCell 0 (columnSum s (L-2) 0) (columnSum r (L-2) 0),
       initialCell 0 (columnSum r (L-2) 0) (columnSum k (L-2) 0),
       initialCell 0 (columnSum k (L-2) 0) (columnSum j (L-2) 0),
       initialCell 1 (columnSum j (L-2) 0) (columnSum h (L-1) 0),
       initialCell 1 (columnSum h (L-1) 0) (columnSum g L 0),
       initialCell 0 (columnSum g L 0) (columnSum f L 0),
       initialCell 0 (columnSum f L 0) (columnSum e L 0),
       initialCell 0 (columnSum e L 0) (columnSum d L 0)]=initial
    rw [hy0,hz0,hw0,hv0,hu0,hs0,hr0,hk0,hj0,hh0,hg0,hf0,he0,hd0]
    rfl
  have hwidth (i : Nat) (hi : i≤8) :
      ∀ a, a∈qs → i<a.width := by
    intro a ha
    simp only [qs,baseRows,tailRows,List.mem_cons,List.mem_singleton,
      List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> omega
  have hout (i : Nat) (hi1 : 1≤i) (hi8 : i≤8) :
      OutputAllowed i (columnSum d L i) := by
    have hi : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hd1
    · exact hdz 2 (by decide) (by decide)
    · exact hdz 3 (by decide) (by decide)
    · exact hdz 4 (by decide) (by decide)
    · exact hdz 5 (by decide) (by decide)
    · exact hdr0
    · exact hdr1
    · exact hbinary8
  have hbound (i : Nat) (_hi1 : 1≤i) (hi8 : i≤8) :
      columnSum y Y i≤18 :=
    (canonical_admissible _ _ _ R.y_can).2.2.1 i (by omega)
  have hsteps (i : Nat) (hi1 : 1≤i) (hi8 : i≤8) :
      (columnSum d L i,physicalCells (specs b c) qs (i+1))∈
        follow (specs b c) (physicalCells (specs b c) qs i) i
          (columnSum y Y i) := by
    have hf := physical_follow (specs b c) qs (columnSum d L) i hchain
      (by omega) (hwidth i hi8)
    exact hf
  have hmem := oldest_word_restricted b c R.second R.third
    (fun i => physicalCells (specs b c) qs i)
    (columnSum y Y) (columnSum d L) hinit hbound hout hsteps
  have hinput :
      [10,b,c] ++ suffixWord (columnSum y Y) 6 =
        wordPrefix (columnSum y Y) 9 := by
    rw [wordPrefix_eq_range_map]
    change
      [10,b,c,columnSum y Y 3,columnSum y Y 4,columnSum y Y 5,
        columnSum y Y 6,columnSum y Y 7,columnSum y Y 8]=
      [columnSum y Y 0,columnSum y Y 1,columnSum y Y 2,
        columnSum y Y 3,columnSum y Y 4,columnSum y Y 5,
        columnSum y Y 6,columnSum y Y 7,columnSum y Y 8]
    rw [hy0,hy1,hy2]
  rw [hinput] at hmem
  rcases case_word_partition b c R.second R.third _ hmem with hbad | hgood
  · exact False.elim
      (late_oldest_excluded_nine_impossible t Y y ht R.y_can hbad)
  · exact hgood

/-- The lower-level endpoint keeps the ninth binary coefficient explicit. -/
theorem actual_B11_gap_four_nongrowing_survivor_history_binary
    (t L : Nat) (d : Nat → Nat)
    (ht : 108≤t) (hwide : 16≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11)
    (hbinary8 : columnSum d L 8=0 ∨ columnSum d L 8=11) :
    SurvivingHistory t L d := by
  obtain ⟨e,f,g,h,j,k,r,s,hist,hed,hk,hkj,hkc,hkp,hjp,
    hr,hs,hrc,hsc,hrp,hsp,hrk,hsr,htail⟩ :=
    Actual196BGapFourNongrowingSecondHistory.actual_B11_gap_four_nongrowing_second_history
      t L d ht hwide hd hp
  obtain ⟨u,v,w,hu,hv,hw,huc,hvc,hwc,hup,hvp,hwp,hprevious,hus,hvu,hwv⟩ :=
    htail
  let W := (L-2)-1
  have H : SixteenRows t L 4 W d e f g h j k r s u v w :=
    { width := by dsimp [W]; omega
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
  obtain ⟨z,Z,hz,hZW,hzc,hzp,hzw⟩ := hprevious
  have hZ : Z=W := by simpa only [Nat.add_zero] using hZW
  subst Z
  have hz' : Canonical (orbit 196 (t-12)) z W := by
    simpa only [show t-11-1=t-12 by omega] using hz
  have hzw' : ImageLink (columnSum z W) W (columnSum w W) W :=
    ⟨hzw.1,hzw.2⟩
  have retain (b c : Nat) (hb : b=4 ∨ b=13) (hc : c=4 ∨ c=13)
      (hprev : Actual196BOneFivePredecessors.Previous (t-12) W z 1 [10,b,c]) :
      SurvivingHistory t L d := by
    obtain ⟨y,Y,hy,hYW,hyc,hyp,hyz⟩ := hprev
    have hy' : Canonical (orbit 196 (t-13)) y Y := by
      simpa only [show t-12-1=t-13 by omega] using hy
    have hyz' : ImageLink (columnSum y Y) Y (columnSum z W) W :=
      ⟨hyz.1,hyz.2⟩
    have R : ThirteenRows t L W Y b c d e f g h j k r s u v w z y :=
      { history := H
        z_can := hz'
        y_can := hy'
        width := hYW
        z_carry := hzc
        y_carry := hyc
        z_prefix := hzp
        y_prefix := hyp
        second := hb
        third := hc
        zw := hzw'
        yz := hyz' }
    exact ⟨W,Y,b,c,e,f,g,h,j,k,r,s,u,v,w,z,y,R,
      supplied_history_restricted t L W Y b c d e f g h j k r s u v w z y
        ht hwide hp hbinary8 R⟩
  have hW := H.width
  have hcases := Actual196BOneFivePredecessors.previous_one_five_eight
    (t-12) W z (by omega) (by omega) hz' hzp
  rcases hcases with h0 | h1 | h2 | h3
  · exact retain 4 4 (Or.inl rfl) (Or.inl rfl) h0
  · exact retain 4 13 (Or.inl rfl) (Or.inr rfl) h1
  · exact retain 13 4 (Or.inr rfl) (Or.inl rfl) h2
  · exact retain 13 13 (Or.inr rfl) (Or.inr rfl) h3

/-- The next palindrome supplies the binary coefficient on this same row. -/
theorem actual_B11_gap_four_nongrowing_survivor_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 108≤t) (hwide : 16≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L=1)
    (hpal : Palindrome (step (orbit 196 t)))
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11) :
    SurvivingHistory t L d := by
  have hpvalue : Palindrome (step (value d L)) := by
    rw [hd.2.2.2]
    exact hpal
  obtain ⟨_hhead,hbinary⟩ :=
    (step_palindrome_iff_overflow d L hd.1 hd.2.1 hd.2.2.1 hc).mp hpvalue
  exact actual_B11_gap_four_nongrowing_survivor_history_binary
    t L d ht hwide hd hp (hbinary 8 (by omega))

/-- Projection of the retained tuple to the explicit 204-word set. -/
theorem actual_B11_gap_four_oldest_in_204
    (t L : Nat) (d : Nat → Nat)
    (ht : 108≤t) (hwide : 16≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L=1)
    (hpal : Palindrome (step (orbit 196 t)))
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11) :
    ∃ y Y, Canonical (orbit 196 (t-13)) y Y ∧ Y+4=L ∧
      wordPrefix (columnSum y Y) 9∈allSurvivors := by
  obtain ⟨W,Y,b,c,e,f,g,h,j,k,r,s,u,v,w,z,y,R,hmem⟩ :=
    actual_B11_gap_four_nongrowing_survivor_history t L d ht hwide hd hc hpal hp
  have hW := R.history.width
  have hY := R.width
  exact ⟨y,Y,R.y_can,by omega,
    survivor_mem_all b c R.second R.third _ hmem⟩

/-- The original thirteen rows, with the same canonical oldest input. -/
def historyRows (L W Y : Nat)
    (e f g h j k r s u v w z y : Nat → Nat) : List Row :=
  ⟨Y,columnSum y Y⟩ :: ⟨W,columnSum z W⟩ ::
    baseRows L W e f g h j k r s u v w

/-- Additive exposure of the existing physical chain and its initial frame. -/
theorem supplied_history_physical
    (t L W Y b c : Nat) (d e f g h j k r s u v w z y : Nat → Nat)
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11)
    (R : ThirteenRows t L W Y b c d e f g h j k r s u v w z y) :
    PhysicalChain (specs b c) (historyRows L W Y e f g h j k r s u v w z y)
      (columnSum d L) ∧
    physicalCells (specs b c) (historyRows L W Y e f g h j k r s u v w z y) 1=initial ∧
    ∀ i, i<Y → ∀ a, a∈historyRows L W Y e f g h j k r s u v w z y → i<a.width := by
  have H := R.history
  have hW := H.width
  have hY := R.width
  have hfitY := fit_prefix Y 1 10 b c _ (canonical_admissible _ _ _ R.y_can)
    (Or.inr rfl) R.y_carry R.y_prefix
  have hfitZ := fit_prefix W 0 1 5 8 _ (canonical_admissible _ _ _ R.z_can)
    (Or.inl rfl) R.z_carry R.z_prefix
  have hbase := base_chain t L 4 W d e f g h j k r s u v w (by omega) H
  have hd0 := (target_values (columnSum d L) 4 hp).1
  have he0 := (prefix_values _ 5 15 9
    (source_three _ 4 (by omega) H.four.e_prefix)).1
  have hf0 := (prefix_values _ 2 17 14 H.four.f_prefix).1
  have hg0 := (prefix_values _ 1 8 17 H.four.g_prefix).1
  have hh0 := (prefix_values _ 10 7 9 H.four.h_prefix).1
  have hj0 := (prefix_values _ 9 17 1 H.j_prefix).1
  have hk0 := (prefix_values _ 4 18 10 H.k_prefix).1
  have hr0 := (prefix_values _ 2 9 5 H.r_prefix).1
  have hs0 := (prefix_values _ 1 4 12 H.s_prefix).1
  have hu0 := (prefix_values _ 10 3 9 H.u_prefix).1
  have hv0 := (prefix_values _ 5 1 14 H.v_prefix).1
  have hw0 := (prefix_values _ 2 10 16 H.w_prefix).1
  have hz0 := (prefix_values _ 1 5 8 R.z_prefix).1
  have hy0 := (prefix_values _ 10 b c R.y_prefix).1
  let qs : List Row :=
    ⟨Y,columnSum y Y⟩ :: ⟨W,columnSum z W⟩ ::
      baseRows L W e f g h j k r s u v w
  have hchain : PhysicalChain (specs b c) qs (columnSum d L) := by
    exact ⟨hfitY,link_columns _ _ _ _ 1 (Or.inr rfl) R.y_carry R.yz,
      hfitZ,link_columns _ _ _ _ 0 (Or.inl rfl) R.z_carry R.zw,hbase⟩
  have hinit : physicalCells (specs b c) qs 1=initial := by
    rw [physical_initials (specs b c) qs (columnSum d L) hchain]
    change
      [initialCell 1 (columnSum y Y 0) (columnSum z W 0),
       initialCell 0 (columnSum z W 0) (columnSum w W 0),
       initialCell 0 (columnSum w W 0) (columnSum v W 0),
       initialCell 0 (columnSum v W 0) (columnSum u W 0),
       initialCell 1 (columnSum u W 0) (columnSum s (L-2) 0),
       initialCell 0 (columnSum s (L-2) 0) (columnSum r (L-2) 0),
       initialCell 0 (columnSum r (L-2) 0) (columnSum k (L-2) 0),
       initialCell 0 (columnSum k (L-2) 0) (columnSum j (L-2) 0),
       initialCell 1 (columnSum j (L-2) 0) (columnSum h (L-1) 0),
       initialCell 1 (columnSum h (L-1) 0) (columnSum g L 0),
       initialCell 0 (columnSum g L 0) (columnSum f L 0),
       initialCell 0 (columnSum f L 0) (columnSum e L 0),
       initialCell 0 (columnSum e L 0) (columnSum d L 0)]=initial
    rw [hy0,hz0,hw0,hv0,hu0,hs0,hr0,hk0,hj0,hh0,hg0,hf0,he0,hd0]
    rfl
  have hwidth (i : Nat) (hi : i<Y) :
      ∀ a, a∈qs → i<a.width := by
    intro a ha
    simp only [qs,baseRows,tailRows,List.mem_cons,List.mem_singleton,
      List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> omega
  exact ⟨hchain,hinit,hwidth⟩

#print axioms supplied_history_physical

#print axioms supplied_history_restricted
#print axioms actual_B11_gap_four_nongrowing_survivor_history_binary
#print axioms actual_B11_gap_four_nongrowing_survivor_history
#print axioms actual_B11_gap_four_oldest_in_204

end Actual196BSecondNongrowingHistory
