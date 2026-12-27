import P196.Actual196BFourEighteenHistory
import P196.Actual196BLateTwoPredecessors
import P196.Actual196BLateTwoFinite

/-!
The same retained tenth row has a nongrowing eleventh predecessor
[2,10,14], [2,10,16] or [2,13,9], correlated respectively with
[5,1,9], [5,1,14] or [5,6,9]. The other five local choices behind
[5,6,9] fail only after retaining every intervening physical row.
The eleven physical/tail adapters are verbatim attributed reuse from
BFourEighteenHistory. No W3 filter is used by this extension.
The original growing sixth branch remains explicitly retained.
-/
namespace Actual196BLateTwoHistory

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open NormalizationBridge CarryHistory SevenColumnProjection Direct196Overflow
open Actual196BEighteenTwoPredecessors
open Actual196BLateTwoPredecessors Actual196BLateTwoFinite
open Actual196AZeroTagTwoFourteenClock
open Actual196AZeroTagTwoFourteenPhysical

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

/-- A fixed physical history ending at the same original B target row. -/
structure TenRows (t L m W : Nat) (d e f g h j k r s u v : Nat → Nat) : Prop where
  width : W+1=L-2
  four : Actual196BSourceHistory.FourRows (t-1) L m e f g h j
  ed : ImageLink (columnSum e L) L (columnSum d L) L
  k_can : Canonical (orbit 196 (t-6)) k (L-2)
  r_can : Canonical (orbit 196 (t-7)) r (L-2)
  s_can : Canonical (orbit 196 (t-8)) s (L-2)
  u_can : Canonical (orbit 196 (t-9)) u W
  v_can : Canonical (orbit 196 (t-10)) v W
  k_carry : carry (columnSum k (L-2)) (L-2)=0
  r_carry : carry (columnSum r (L-2)) (L-2)=0
  s_carry : carry (columnSum s (L-2)) (L-2)=0
  u_carry : carry (columnSum u W) W=1
  v_carry : carry (columnSum v W) W=0
  k_prefix : wordPrefix (columnSum k (L-2)) 3=[4,18,10]
  r_prefix : wordPrefix (columnSum r (L-2)) 3=[2,9,5]
  s_prefix : wordPrefix (columnSum s (L-2)) 3=[1,4,12]
  u_prefix : wordPrefix (columnSum u W) 3=[10,12,18]
  v_prefix : wordPrefix (columnSum v W) 3=[5,6,9]
  j_prefix : wordPrefix (columnSum j (L-2)) 3=[9,17,1]
  kj : ImageLink (columnSum k (L-2)) (L-2) (columnSum j (L-2)) (L-2)
  rk : ImageLink (columnSum r (L-2)) (L-2) (columnSum k (L-2)) (L-2)
  sr : ImageLink (columnSum s (L-2)) (L-2) (columnSum r (L-2)) (L-2)
  us : ImageLink (columnSum u W) W (columnSum s (L-2)) (L-2)
  vu : ImageLink (columnSum v W) W (columnSum u W) W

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

private theorem growing_fourteen_impossible
    (t L m W Z b c : Nat) (d e f g h j k r s u v w : Nat → Nat)
    (H : TenRows t L m W d e f g h j k r s u v)
    (hb : b=1 ∨ b=10) (hc : c=8 ∨ c=17)
    (hm : 4≤m) (hwide : 2*m+8≤L)
    (hp : wordPrefix (columnSum d L) (m+4)=ZeroGapB.target m 11)
    (hw : Canonical (orbit 196 (t-11)) w Z)
    (hZ : Z+1=W)
    (hwc : carry (columnSum w Z) Z=1)
    (hwp : wordPrefix (columnSum w Z) 3=[14,b,c])
    (hwv : ImageLink (columnSum w Z) Z (columnSum v W) W) : False := by
  have hW := H.width
  have hbase := base_chain t L m W d e f g h j k r s u v (by omega) H
  obtain ⟨hd0,hd1,hdz,_hdr0,_hdr1⟩ := target_values (columnSum d L) m hp
  have he0 := (prefix_values _ 5 15 9 (source_three _ m (by omega) H.four.e_prefix)).1
  have hf0 := (prefix_values _ 2 17 14 H.four.f_prefix).1
  have hg0 := (prefix_values _ 1 8 17 H.four.g_prefix).1
  have hh0 := (prefix_values _ 10 7 9 H.four.h_prefix).1
  have hj0 := (prefix_values _ 9 17 1 H.j_prefix).1
  have hk0 := (prefix_values _ 4 18 10 H.k_prefix).1
  have hr0 := (prefix_values _ 2 9 5 H.r_prefix).1
  have hs0 := (prefix_values _ 1 4 12 H.s_prefix).1
  have hu0 := (prefix_values _ 10 12 18 H.u_prefix).1
  have hv0 := (prefix_values _ 5 6 9 H.v_prefix).1
  have hw0 := (prefix_values _ 14 b c hwp).1
  let qs : List Row :=
    ⟨Z,columnSum w Z⟩ :: baseRows L W e f g h j k r s u v
  have hchain : PhysicalChain (fourteenSpec b c) qs (columnSum d L) := by
    exact ⟨fit_prefix Z 1 14 b c _ (canonical_admissible _ _ _ hw)
      (Or.inr rfl) hwc hwp,
      link_columns _ _ _ _ 1 (Or.inr rfl) hwc hwv,hbase⟩
  have hinit : physicalCells (fourteenSpec b c) qs 1=initialFourteen := by
    rw [physical_initials (fourteenSpec b c) qs (columnSum d L) hchain]
    simp [fourteenSpec,baseSpec,qs,baseRows,tailRows,headCells,
      chainInput,initialCell,initialFourteen,
      hw0,hv0,hu0,hs0,hr0,hk0,hj0,hh0,hg0,hf0,he0,hd0]
  have hstep (i : Nat) (hi0 : 0<i) (hi : i≤3) :
      Next (fourteenSpec b c) i (columnSum d L i)
        (physicalCells (fourteenSpec b c) qs i)
        (physicalCells (fourteenSpec b c) qs (i+1)) := by
    apply physical_next _ _ _ _ _ i hchain hi0
    intro a ha
    simp only [qs,baseRows,tailRows,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> omega
  have h1 := hstep 1 (by decide) (by decide)
  have h2 := hstep 2 (by decide) (by decide)
  have h3 := hstep 3 (by decide) (by decide)
  rw [hd1] at h1
  rw [hdz 2 (by decide) (by omega)] at h2
  rw [hdz 3 (by decide) (by omega)] at h3
  exact fourteen_three_columns_impossible b c hb hc
    (fun i => physicalCells (fourteenSpec b c) qs i) hinit h1 h2 h3

private theorem older_one_six_impossible
    (t L m W Z b c : Nat) (d e f g h j k r s u v w x y : Nat → Nat)
    (H : TenRows t L m W d e f g h j k r s u v)
    (hb : b=5 ∨ b=14) (hc : c=7 ∨ c=16)
    (hm : 4≤m) (hwide : 2*m+8≤L)
    (hp : wordPrefix (columnSum d L) (m+4)=ZeroGapB.target m 11)
    (hw : Canonical (orbit 196 (t-11)) w W)
    (hx : Canonical (orbit 196 (t-12)) x W)
    (hy : Canonical (orbit 196 (t-13)) y Z)
    (hZ : Z+1=W)
    (hwc : carry (columnSum w W) W=0)
    (hxc : carry (columnSum x W) W=0)
    (hyc : carry (columnSum y Z) Z=1)
    (hwp : wordPrefix (columnSum w W) 3=[2,13,4])
    (hxp : wordPrefix (columnSum x W) 3=[1,6,12])
    (hyp : wordPrefix (columnSum y Z) 3=[10,b,c])
    (hwv : ImageLink (columnSum w W) W (columnSum v W) W)
    (hxw : ImageLink (columnSum x W) W (columnSum w W) W)
    (hyx : ImageLink (columnSum y Z) Z (columnSum x W) W) : False := by
  have hW := H.width
  have hbase := base_chain t L m W d e f g h j k r s u v (by omega) H
  obtain ⟨hd0,hd1,hdz,_hdr0,_hdr1⟩ := target_values (columnSum d L) m hp
  have he0 := (prefix_values _ 5 15 9 (source_three _ m (by omega) H.four.e_prefix)).1
  have hf0 := (prefix_values _ 2 17 14 H.four.f_prefix).1
  have hg0 := (prefix_values _ 1 8 17 H.four.g_prefix).1
  have hh0 := (prefix_values _ 10 7 9 H.four.h_prefix).1
  have hj0 := (prefix_values _ 9 17 1 H.j_prefix).1
  have hk0 := (prefix_values _ 4 18 10 H.k_prefix).1
  have hr0 := (prefix_values _ 2 9 5 H.r_prefix).1
  have hs0 := (prefix_values _ 1 4 12 H.s_prefix).1
  have hu0 := (prefix_values _ 10 12 18 H.u_prefix).1
  have hv0 := (prefix_values _ 5 6 9 H.v_prefix).1
  have hw0 := (prefix_values _ 2 13 4 hwp).1
  have hx0 := (prefix_values _ 1 6 12 hxp).1
  have hy0 := (prefix_values _ 10 b c hyp).1
  let qs : List Row :=
    ⟨Z,columnSum y Z⟩ :: ⟨W,columnSum x W⟩ ::
      ⟨W,columnSum w W⟩ :: baseRows L W e f g h j k r s u v
  have hchain : PhysicalChain (oneSixSpec b c) qs (columnSum d L) := by
    exact ⟨fit_prefix Z 1 10 b c _ (canonical_admissible _ _ _ hy)
      (Or.inr rfl) hyc hyp,
      link_columns _ _ _ _ 1 (Or.inr rfl) hyc hyx,
      fit_prefix W 0 1 6 12 _ (canonical_admissible _ _ _ hx)
        (Or.inl rfl) hxc hxp,
      link_columns _ _ _ _ 0 (Or.inl rfl) hxc hxw,
      fit_prefix W 0 2 13 4 _ (canonical_admissible _ _ _ hw)
        (Or.inl rfl) hwc hwp,
      link_columns _ _ _ _ 0 (Or.inl rfl) hwc hwv,hbase⟩
  have hinit : physicalCells (oneSixSpec b c) qs 1=initialOneSix := by
    rw [physical_initials (oneSixSpec b c) qs (columnSum d L) hchain]
    simp [oneSixSpec,baseSpec,qs,baseRows,tailRows,headCells,
      chainInput,initialCell,initialOneSix,
      hy0,hx0,hw0,hv0,hu0,hs0,hr0,hk0,hj0,hh0,hg0,hf0,he0,hd0]
  have hstep (i : Nat) (hi0 : 0<i) (hi : i≤3) :
      Next (oneSixSpec b c) i (columnSum d L i)
        (physicalCells (oneSixSpec b c) qs i)
        (physicalCells (oneSixSpec b c) qs (i+1)) := by
    apply physical_next _ _ _ _ _ i hchain hi0
    intro a ha
    simp only [qs,baseRows,tailRows,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> omega
  have h1 := hstep 1 (by decide) (by decide)
  have h2 := hstep 2 (by decide) (by decide)
  have h3 := hstep 3 (by decide) (by decide)
  rw [hd1] at h1
  rw [hdz 2 (by decide) (by omega)] at h2
  rw [hdz 3 (by decide) (by omega)] at h3
  exact one_six_three_columns_impossible b c hb hc
    (fun i => physicalCells (oneSixSpec b c) qs i) hinit h1 h2 h3

/-- The predecessor is selected from the same tenth canonical row. -/
theorem tenth_five_six_predecessor
    (t L m W : Nat) (d e f g h j k r s u v : Nat → Nat)
    (ht : 13≤t) (hm : 4≤m) (hwide : 2*m+8≤L)
    (hp : wordPrefix (columnSum d L) (m+4)=ZeroGapB.target m 11)
    (H : TenRows t L m W d e f g h j k r s u v) :
    Previous (t-10) W v 0 [2,13,9] := by
  have hW := H.width
  rcases previous_five_six_nine (t-10) W v
      (by omega) (by omega) H.v_can H.v_prefix with hw | hw | hw | hw | hw | hw
  · obtain ⟨w,Z,hw,hZ,hwc,hwp,hwv⟩ := hw
    have hZW : Z=W := by omega
    subst Z
    rw [show (t-10)-1=t-11 by omega] at hw
    obtain ⟨x,X,hx,hX,hxc,hxp,hxw⟩ :=
      previous_two_thirteen_four (t-11) W w
        (by omega) (by omega) hw hwp
    have hXW : X=W := by omega
    subst X
    rw [show (t-11)-1=t-12 by omega] at hx
    rcases previous_one_six_twelve (t-12) W x
        (by omega) (by omega) hx hxp with hy | hy | hy | hy
    · obtain ⟨y,Y,hy,hY,hyc,hyp,hyx⟩ := hy
      rw [show (t-12)-1=t-13 by omega] at hy
      exact False.elim (older_one_six_impossible
        t L m W Y 5 7 d e f g h j k r s u v w x y H
        (Or.inl rfl) (Or.inl rfl)
        hm hwide hp hw hx hy hY hwc hxc hyc hwp hxp hyp hwv hxw hyx)
    · obtain ⟨y,Y,hy,hY,hyc,hyp,hyx⟩ := hy
      rw [show (t-12)-1=t-13 by omega] at hy
      exact False.elim (older_one_six_impossible
        t L m W Y 5 16 d e f g h j k r s u v w x y H
        (Or.inl rfl) (Or.inr rfl)
        hm hwide hp hw hx hy hY hwc hxc hyc hwp hxp hyp hwv hxw hyx)
    · obtain ⟨y,Y,hy,hY,hyc,hyp,hyx⟩ := hy
      rw [show (t-12)-1=t-13 by omega] at hy
      exact False.elim (older_one_six_impossible
        t L m W Y 14 7 d e f g h j k r s u v w x y H
        (Or.inr rfl) (Or.inl rfl)
        hm hwide hp hw hx hy hY hwc hxc hyc hwp hxp hyp hwv hxw hyx)
    · obtain ⟨y,Y,hy,hY,hyc,hyp,hyx⟩ := hy
      rw [show (t-12)-1=t-13 by omega] at hy
      exact False.elim (older_one_six_impossible
        t L m W Y 14 16 d e f g h j k r s u v w x y H
        (Or.inr rfl) (Or.inr rfl)
        hm hwide hp hw hx hy hY hwc hxc hyc hwp hxp hyp hwv hxw hyx)
  · exact hw
  · obtain ⟨w,Z,hw,hZ,hwc,hwp,hwv⟩ := hw
    rw [show (t-10)-1=t-11 by omega] at hw
    exact False.elim (growing_fourteen_impossible
      t L m W Z 1 8 d e f g h j k r s u v w H
      (Or.inl rfl) (Or.inl rfl)
      hm hwide hp hw hZ hwc hwp hwv)
  · obtain ⟨w,Z,hw,hZ,hwc,hwp,hwv⟩ := hw
    rw [show (t-10)-1=t-11 by omega] at hw
    exact False.elim (growing_fourteen_impossible
      t L m W Z 1 17 d e f g h j k r s u v w H
      (Or.inl rfl) (Or.inr rfl)
      hm hwide hp hw hZ hwc hwp hwv)
  · obtain ⟨w,Z,hw,hZ,hwc,hwp,hwv⟩ := hw
    rw [show (t-10)-1=t-11 by omega] at hw
    exact False.elim (growing_fourteen_impossible
      t L m W Z 10 8 d e f g h j k r s u v w H
      (Or.inr rfl) (Or.inl rfl)
      hm hwide hp hw hZ hwc hwp hwv)
  · obtain ⟨w,Z,hw,hZ,hwc,hwp,hwv⟩ := hw
    rw [show (t-10)-1=t-11 by omega] at hw
    exact False.elim (growing_fourteen_impossible
      t L m W Z 10 17 d e f g h j k r s u v w H
      (Or.inr rfl) (Or.inr rfl)
      hm hwide hp hw hZ hwc hwp hwv)

/-- The same eighth row retains its ninth, tenth and eleventh witnesses. -/
def EleventhTail (t K : Nat) (s : Nat → Nat) : Prop :=
  ∃ u v w : Nat → Nat,
    Canonical (orbit 196 (t-9)) u (K-1) ∧
    Canonical (orbit 196 (t-10)) v (K-1) ∧
    Canonical (orbit 196 (t-11)) w (K-1) ∧
    carry (columnSum u (K-1)) (K-1)=1 ∧
    carry (columnSum v (K-1)) (K-1)=0 ∧
    carry (columnSum w (K-1)) (K-1)=0 ∧
    ((wordPrefix (columnSum u (K-1)) 3=[10,3,9] ∧
      wordPrefix (columnSum v (K-1)) 3=[5,1,9] ∧
      wordPrefix (columnSum w (K-1)) 3=[2,10,14]) ∨
     (wordPrefix (columnSum u (K-1)) 3=[10,3,9] ∧
      wordPrefix (columnSum v (K-1)) 3=[5,1,14] ∧
      wordPrefix (columnSum w (K-1)) 3=[2,10,16]) ∨
     (wordPrefix (columnSum u (K-1)) 3=[10,12,18] ∧
      wordPrefix (columnSum v (K-1)) 3=[5,6,9] ∧
      wordPrefix (columnSum w (K-1)) 3=[2,13,9])) ∧
    ImageLink (columnSum u (K-1)) (K-1) (columnSum s K) K ∧
    ImageLink (columnSum v (K-1)) (K-1) (columnSum u (K-1)) (K-1) ∧
    ImageLink (columnSum w (K-1)) (K-1) (columnSum v (K-1)) (K-1)

/-- The original growing sixth branch is preserved without a new claim. -/
theorem actual_B11_eleventh_histories
    (t L m : Nat) (d : Nat → Nat)
    (ht : 108≤t) (hm : 4≤m) (hwide : 2*m+8≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m+4)=ZeroGapB.target m 11) :
    ∃ e f g h j k : Nat → Nat, ∃ K : Nat,
      Actual196BSourceHistory.FourRows (t-1) L m e f g h j ∧
      ImageLink (columnSum e L) L (columnSum d L) L ∧
      Canonical (orbit 196 (t-6)) k K ∧
      ImageLink (columnSum k K) K (columnSum j (L-2)) (L-2) ∧
      ((K=L-2 ∧ carry (columnSum k K) K=0 ∧
        wordPrefix (columnSum k K) 3=[4,18,10] ∧
        wordPrefix (columnSum j (L-2)) 3=[9,17,1] ∧
        ∃ r s : Nat → Nat,
          Canonical (orbit 196 (t-7)) r (L-2) ∧
          Canonical (orbit 196 (t-8)) s (L-2) ∧
          carry (columnSum r (L-2)) (L-2)=0 ∧
          carry (columnSum s (L-2)) (L-2)=0 ∧
          wordPrefix (columnSum r (L-2)) 3=[2,9,5] ∧
          wordPrefix (columnSum s (L-2)) 3=[1,4,12] ∧
          ImageLink (columnSum r (L-2)) (L-2) (columnSum k K) K ∧
          ImageLink (columnSum s (L-2)) (L-2) (columnSum r (L-2)) (L-2) ∧
          EleventhTail t (L-2) s) ∨
       (K=L-3 ∧ carry (columnSum k K) K=1 ∧
        wordPrefix (columnSum k K) 3=[18,17,11] ∧
        wordPrefix (columnSum j (L-2)) 3=[9,17,10] ∧
        Actual196BSeventeenEleven.GrowthHistory t K k)) := by
  obtain ⟨e,f,g,h,j,k,K,hist,hed,hk,hkj,hcases⟩ :=
    Actual196BFourEighteenHistory.actual_B11_two_histories
      t L m d ht hm hwide hd hp
  refine ⟨e,f,g,h,j,k,K,hist,hed,hk,hkj,?_⟩
  rcases hcases with hn | hgrow
  · obtain ⟨hK,hkc,hkp,hjp,r,s,hr,hs,hrc,hsc,hrp,hsp,hrk,hsr,htail⟩ := hn
    subst K
    have hnext : EleventhTail t (L-2) s := by
      obtain ⟨u,v,hu,hv,huc,hvc,hprefix,hus,hvu⟩ := htail
      rcases hprefix with ⟨hup,hvp | hvp⟩ | ⟨hup,hvp⟩
      · obtain ⟨w,Z,hw,hZ,hwc,hwp,hwv⟩ :=
          previous_five_one_nine (t-10) ((L-2)-1) v
            (by omega) (by omega) hv hvp
        rw [show (t-10)-1=t-11 by omega] at hw
        have hZW : Z=(L-2)-1 := by omega
        subst Z
        exact ⟨u,v,w,hu,hv,hw,huc,hvc,hwc,
          Or.inl ⟨hup,hvp,hwp⟩,hus,hvu,hwv⟩
      · obtain ⟨w,Z,hw,hZ,hwc,hwp,hwv⟩ :=
          previous_five_one_fourteen (t-10) ((L-2)-1) v
            (by omega) (by omega) hv hvp
        rw [show (t-10)-1=t-11 by omega] at hw
        have hZW : Z=(L-2)-1 := by omega
        subst Z
        exact ⟨u,v,w,hu,hv,hw,huc,hvc,hwc,
          Or.inr (Or.inl ⟨hup,hvp,hwp⟩),hus,hvu,hwv⟩
      · have H : TenRows t L m ((L-2)-1) d e f g h j k r s u v :=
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
        obtain ⟨w,Z,hw,hZ,hwc,hwp,hwv⟩ :=
          tenth_five_six_predecessor t L m ((L-2)-1) d e f g h j k r s u v
            (by omega) hm hwide hp H
        rw [show (t-10)-1=t-11 by omega] at hw
        have hZW : Z=(L-2)-1 := by omega
        subst Z
        exact ⟨u,v,w,hu,hv,hw,huc,hvc,hwc,
          Or.inr (Or.inr ⟨hup,hvp,hwp⟩),hus,hvu,hwv⟩
    exact Or.inl ⟨rfl,hkc,hkp,hjp,r,s,hr,hs,hrc,hsc,hrp,hsp,hrk,hsr,hnext⟩
  · exact Or.inr hgrow

#print axioms tenth_five_six_predecessor
#print axioms actual_B11_eleventh_histories

end Actual196BLateTwoHistory
