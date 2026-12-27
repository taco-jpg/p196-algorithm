import P196.Actual196BSourceHistory
import P196.Actual196BEighteenTwo
import P196.Actual196BSixthAlternatives
import P196.Actual196BSeventeenElevenPredecessors
import P196.Actual196BSeventeenElevenFinite
import P196.Actual196AZeroTagTwoFourteenPhysical

/-!
A same-witness refinement of the two retained B sixth branches.
If the sixth row is [18,17,11], its eighth row must be [4,14,7].
The alternative [18,9,5] gives a thirteen-row path contradicting four
actual output columns. The surviving history extends to the exact
eleventh alternatives [10,2,9] or [10,2,18], without any new W3 lookup.
The original consumer uses the identical witnesses returned by the
prior sixth-alternatives theorem and the [18,17,2] exclusion.
Eleven local physical/prefix adapters are attributed exact copies from
BEighteenTwo (f90f8fc3), themselves inherited from BNongrowthSixth.
All sources and pending prerequisites retain strict-pending status.
-/
namespace Actual196BSeventeenEleven

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open Actual196AZeroTagTwoFourteenClock Actual196AZeroTagTwoFourteenPhysical
open Actual196BEighteenTwoPredecessors
open Actual196BSeventeenElevenPredecessors Actual196BSeventeenElevenFinite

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

/-- Relative to the original B row at time t, every displayed predecessor
is canonical and every full nextColumns link uses that same row. -/
def GrowthHistory (t K : Nat) (k : Nat → Nat) : Prop :=
  ∃ r s u v w : Nat → Nat,
    Canonical (orbit 196 (t-7)) r K ∧
    Canonical (orbit 196 (t-8)) s K ∧
    Canonical (orbit 196 (t-9)) u K ∧
    Canonical (orbit 196 (t-10)) v K ∧
    Canonical (orbit 196 (t-11)) w (K-1) ∧
    carry (columnSum r K) K=0 ∧ carry (columnSum s K) K=0 ∧
    carry (columnSum u K) K=0 ∧ carry (columnSum v K) K=0 ∧
    carry (columnSum w (K-1)) (K-1)=1 ∧
    wordPrefix (columnSum r K) 3=[9,8,15] ∧
    wordPrefix (columnSum s K) 3=[4,14,7] ∧
    wordPrefix (columnSum u K) 3=[2,7,3] ∧
    wordPrefix (columnSum v K) 3=[1,3,11] ∧
    (wordPrefix (columnSum w (K-1)) 3=[10,2,9] ∨
      wordPrefix (columnSum w (K-1)) 3=[10,2,18]) ∧
    ImageLink (columnSum r K) K (columnSum k K) K ∧
    ImageLink (columnSum s K) K (columnSum r K) K ∧
    ImageLink (columnSum u K) K (columnSum s K) K ∧
    ImageLink (columnSum v K) K (columnSum u K) K ∧
    ImageLink (columnSum w (K-1)) (K-1) (columnSum v K) K

private theorem eighth_eighteen_nine_five_impossible
    (t L m K R S : Nat) (d e f g h j k r s : Nat → Nat)
    (ht : 13≤t) (hm : 4≤m) (hwide : 2*m+8≤L)
    (hp : wordPrefix (columnSum d L) (m+4)=ZeroGapB.target m 11)
    (hist : Actual196BSourceHistory.FourRows (t-1) L m e f g h j)
    (hed : ImageLink (columnSum e L) L (columnSum d L) L)
    (hk : Canonical (orbit 196 (t-6)) k K)
    (hr : Canonical (orbit 196 (t-7)) r R)
    (hs : Canonical (orbit 196 (t-8)) s S)
    (hK : K+1=L-2) (hR : R=K) (hS : S+1=R)
    (hkc : carry (columnSum k K) K=1)
    (hrc : carry (columnSum r R) R=0)
    (hsc : carry (columnSum s S) S=1)
    (hkp : wordPrefix (columnSum k K) 3=[18,17,11])
    (hrp : wordPrefix (columnSum r R) 3=[9,8,15])
    (hsp : wordPrefix (columnSum s S) 3=[18,9,5])
    (hjp : wordPrefix (columnSum j (L-2)) 3=[9,17,10])
    (hkj : ImageLink (columnSum k K) K (columnSum j (L-2)) (L-2))
    (hrk : ImageLink (columnSum r R) R (columnSum k K) K)
    (hsr : ImageLink (columnSum s S) S (columnSum r R) R) : False := by
  have htail := tail_chain t L m d e f g h j (by omega) hist hjp hed
  have hfitK := fit_prefix K 1 18 17 11 _ (canonical_admissible _ _ _ hk)
    (Or.inr rfl) hkc hkp
  have hfitR := fit_prefix R 0 9 8 15 _ (canonical_admissible _ _ _ hr)
    (Or.inl rfl) hrc hrp
  have hfitS := fit_prefix S 1 18 9 5 _ (canonical_admissible _ _ _ hs)
    (Or.inr rfl) hsc hsp
  obtain ⟨hd0,hd1,hdz,_hdr0,_hdr1⟩ := target_values (columnSum d L) m hp
  have he0 := (prefix_values _ 5 15 9 (source_three _ m (by omega) hist.e_prefix)).1
  have hf0 := (prefix_values _ 2 17 14 hist.f_prefix).1
  have hg0 := (prefix_values _ 1 8 17 hist.g_prefix).1
  have hh0 := (prefix_values _ 10 7 9 hist.h_prefix).1
  have hj0 := (prefix_values _ 9 17 10 hjp).1
  have hk0 := (prefix_values _ 18 17 11 hkp).1
  have hr0 := (prefix_values _ 9 8 15 hrp).1
  have hs0 := (prefix_values _ 18 9 5 hsp).1
  obtain ⟨u,U,hu,huw,huc,hup,hus⟩ :=
    previous_eighteen_nine_five (t-8) S s
      (by omega) (by omega) hs hsp
  have hfitU := fit_prefix U 0 9 4 12 _ (canonical_admissible _ _ _ hu)
    (Or.inl rfl) huc hup
  have hu0 := (prefix_values _ 9 4 12 hup).1
  obtain ⟨v,V,hv,hvw,hvc,hvp,hvu⟩ :=
    previous_nine_four_twelve (t-8-1) U u
      (by omega) (by omega) hu hup
  have hfitV := fit_prefix V 0 4 12 5 _ (canonical_admissible _ _ _ hv)
    (Or.inl rfl) hvc hvp
  have hv0 := (prefix_values _ 4 12 5 hvp).1
  obtain ⟨w,W,hw,hww,hwc,hwp,hwv⟩ :=
    previous_four_twelve_five (t-8-1-1) V v
      (by omega) (by omega) hv hvp
  have hfitW := fit_prefix W 0 2 6 2 _ (canonical_admissible _ _ _ hw)
    (Or.inl rfl) hwc hwp
  have hw0 := (prefix_values _ 2 6 2 hwp).1
  obtain ⟨x,X,hx,hxw,hxc,hxp,hxwlink⟩ :=
    previous_two_six_two (t-8-1-1-1) W w
      (by omega) (by omega) hw hwp
  have hfitX := fit_prefix X 0 1 3 1 _ (canonical_admissible _ _ _ hx)
    (Or.inl rfl) hxc hxp
  have hx0 := (prefix_values _ 1 3 1 hxp).1
  obtain ⟨y,Y,hy,hyw,hyc,hyp,hyx⟩ :=
    previous_one_three_one (t-8-1-1-1-1) X x
      (by omega) (by omega) hx hxp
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
  have hchain : PhysicalChain spec qs (columnSum d L) := by
    exact ⟨hfitY,link_columns _ _ _ _ 1 (Or.inr rfl) hyc hyx,
      hfitX,link_columns _ _ _ _ 0 (Or.inl rfl) hxc hxwlink,
      hfitW,link_columns _ _ _ _ 0 (Or.inl rfl) hwc hwv,
      hfitV,link_columns _ _ _ _ 0 (Or.inl rfl) hvc hvu,
      hfitU,link_columns _ _ _ _ 0 (Or.inl rfl) huc hus,
      hfitS,link_columns _ _ _ _ 1 (Or.inr rfl) hsc hsr,
      hfitR,link_columns _ _ _ _ 0 (Or.inl rfl) hrc hrk,
      hfitK,link_columns _ _ _ _ 1 (Or.inr rfl) hkc hkj,htail⟩
  have hinit : physicalCells spec qs 1=initial := by
    rw [physical_initials spec qs (columnSum d L) hchain]
    simp [spec,qs,headCells,tailRows,chainInput,initialCell,initial,
      hy0,hx0,hw0,hv0,hu0,hs0,hr0,hk0,hj0,hh0,hg0,hf0,he0,hd0]
  have hstep (i : Nat) (hi0 : 0<i) (hi : i≤4) :
      Next spec i (columnSum d L i)
        (physicalCells spec qs i) (physicalCells spec qs (i+1)) := by
    apply physical_next _ _ _ _ _ i hchain hi0
    intro a ha
    simp only [qs,tailRows,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> omega
  have h1 := hstep 1 (by decide) (by decide)
  have h2 := hstep 2 (by decide) (by decide)
  have h3 := hstep 3 (by decide) (by decide)
  have h4 := hstep 4 (by decide) (by decide)
  rw [hd1] at h1
  rw [hdz 2 (by decide) (by omega)] at h2
  rw [hdz 3 (by decide) (by omega)] at h3
  rw [hdz 4 (by decide) (by omega)] at h4
  exact four_columns_impossible (fun i => physicalCells spec qs i)
    hinit h1 h2 h3 h4

/-- The eighth actual predecessor is nongrowing [4,14,7], with a
same-row continuation through the two retained eleventh prefixes. -/
theorem sixth_eighteen_eleven_history
    (t L m K : Nat) (d e f g h j k : Nat → Nat)
    (ht : 13≤t) (hm : 4≤m) (hwide : 2*m+8≤L)
    (hp : wordPrefix (columnSum d L) (m+4)=ZeroGapB.target m 11)
    (hist : Actual196BSourceHistory.FourRows (t-1) L m e f g h j)
    (hed : ImageLink (columnSum e L) L (columnSum d L) L)
    (hk : Canonical (orbit 196 (t-6)) k K)
    (hkp : wordPrefix (columnSum k K) 3=[18,17,11])
    (hjp : wordPrefix (columnSum j (L-2)) 3=[9,17,10])
    (hkj : ImageLink (columnSum k K) K (columnSum j (L-2)) (L-2)) :
    GrowthHistory t K k := by
  have hk0 := (prefix_values _ 18 17 11 hkp).1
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
  obtain ⟨r,R,hr,hrw,hrc,hrp,hrk⟩ :=
    previous_eighteen_seventeen_eleven (t-6) K k
      (by omega) (by omega) hk hkp
  rw [show (t-6)-1=t-7 by omega] at hr
  have hR : R=K := by omega
  subst R
  rcases previous_nine_eight_fifteen (t-7) K r
      (by omega) (by omega) hr hrp with hs | hs
  · obtain ⟨s,S,hs,hsw,hsc,hsp,hsr⟩ := hs
    rw [show (t-7)-1=t-8 by omega] at hs
    have hS : S=K := by omega
    subst S
    obtain ⟨u,U,hu,huw,huc,hup,hus⟩ :=
      previous_four_fourteen_seven (t-8) K s
        (by omega) (by omega) hs hsp
    rw [show (t-8)-1=t-9 by omega] at hu
    have hU : U=K := by omega
    subst U
    obtain ⟨v,V,hv,hvw,hvc,hvp,hvu⟩ :=
      previous_two_seven_three (t-9) K u
        (by omega) (by omega) hu hup
    rw [show (t-9)-1=t-10 by omega] at hv
    have hV : V=K := by omega
    subst V
    have hw : ∃ w : Nat → Nat, ∃ W : Nat,
        Canonical (orbit 196 ((t-10)-1)) w W ∧ W+1=K ∧
        carry (columnSum w W) W=1 ∧
        (wordPrefix (columnSum w W) 3=[10,2,9] ∨
          wordPrefix (columnSum w W) 3=[10,2,18]) ∧
        ImageLink (columnSum w W) W (columnSum v K) K := by
      rcases previous_one_three_eleven_two (t-10) K v
          (by omega) (by omega) hv hvp with hw | hw
      · obtain ⟨w,W,hw,hww,hwc,hwp,hwv⟩ := hw
        exact ⟨w,W,hw,hww,hwc,Or.inl hwp,hwv⟩
      · obtain ⟨w,W,hw,hww,hwc,hwp,hwv⟩ := hw
        exact ⟨w,W,hw,hww,hwc,Or.inr hwp,hwv⟩
    obtain ⟨w,W,hw,hww,hwc,hwp,hwv⟩ := hw
    rw [show (t-10)-1=t-11 by omega] at hw
    have hW : W=K-1 := by omega
    subst W
    exact ⟨r,s,u,v,w,hr,hs,hu,hv,hw,hrc,hsc,huc,hvc,hwc,
      hrp,hsp,hup,hvp,hwp,hrk,hsr,hus,hvu,hwv⟩
  · obtain ⟨s,S,hs,hsw,hsc,hsp,hsr⟩ := hs
    rw [show (t-7)-1=t-8 by omega] at hs
    exact False.elim
      (eighth_eighteen_nine_five_impossible t L m K K S d e f g h j k r s
        ht hm hwide hp hist hed hk hr hs hK rfl hsw hkc hrc hsc
        hkp hrp hsp hjp hkj hrk hsr)

/-- The existing actual B witnesses are retained. Only the growing branch
is strengthened; the nongrowing [4,18,10] branch remains open. -/
theorem actual_B11_refined_alternatives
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
          ImageLink (columnSum s (L-2)) (L-2) (columnSum r (L-2)) (L-2)) ∨
       (K=L-3 ∧ carry (columnSum k K) K=1 ∧
        wordPrefix (columnSum k K) 3=[18,17,11] ∧
        wordPrefix (columnSum j (L-2)) 3=[9,17,10] ∧
        GrowthHistory t K k)) := by
  obtain ⟨e,f,g,h,j,k,K,hist,hed,hk,hkj,hcases⟩ :=
    Actual196BSixthAlternatives.actual_B11_sixth_alternatives
      t L m d ht hm hwide hd hp
  refine ⟨e,f,g,h,j,k,K,hist,hed,hk,hkj,?_⟩
  rcases hcases with hnongrow | ⟨hK,hkc,hkp,hjp⟩
  · exact Or.inl hnongrow
  · rcases hkp with hbad | hgood
    · exact False.elim
        (Actual196BEighteenTwo.sixth_eighteen_seventeen_two_impossible
          t L m K d e f g h j k (by omega) hm hwide hp hist hed hk hbad hkj)
    · exact Or.inr ⟨hK,hkc,hgood,hjp,
        sixth_eighteen_eleven_history t L m K d e f g h j k
          (by omega) hm hwide hp hist hed hk hgood hjp hkj⟩

#print axioms sixth_eighteen_eleven_history
#print axioms actual_B11_refined_alternatives

end Actual196BSeventeenEleven
