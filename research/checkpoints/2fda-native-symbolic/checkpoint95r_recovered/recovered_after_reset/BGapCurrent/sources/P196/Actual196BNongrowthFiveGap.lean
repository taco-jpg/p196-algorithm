import P196.Actual196BSeventeenEleven
import P196.Actual196BNongrowthFiveGapFinite

/-!
Conditional physical lift of the nine-row nongrowing B gap-five obstruction.
All original rows and ImageLink hypotheses are retained. The oldest
overflowing head10 predecessor is supplied explicitly; its existence
from the original orbit is a separate pending adapter obligation.
The ten unchanged local physical/prefix helpers are copied from the
exact BG45 source2345f906; tailSpec and tail_chain change only the
selected nongrowing j-prefix from [9,17,10] to [9,17,1].
No original-orbit exclusion or strict compilation is claimed here.
-/
namespace Actual196BNongrowthFiveGap

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open Actual196AZeroTagTwoFourteenClock Actual196AZeroTagTwoFourteenPhysical
open Actual196BEighteenTwoPredecessors Actual196BNongrowthFiveGapFinite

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
    simp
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

private theorem fit_head (N g a : Nat) (q : Nat → Nat)
    (ha : Admissible N q) (hg : g=0 ∨ g=1)
    (hc : carry q N=g) (h0 : q 0=a) :
    Compatible ⟨g,[a]⟩ ⟨N,q⟩ := by
  refine ⟨ha,hg,hc,?_⟩
  intro i _hi
  cases i with
  | zero => exact h0
  | succ i => simp [PrefixOK]

theorem nongrowing_five_gap_impossible
    (t L K J : Nat) (d e f g h j k r s u : Nat → Nat)
    (hwide : 18≤L)
    (hp : wordPrefix (columnSum d L) 9=ZeroGapB.target 5 11)
    (hist : Actual196BSourceHistory.FourRows (t-1) L 5 e f g h j)
    (hed : ImageLink (columnSum e L) L (columnSum d L) L)
    (hk : Canonical (orbit 196 (t-6)) k K) (hK : K=L-2)
    (hkc : carry (columnSum k K) K=0)
    (hkp : wordPrefix (columnSum k K) 3=[4,18,10])
    (hjp : wordPrefix (columnSum j (L-2)) 3=[9,17,1])
    (hkj : ImageLink (columnSum k K) K (columnSum j (L-2)) (L-2))
    (hr : Canonical (orbit 196 (t-7)) r (L-2))
    (hs : Canonical (orbit 196 (t-8)) s (L-2))
    (hrc : carry (columnSum r (L-2)) (L-2)=0)
    (hsc : carry (columnSum s (L-2)) (L-2)=0)
    (hrp : wordPrefix (columnSum r (L-2)) 3=[2,9,5])
    (hsp : wordPrefix (columnSum s (L-2)) 3=[1,4,12])
    (hrk : ImageLink (columnSum r (L-2)) (L-2) (columnSum k K) K)
    (hsr : ImageLink (columnSum s (L-2)) (L-2) (columnSum r (L-2)) (L-2))
    (hu : Canonical (orbit 196 (t-9)) u J) (hJ : J=L-3)
    (huc : carry (columnSum u J) J=1)
    (hu0 : columnSum u J 0=10)
    (hus : ImageLink (columnSum u J) J (columnSum s (L-2)) (L-2)) : False := by
  have htail := tail_chain t L 5 d e f g h j (by decide) hist hjp hed
  have hfitK := fit_prefix K 0 4 18 10 _ (canonical_admissible _ _ _ hk)
    (Or.inl rfl) hkc hkp
  have hfitR := fit_prefix (L-2) 0 2 9 5 _ (canonical_admissible _ _ _ hr)
    (Or.inl rfl) hrc hrp
  have hfitS := fit_prefix (L-2) 0 1 4 12 _ (canonical_admissible _ _ _ hs)
    (Or.inl rfl) hsc hsp
  have hfitU := fit_head J 1 10 _ (canonical_admissible _ _ _ hu)
    (Or.inr rfl) huc hu0
  obtain ⟨hd0,hd1,hdz,hdr0,hdr1⟩ := target_values (columnSum d L) 5 hp
  have he0 := (prefix_values _ 5 15 9
    (source_three _ 5 (by decide) hist.e_prefix)).1
  have hf0 := (prefix_values _ 2 17 14 hist.f_prefix).1
  have hg0 := (prefix_values _ 1 8 17 hist.g_prefix).1
  have hh0 := (prefix_values _ 10 7 9 hist.h_prefix).1
  have hj0 := (prefix_values _ 9 17 1 hjp).1
  have hk0 := (prefix_values _ 4 18 10 hkp).1
  have hr0 := (prefix_values _ 2 9 5 hrp).1
  have hs0 := (prefix_values _ 1 4 12 hsp).1
  let qs : List Row := ⟨J,columnSum u J⟩ ::
      ⟨L-2,columnSum s (L-2)⟩ :: ⟨L-2,columnSum r (L-2)⟩ ::
      ⟨K,columnSum k K⟩ :: tailRows L e f g h j
  have hchain : PhysicalChain specNongrowth qs (columnSum d L) := by
    exact ⟨hfitU,link_columns _ _ _ _ 1 (Or.inr rfl) huc hus,
      hfitS,link_columns _ _ _ _ 0 (Or.inl rfl) hsc hsr,
      hfitR,link_columns _ _ _ _ 0 (Or.inl rfl) hrc hrk,
      hfitK,link_columns _ _ _ _ 0 (Or.inl rfl) hkc hkj,htail⟩
  have hinit : physicalCells specNongrowth qs 1=initialNongrowth := by
    rw [physical_initials specNongrowth qs (columnSum d L) hchain]
    simp [specNongrowth,qs,headCells,tailRows,chainInput,initialCell,
      initialNongrowth,hu0,hs0,hr0,hk0,hj0,hh0,hg0,hf0,he0,hd0]
  have hstep (i : Nat) (hi0 : 0<i) (hi : i≤8) :
      Next specNongrowth i (columnSum d L i)
        (physicalCells specNongrowth qs i)
        (physicalCells specNongrowth qs (i+1)) := by
    apply physical_next _ _ _ _ _ i hchain hi0
    intro a ha
    simp only [qs,tailRows,List.mem_cons,List.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> omega
  have h1 := hstep 1 (by decide) (by decide)
  rw [hd1] at h1
  have hz (i : Nat) (hlo : 2≤i) (hhi : i≤6) :
      Next specNongrowth i 0
        (physicalCells specNongrowth qs i)
        (physicalCells specNongrowth qs (i+1)) := by
    have hx := hstep i (by omega) (by omega)
    rw [hdz i hlo (by omega)] at hx
    exact hx
  have hret0 := hstep 7 (by decide) (by decide)
  have hret1 := hstep 8 (by decide) (by decide)
  rw [hdr0] at hret0
  rw [hdr1] at hret1
  exact nongrowth_gap_impossible (fun i => physicalCells specNongrowth qs i)
    hinit h1 hz hret0 hret1

#print axioms nongrowing_five_gap_impossible

end Actual196BNongrowthFiveGap
