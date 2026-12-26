import P196.Direct196Overflow.ZeroGapBSecondActual
import P196.Direct196Overflow.ZeroGapASecondActual

/-!
Four genuine predecessors of the B-source word.
The exact accepted inverse enumerator supplies only three-column facts.
Every chosen row remains canonical at its original ordinary time, with
its true growth bit and complete nextColumns link.  Only two absent
three-column W3 words are used.  This does not exclude the B family.
-/

namespace Actual196BSourceHistory

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def Link (q : Nat → Nat) (K : Nat) (r : Nat → Nat) (L : Nat) : Prop :=
  nextWidth q K = L ∧ ∀ i, i < L → nextColumns q K i = r i

structure FourRows (t L m : Nat) (e f g h j : Nat → Nat) : Prop where
  e_can : Canonical (orbit 196 t) e L
  f_can : Canonical (orbit 196 (t-1)) f L
  g_can : Canonical (orbit 196 (t-2)) g L
  h_can : Canonical (orbit 196 (t-3)) h (L-1)
  j_can : Canonical (orbit 196 (t-4)) j (L-2)
  e_carry : DecimalDigits.carry (columnSum e L) L = 0
  f_carry : DecimalDigits.carry (columnSum f L) L = 0
  g_carry : DecimalDigits.carry (columnSum g L) L = 0
  h_carry : DecimalDigits.carry (columnSum h (L-1)) (L-1) = 1
  j_carry : DecimalDigits.carry (columnSum j (L-2)) (L-2) = 1
  e_prefix : wordPrefix (columnSum e L) (m+4) = ZeroGapB.source m
  f_prefix : wordPrefix (columnSum f L) 3 = [2,17,14]
  g_prefix : wordPrefix (columnSum g L) 3 = [1,8,17]
  h_prefix : wordPrefix (columnSum h (L-1)) 3 = [10,7,9]
  j_prefix : wordPrefix (columnSum j (L-2)) 3 = [9,17,1] ∨
    wordPrefix (columnSum j (L-2)) 3 = [9,17,10]
  fe : Link (columnSum f L) L (columnSum e L) L
  gf : Link (columnSum g L) L (columnSum f L) L
  hg : Link (columnSum h (L-1)) (L-1) (columnSum g L) L
  jh : Link (columnSum j (L-2)) (L-2) (columnSum h (L-1)) (L-1)

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3 = [q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem canonical_link (t K L : Nat) (e f : Nat → Nat)
    (he : Canonical (orbit 196 t) e K)
    (hf : Canonical (orbit 196 (t+1)) f L) :
    Link (columnSum e K) K (columnSum f L) L := by
  obtain ⟨d,hnext,hrep⟩ :=
    representation_next (orbit 196 t) e (columnSum e K) K he (fun _ _ => rfl)
  change Canonical (orbit 196 (t+1)) d (nextWidth (columnSum e K) K) at hnext
  obtain ⟨hW,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hnext hf
  rw [hW] at hrep hdigits
  refine ⟨hW,?_⟩
  intro i hi
  rw [← hrep i hi]
  simp only [columnSum,reflected]
  rw [hdigits i hi,hdigits (L-1-i) (by omega)]

private theorem prefix_image (q r : Nat → Nat) (K L : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : 3 ≤ K) (hL : 3 ≤ L)
    (hlink : ∀ i, i < L → nextColumns q K i = r i)
    (hp : wordPrefix r 3 = p) :
    wordPrefix q 3 ∈ pred2 p := by
  have hactual := actual_longCompatible q K 3 ha (by decide) hK
  have himage : wordPrefix (nextColumns q K) 3 = p := by
    rw [prefix_three, hlink 0 (by omega), hlink 1 (by omega),
      hlink 2 (by omega)]
    exact (prefix_three r).symm.trans hp
  rw [himage] at hactual
  exact longCompatible_mem_pred2 hactual

private theorem checked_two :
    (pred2 [2,17,14]).all (fun w => decide (w = [1,8,17])) = true := by
  decide +kernel

private theorem checked_one :
    (pred2 [1,8,17]).all (fun w => decide (w = [10,7,9])) = true := by
  decide +kernel

private theorem checked_ten :
    (pred2 [10,7,9]).all (fun w =>
      decide (w = [5,3,9] ∨ w = [5,3,14] ∨
        w = [9,17,1] ∨ w = [9,17,10])) = true := by
  decide +kernel

private theorem missing_five_three :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [5,3,9]) = none ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [5,3,14]) = none := by
  constructor <;> decide +kernel

private theorem small_head_carry (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hq : q 0 ≤ 8) :
    DecimalDigits.carry q K = 0 := by
  have he := (folded_carry_transition q K 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at he
  have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hz : (q 0 + DecimalDigits.carry q (K-1)) / 10 = 0 :=
    Nat.div_eq_of_lt (by omega)
  exact he.trans hz

private theorem ten_head_carry (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hq : q 0 = 10) :
    DecimalDigits.carry q K = 1 := by
  have he := (folded_carry_transition q K 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at he
  have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
  rw [hq] at he
  have hone : (10 + DecimalDigits.carry q (K-1)) / 10 = 1 := by omega
  exact he.trans hone

private theorem nine_to_ten_carry (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hq : q 0 = 9)
    (hn : nextColumns q K 0 = 10) :
    DecimalDigits.carry q K = 1 := by
  have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
  by_cases hz : DecimalDigits.carry q K = 0
  · have hlow : DecimalDigits.carry q 1 = 0 := by
      change (q 0 + 0) / 10 = 0
      rw [hq]
    have he := next_column_no_overflow q K 0 ha.1 ha.2.2.2.1 hz
    have hzero : DecimalDigits.carry q 0 = 0 := rfl
    simp only [Nat.sub_zero,Nat.zero_add,hz,hlow,hzero,Nat.add_zero,hn,hq] at he
    omega
  · omega

private theorem language_starts_fourteen (m : Nat) (w : List Nat)
    (hm : 1 ≤ m) (hw : w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11) :
    ∃ v : List Nat, w = 14 :: v := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  change w ∈ (ZeroGapBSecond.edges ZeroGapBSecond.State.s11).flatMap
    (fun e => (ZeroGapBSecond.language n e.2).map (fun v => e.1 :: v)) at hw
  obtain ⟨a,ha,hw⟩ := List.mem_flatMap.mp hw
  change a ∈ [(14,ZeroGapBSecond.State.s10)] at ha
  have he := List.mem_singleton.mp ha
  subst a
  obtain ⟨v,_hv,he⟩ := List.mem_map.mp hw
  exact ⟨v,he.symm⟩

private theorem second_prefix (m : Nat) (q : Nat → Nat)
    (hm : 1 ≤ m)
    (h : ∃ w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11,
      wordPrefix q (m+4) = 2 :: 17 :: w) :
    wordPrefix q 3 = [2,17,14] := by
  obtain ⟨w,hw,hp⟩ := h
  obtain ⟨v,rfl⟩ := language_starts_fourteen m w hm hw
  have h0 : q 0 = 2 := by
    simpa using ZeroGapBWhole.prefix_value q (m+4) _ hp 0 (by omega)
  have h1 : q 1 = 17 := by
    simpa using ZeroGapBWhole.prefix_value q (m+4) _ hp 1 (by omega)
  have h2 : q 2 = 14 := by
    simpa using ZeroGapBWhole.prefix_value q (m+4) _ hp 2 (by omega)
  rw [prefix_three,h0,h1,h2]

private theorem previous_two (t L : Nat) (f : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hf : Canonical (orbit 196 t) f L)
    (hp : wordPrefix (columnSum f L) 3 = [2,17,14]) :
    ∃ g : Nat → Nat,
      Canonical (orbit 196 (t-1)) g L ∧
      DecimalDigits.carry (columnSum g L) L = 0 ∧
      wordPrefix (columnSum g L) 3 = [1,8,17] ∧
      Link (columnSum g L) L (columnSum f L) L := by
  obtain ⟨g,K,hg,hW,hcols⟩ := ZeroGapASecondActual.previous_columns t L f ht hf
  have ha := canonical_admissible _ _ _ hg
  have hmax : nextWidth (columnSum g K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hm := prefix_image (columnSum g K) (columnSum f L) K L [2,17,14]
    ha hK (by omega) hcols hp
  have hh := (List.all_eq_true.mp checked_two) _ hm
  have hprefix : wordPrefix (columnSum g K) 3 = [1,8,17] :=
    of_decide_eq_true hh
  have hhead : columnSum g K 0 = 1 := by
    simpa using ZeroGapBWhole.prefix_value _ 3 _ hprefix 0 (by decide)
  have hc := small_head_carry (columnSum g K) K ha (by omega)
  have hKL : K = L := by simpa only [nextWidth,hc,if_true] using hW
  subst K
  exact ⟨g,hg,hc,hprefix,hW,hcols⟩

private theorem previous_one (t L : Nat) (g : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hg : Canonical (orbit 196 t) g L)
    (hp : wordPrefix (columnSum g L) 3 = [1,8,17]) :
    ∃ h : Nat → Nat,
      Canonical (orbit 196 (t-1)) h (L-1) ∧
      DecimalDigits.carry (columnSum h (L-1)) (L-1) = 1 ∧
      wordPrefix (columnSum h (L-1)) 3 = [10,7,9] ∧
      Link (columnSum h (L-1)) (L-1) (columnSum g L) L := by
  obtain ⟨h,K,hh,hW,hcols⟩ := ZeroGapASecondActual.previous_columns t L g ht hg
  have ha := canonical_admissible _ _ _ hh
  have hmax : nextWidth (columnSum h K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hm := prefix_image (columnSum h K) (columnSum g L) K L [1,8,17]
    ha hK (by omega) hcols hp
  have he := (List.all_eq_true.mp checked_one) _ hm
  have hprefix : wordPrefix (columnSum h K) 3 = [10,7,9] :=
    of_decide_eq_true he
  have hhead : columnSum h K 0 = 10 := by
    simpa using ZeroGapBWhole.prefix_value _ 3 _ hprefix 0 (by decide)
  have hc := ten_head_carry (columnSum h K) K ha hhead
  have hwidth : K+1 = L := by
    simpa only [nextWidth,hc,show (1:Nat) ≠ 0 by decide,if_false] using hW
  have hKL : K = L-1 := by omega
  subst K
  exact ⟨h,hh,hc,hprefix,hW,hcols⟩

private theorem previous_ten (t L : Nat) (h : Nat → Nat)
    (ht : 101 ≤ t) (hL : 4 ≤ L)
    (hh : Canonical (orbit 196 t) h L)
    (hp : wordPrefix (columnSum h L) 3 = [10,7,9]) :
    ∃ j : Nat → Nat,
      Canonical (orbit 196 (t-1)) j (L-1) ∧
      DecimalDigits.carry (columnSum j (L-1)) (L-1) = 1 ∧
      (wordPrefix (columnSum j (L-1)) 3 = [9,17,1] ∨
        wordPrefix (columnSum j (L-1)) 3 = [9,17,10]) ∧
      Link (columnSum j (L-1)) (L-1) (columnSum h L) L := by
  obtain ⟨j,K,hj,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L h (by omega) hh
  have ha := canonical_admissible _ _ _ hj
  have hmax : nextWidth (columnSum j K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hm := prefix_image (columnSum j K) (columnSum h L) K L [10,7,9]
    ha hK (by omega) hcols hp
  have hrows := of_decide_eq_true ((List.all_eq_true.mp checked_ten) _ hm)
  have hprefix : wordPrefix (columnSum j K) 3 = [9,17,1] ∨
      wordPrefix (columnSum j K) 3 = [9,17,10] := by
    obtain ⟨_hfit,hmem⟩ := ForwardPrefix.late_prefix_mem (t-1) K j hj (by omega)
    rcases hrows with hbad | hbad | hgood | hgood
    · unfold Agent124.Forward.Mem at hmem
      rw [hbad,missing_five_three.1] at hmem
      exact False.elim (Bool.false_ne_true hmem)
    · unfold Agent124.Forward.Mem at hmem
      rw [hbad,missing_five_three.2] at hmem
      exact False.elim (Bool.false_ne_true hmem)
    · exact Or.inl hgood
    · exact Or.inr hgood
  have hhead : columnSum j K 0 = 9 := by
    rcases hprefix with ha | hb
    · simpa using ZeroGapBWhole.prefix_value _ 3 _ ha 0 (by decide)
    · simpa using ZeroGapBWhole.prefix_value _ 3 _ hb 0 (by decide)
  have hnext : nextColumns (columnSum j K) K 0 = 10 := by
    rw [hcols 0 (by omega)]
    simpa using ZeroGapBWhole.prefix_value _ 3 _ hp 0 (by decide)
  have hc := nine_to_ten_carry (columnSum j K) K ha hhead hnext
  have hwidth : K+1 = L := by
    simpa only [nextWidth,hc,show (1:Nat) ≠ 0 by decide,if_false] using hW
  have hKL : K = L-1 := by omega
  subst K
  exact ⟨j,hj,hc,hprefix,hW,hcols⟩

/-- The same actual B-source word has four ordinary predecessors with
growth clock 1100, chronologically from oldest to newest. -/
theorem actual_source_four_rows (t L m : Nat) (e : Nat → Nat)
    (ht : 104 ≤ t) (hm : 4 ≤ m) (hfit : m+4 ≤ L)
    (he : Canonical (orbit 196 t) e L)
    (hp : wordPrefix (columnSum e L) (m+4) = ZeroGapB.source m) :
    ∃ f g h j : Nat → Nat, FourRows t L m e f g h j := by
  obtain ⟨f,hf,hfc,hlang⟩ :=
    ZeroGapBSecondActual.previous_source_prefix t L m e (by omega) he hfit hp
  have hfp := second_prefix m (columnSum f L) (by omega) hlang
  obtain ⟨g,hg,hgc,hgp,hgf⟩ := previous_two (t-1) L f
    (by omega) (by omega) hf hfp
  rw [show t-1-1 = t-2 by omega] at hg
  obtain ⟨h,hh,hhc,hhp,hhg⟩ := previous_one (t-2) L g
    (by omega) (by omega) hg hgp
  rw [show t-2-1 = t-3 by omega] at hh
  obtain ⟨j,hj,hjc,hjp,hjh⟩ := previous_ten (t-3) (L-1) h
    (by omega) (by omega) hh hhp
  rw [show t-3-1 = t-4 by omega,show L-1-1 = L-2 by omega] at hj
  rw [show L-1-1 = L-2 by omega] at hjc hjp hjh
  have hehead : columnSum e L 0 = 5 := by
    simpa [ZeroGapB.source] using ZeroGapBWhole.prefix_value _ (m+4) _ hp 0 (by omega)
  have hec := small_head_carry (columnSum e L) L
    (canonical_admissible _ _ _ he) (by omega)
  have he' : Canonical (orbit 196 ((t-1)+1)) e L := by
    simpa only [show (t-1)+1 = t by omega] using he
  have hfe := canonical_link (t-1) L L f e hf he'
  exact ⟨f,g,h,j,⟨he,hf,hg,hh,hj,hec,hfc,hgc,hhc,hjc,
    hp,hfp,hgp,hhp,hjp,hfe,hgf,hhg,hjh⟩⟩

/-- An actual B target retains the same full or nonfull width alternative,
and the complete four-row predecessor history of its actual source. -/
theorem actual_B_five_rows (t L m : Nat) (d : Nat → Nat)
    (ht : 105 ≤ t) (hm : 4 ≤ m) (hfit : m+4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m+4) = ZeroGapB.target m 11) :
    ∃ e f g h j : Nat → Nat,
      FourRows (t-1) L m e f g h j ∧
      Link (columnSum e L) L (columnSum d L) L ∧
      ((L=m+4 ∧ m%2=0) ∨ 2*m+8 ≤ L) := by
  obtain ⟨_hb,e,_f,he,_hf,_hec,_hfc,hpE,_hlang,hwidth⟩ :=
    ZeroGapBSecondActual.previous_two_B_prefixes t L m 11 d
      (by omega) hd (Or.inr rfl) hfit hp
  obtain ⟨f,g,h,j,hrows⟩ := actual_source_four_rows (t-1) L m e
    (by omega) hm hfit he hpE
  have hd' : Canonical (orbit 196 ((t-1)+1)) d L := by
    simpa only [show (t-1)+1 = t by omega] using hd
  exact ⟨e,f,g,h,j,hrows,canonical_link (t-1) L L e d he hd',hwidth⟩

end Actual196BSourceHistory

#print axioms Actual196BSourceHistory.actual_source_four_rows
#print axioms Actual196BSourceHistory.actual_B_five_rows
