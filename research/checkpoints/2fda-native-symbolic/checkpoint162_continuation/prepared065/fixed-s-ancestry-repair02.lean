import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyFixedSNongrowingBalances
import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyFixedSGrowingBalances
import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyFixedFifthAncestry

/-!
Six genuine predecessors of the retained SAME fixed source.
Four nongrowing rows are followed by two genuine growing rows.
All witnesses, full forward maps, widths and original source-nine choices
are retained until the two fifth-column equations select the unique chain.
Three private structural helpers are exact attributed copies from the
accepted FixedFifthAncestry source; no original-time hypothesis is added.
Source-only candidate; Root owns strict Lean and imported audits.
-/
namespace Actual196TwoFourteenOuterOneZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneLowFourStepMode

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_five
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 5 = wordPrefix (columnSum d L) 5 := by
  rw [prefix_five,prefix_five,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]

private theorem actual_nongrowing_five_relation
    (t L u v w x y : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [u,v,w,x,y])
    (hmode : ∀ q K, Admissible K q → 5 ≤ K →
      wordPrefix (nextColumns q K) 5 = [u,v,w,x,y] →
      DecimalDigits.carry q K = 0) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [u,v,w,x,y] (wordPrefix (columnSum e K) 5) 0 0 := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (image_five q K L d (by omega) hcols).trans hp
  have ho := hmode q K ha hK hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix q K 5 [u,v,w,x,y] ha hK ho hip⟩

private theorem fixed_r_nongrowing_mode
    (u v : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [8,4,1,u,v]) :
    DecimalDigits.carry q K = 0 := by
  apply short_forward_nongrowing 8 [4,1,u,v] (by decide) (by decide)
    (q := q) (K := K) (ha := ha) (hK := by change 5 ≤ K; exact hK)
    (hp := hp)
  intro s h
  obtain ⟨A,z,_s1,_hs,_hA,hz,_hy,hv0,_tail⟩ := overflow_uncons h
  change 4 = (A+1)%10+(17+z)%10 at hv0
  omega

private theorem fixed_t_nongrowing_mode
    (u v : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [4,2,0,u,v]) :
    DecimalDigits.carry q K = 0 := by
  apply short_forward_nongrowing 4 [2,0,u,v] (by decide) (by decide)
    (q := q) (K := K) (ha := ha) (hK := by change 5 ≤ K; exact hK)
    (hp := hp)
  intro s h
  obtain ⟨A,z,_s1,_hs,_hA,hz,_hy,hv0,_tail⟩ := overflow_uncons h
  change 2 = (A+1)%10+(13+z)%10 at hv0
  omega

private theorem fixed_u_nongrowing_mode
    (u v : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [2,1,0,u,v]) :
    DecimalDigits.carry q K = 0 := by
  apply short_forward_nongrowing 2 [1,0,u,v] (by decide) (by decide)
    (q := q) (K := K) (ha := ha) (hK := by change 5 ≤ K; exact hK)
    (hp := hp)
  intro s h
  obtain ⟨A,z,_s1,_hs,hA,hz,_hy,hv0,tail0⟩ := overflow_uncons h
  have hdivA := Nat.mod_add_div (A+1) 10
  change 1 = (A+1)%10+(11+z)%10 at hv0
  have hz0 : z = 0 := by omega
  have hA9 : A = 9 := by omega
  rw [hA9,hz0] at tail0
  change OverflowTail [0,u,v] _ 9 1 0 at tail0
  obtain ⟨B,w,_s2,_hs2,_hB,hw,hy1,hv1,_tail1⟩ := overflow_uncons tail0
  change (9+w)/10 = 0 at hy1
  have hw0 : w = 0 := by omega
  change 0 = (B+1)%10+(9+w)%10 at hv1
  omega

private theorem fixed_growing_five_frame
    (v a b c e : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 5 = [v,a,b,c,e]) :
    q 0 = overflowFirst v ∧
      OverflowTail [a,b,c,e] (segment q 1 4)
        (overflowFirst v) (SevenColumn.carry (overflowFirst v) 0) 1 := by
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = v at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0 = 1 + lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have houter : v = 1 + lowDigit (q 0) 0 := hhead.symm.trans hout
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = overflowFirst v := heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4 = [a,b,c,e] at hrest
  rw [hrest,hzero] at htail
  exact ⟨hzero,htail⟩

private theorem fixed_prefix_five_of_tail
    (q : Nat → Nat) (u v w x y : Nat)
    (hzero : q 0 = u) (hsegment : segment q 1 4 = [v,w,x,y]) :
    wordPrefix q 5 = [u,v,w,x,y] := by
  have h := congrArg (fun s : List Nat => u :: s) hsegment
  change [u,q 1,q 2,q 3,q 4] = [u,v,w,x,y] at h
  rw [prefix_five,hzero]
  exact h

private theorem fixed_nine_nine_ten_actual_ports
    (q : Nat → Nat) (H a b : Nat)
    (ha : Admissible H q) (hH : 7 ≤ H)
    (haBit : a < 2) (hbBit : b < 2)
    (ho : DecimalDigits.carry q H = 1)
    (hp : wordPrefix q 5 = [9,9,10,2+9*a,4+9*b]) :
    9 ≤ H ∧ DecimalDigits.carry q 4 = a ∧ DecimalDigits.carry q 5 = b ∧
    DecimalDigits.carry q (H-1) = 1 ∧
    DecimalDigits.carry q (H-2) = 1 ∧
    DecimalDigits.carry q (H-3) = a ∧
    DecimalDigits.carry q (H-4) = b ∧
    ∃ z, z < 2 ∧ DecimalDigits.carry q (H-5) = z ∧
      SevenColumn.carry (4+9*b) z = b ∧
      (H = 9 → b = 0 ∧ z = a) := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  have h4 := congrArg (fun s : List Nat => s.getD 4 0) hp
  change q 0 = 9 at h0
  change q 1 = 9 at h1
  change q 2 = 10 at h2
  change q 3 = 2+9*a at h3
  change q 4 = 4+9*b at h4
  have hlow3 : DecimalDigits.carry q 3 = 1 := by
    simp [DecimalDigits.carry,h0,h1,h2]
  have hl4 := (folded_carry_transition q H 3 (by omega) ha.2.2.2.1).1
  change DecimalDigits.carry q 4 = (q 3+DecimalDigits.carry q 3)/10 at hl4
  rw [h3,hlow3] at hl4
  have hlow4 : DecimalDigits.carry q 4 = a := by omega
  have hl5 := (folded_carry_transition q H 4 (by omega) ha.2.2.2.1).1
  change DecimalDigits.carry q 5 = (q 4+DecimalDigits.carry q 4)/10 at hl5
  rw [h4,hlow4] at hl5
  have hlow5 : DecimalDigits.carry q 5 = b := by omega
  have hb1 := DecimalDigits.carry_bounded q H ha.2.2.1 (H-1) (by omega)
  have hb2 := DecimalDigits.carry_bounded q H ha.2.2.1 (H-2) (by omega)
  have hb5 := DecimalDigits.carry_bounded q H ha.2.2.1 (H-5) (by omega)
  have hr0 := (folded_carry_transition q H 0 (by omega) ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hr0
  rw [h0,ho] at hr0
  have hupper1 : DecimalDigits.carry q (H-1) = 1 := by omega
  have hr1 := (folded_carry_transition q H 1 (by omega) ha.2.2.2.1).2
  have hi1 : H-1-1 = H-2 := by omega
  rw [hi1,h1,hupper1] at hr1
  have hupper2 : DecimalDigits.carry q (H-2) = 1 := by omega
  have hr4 := (folded_carry_transition q H 4 (by omega) ha.2.2.2.1).2
  have hi4 : H-1-4 = H-5 := by omega
  rw [hi4,h4] at hr4
  have hupper4 : DecimalDigits.carry q (H-4) = b := by omega
  have hr3 := (folded_carry_transition q H 3 (by omega) ha.2.2.2.1).2
  have hi3 : H-1-3 = H-4 := by omega
  rw [hi3,h3,hupper4] at hr3
  have hupper3 : DecimalDigits.carry q (H-3) = a := by omega
  have hH9 : 9 ≤ H := by
    by_cases h7 : H = 7
    · have hs := ha.2.2.2.1 2 (by omega)
      have hs' : q 2 = q 4 := by simpa only [h7] using hs
      rw [h2,h4] at hs'
      omega
    · by_cases h8 : H = 8
      · have hs := ha.2.2.2.1 3 (by omega)
        have hs' : q 3 = q 4 := by simpa only [h8] using hs
        rw [h3,h4] at hs'
        omega
      · omega
  have hterminal : SevenColumn.carry (4+9*b) (DecimalDigits.carry q (H-5)) = b := by
    change (4+9*b+DecimalDigits.carry q (H-5))/10 = b
    exact hr4.symm.trans hupper4
  refine ⟨hH9,hlow4,hlow5,hupper1,hupper2,hupper3,hupper4,
    DecimalDigits.carry q (H-5),by omega,rfl,hterminal,?_⟩
  intro h9
  have hparity := ha.2.2.2.2 4 (by omega) (by omega)
  rw [h4] at hparity
  refine ⟨by omega,?_⟩
  simpa only [h9] using hlow4

/-- The exact six predecessors belong to the supplied actual fixed row.
The first four widths are unchanged; the two genuine growing links reduce
the width by two. Both final bits and the actual terminal reverse carry remain. -/
structure FiveFamilyFixedSSixPredecessors
    (t L : Nat) (d rRow tRow uRow vRow wRow qRow : Nat → Nat)
    (wWidth qWidth qBitA qBitB qLast : Nat) : Prop where
  initial : Canonical (orbit 196 t) d L
  initialPrefix : wordPrefix (columnSum d L) 5 = [16,8,3,9,0]
  initialWidth : 11 ≤ L
  initialTime : 6 ≤ t
  rCanonical : Canonical (orbit 196 (t-1)) rRow L
  rWidth : nextWidth (columnSum rRow L) L = L
  rMap : ∀ i, i < L → nextColumns (columnSum rRow L) L i =
    columnSum d L i
  rMode : DecimalDigits.carry (columnSum rRow L) L = 0
  rIncoming : NoOverflow [16,8,3,9,0] (wordPrefix (columnSum rRow L) 5) 0 0
  rPrefix : wordPrefix (columnSum rRow L) 5 = [8,4,1,14,9]
  tCanonical : Canonical (orbit 196 (t-2)) tRow L
  tWidth : nextWidth (columnSum tRow L) L = L
  tMap : ∀ i, i < L → nextColumns (columnSum tRow L) L i =
    columnSum rRow L i
  tMode : DecimalDigits.carry (columnSum tRow L) L = 0
  tIncoming : NoOverflow [8,4,1,14,9] (wordPrefix (columnSum tRow L) 5) 0 0
  tPrefix : wordPrefix (columnSum tRow L) 5 = [4,2,0,17,9]
  uCanonical : Canonical (orbit 196 (t-3)) uRow L
  uWidth : nextWidth (columnSum uRow L) L = L
  uMap : ∀ i, i < L → nextColumns (columnSum uRow L) L i =
    columnSum tRow L i
  uMode : DecimalDigits.carry (columnSum uRow L) L = 0
  uIncoming : NoOverflow [4,2,0,17,9] (wordPrefix (columnSum uRow L) 5) 0 0
  uPrefix : wordPrefix (columnSum uRow L) 5 = [2,1,0,8,9]
  vCanonical : Canonical (orbit 196 (t-4)) vRow L
  vWidth : nextWidth (columnSum vRow L) L = L
  vMap : ∀ i, i < L → nextColumns (columnSum vRow L) L i =
    columnSum uRow L i
  vMode : DecimalDigits.carry (columnSum vRow L) L = 0
  vIncoming : NoOverflow [2,1,0,8,9] (wordPrefix (columnSum vRow L) 5) 0 0
  vPrefix : wordPrefix (columnSum vRow L) 5 = [1,0,10,3,9]
  wCanonical : Canonical (orbit 196 (t-5)) wRow wWidth
  wLength : wWidth+1 = L
  wWidthEq : nextWidth (columnSum wRow wWidth) wWidth = L
  wMap : ∀ i, i < L → nextColumns (columnSum wRow wWidth) wWidth i =
    columnSum vRow L i
  wMode : DecimalDigits.carry (columnSum wRow wWidth) wWidth = 1
  wIncoming : OverflowTail [0,10,3,9] (segment (columnSum wRow wWidth) 1 4) 10 1 1
  wPrefix : wordPrefix (columnSum wRow wWidth) 5 = [10,9,0,3,6]
  qCanonical : Canonical (orbit 196 (t-6)) qRow qWidth
  qLength : qWidth+1 = wWidth
  qWidthLower : 9 ≤ qWidth
  qWidthEq : nextWidth (columnSum qRow qWidth) qWidth = wWidth
  qMap : ∀ i, i < wWidth → nextColumns (columnSum qRow qWidth) qWidth i =
    columnSum wRow wWidth i
  qMode : DecimalDigits.carry (columnSum qRow qWidth) qWidth = 1
  qIncoming : OverflowTail [9,0,3,6] (segment (columnSum qRow qWidth) 1 4) 9 0 1
  qA : qBitA < 2
  qB : qBitB < 2
  qZ : qLast < 2
  qPrefix : wordPrefix (columnSum qRow qWidth) 5 =
    [9,9,10,2+9*qBitA,4+9*qBitB]
  qLowerFour : DecimalDigits.carry (columnSum qRow qWidth) 4 = qBitA
  qLowerFive : DecimalDigits.carry (columnSum qRow qWidth) 5 = qBitB
  qUpperOne : DecimalDigits.carry (columnSum qRow qWidth) (qWidth-1) = 1
  qUpperTwo : DecimalDigits.carry (columnSum qRow qWidth) (qWidth-2) = 1
  qUpperThree : DecimalDigits.carry (columnSum qRow qWidth) (qWidth-3) = qBitA
  qUpperFour : DecimalDigits.carry (columnSum qRow qWidth) (qWidth-4) = qBitB
  qUpperFive : DecimalDigits.carry (columnSum qRow qWidth) (qWidth-5) = qLast
  qTerminal : SevenColumn.carry (4+9*qBitB) qLast = qBitB
  qCentral : qWidth = 9 → qBitB = 0 ∧ qLast = qBitA

theorem actual_five_family_fixed_s_six_predecessors
    (t L : Nat) (d : Nat → Nat) (hL : 9 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [16,8,3,9,0]) :
    ∃ R T U V W Q K H a b z,
      FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z := by
  have hmodeS : ∀ q K, Admissible K q → 5 ≤ K →
      wordPrefix (nextColumns q K) 5 = [16,8,3,9,0] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha _hK hip
    have hhead := congrArg (fun s : List Nat => s.headD 0) hip
    change nextColumns q K 0 = 16 at hhead
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨R,K1,hR,hK1,hwR,hmapR,hoR,hnoR⟩ :=
    actual_nongrowing_five_relation t L 16 8 3 9 0 d
      (by omega) hd hp hmodeS
  subst K1
  have hRSource := five_family_fixed_s_nongrowing_sources _ hnoR
  obtain ⟨rC,rE,hpR,hRcases⟩ :
      ∃ C E, wordPrefix (columnSum R L) 5 = [8,4,1,C,E] ∧
        ((C = 9 ∧ E = 10) ∨ (C = 14 ∧ E = 9)) := by
    rcases hRSource with hs | hs
    · exact ⟨9,10,hs,Or.inl (⟨rfl,rfl⟩)⟩
    · exact ⟨14,9,hs,Or.inr (⟨rfl,rfl⟩)⟩
  obtain ⟨T,K2,hTraw,hK2,hwT,hmapT,hoT,hnoT⟩ :=
    actual_nongrowing_five_relation (t-1) L 8 4 1 rC rE R
      (by omega) hR hpR (fixed_r_nongrowing_mode rC rE)
  subst K2
  have hT : Canonical (orbit 196 (t-2)) T L := by
    have htime : t-1-1 = t-2 := by omega
    simpa only [htime] using hTraw
  have hRT := five_family_fixed_r_nongrowing_sources rC rE _ hRcases hnoT
  obtain ⟨tC,tE,hpT,hTcases⟩ :
      ∃ C E, wordPrefix (columnSum T L) 5 = [4,2,0,C,E] ∧
        ((C = 9 ∧ E = 15) ∨ (C = 14 ∧ E = 14) ∨ (C = 17 ∧ E = 4) ∨ (C = 17 ∧ E = 9)) := by
    rcases hRT with ⟨_hc,_he,hs⟩ | ⟨_hc,_he,hs⟩ | ⟨_hc,_he,hs⟩ | ⟨_hc,_he,hs⟩
    · exact ⟨9,15,hs,Or.inl (⟨rfl,rfl⟩)⟩
    · exact ⟨14,14,hs,Or.inr (Or.inl (⟨rfl,rfl⟩))⟩
    · exact ⟨17,9,hs,Or.inr (Or.inr (Or.inr (⟨rfl,rfl⟩)))⟩
    · exact ⟨17,4,hs,Or.inr (Or.inr (Or.inl (⟨rfl,rfl⟩)))⟩
  obtain ⟨U,K3,hUraw,hK3,hwU,hmapU,hoU,hnoU⟩ :=
    actual_nongrowing_five_relation (t-2) L 4 2 0 tC tE T
      (by omega) hT hpT (fixed_t_nongrowing_mode tC tE)
  subst K3
  have hU : Canonical (orbit 196 (t-3)) U L := by
    have htime : t-2-1 = t-3 := by omega
    simpa only [htime] using hUraw
  have hTU := five_family_fixed_t_nongrowing_sources tC tE _ hTcases hnoU
  obtain ⟨uC,uE,hpU,hUcases⟩ :
      ∃ C E, wordPrefix (columnSum U L) 5 = [2,1,0,C,E] ∧
        ((C = 4 ∧ E = 17) ∨ (C = 7 ∧ E = 7) ∨ (C = 8 ∧ E = 12) ∨ (C = 8 ∧ E = 9) ∨ (C = 8 ∧ E = 14)) := by
    rcases hTU with ⟨_hc,_he,hs⟩ | ⟨_hc,_he,hs⟩ | ⟨_hc,_he,hs⟩ | ⟨_hc,_he,hs⟩ | ⟨_hc,_he,hs⟩
    · exact ⟨4,17,hs,Or.inl (⟨rfl,rfl⟩)⟩
    · exact ⟨7,7,hs,Or.inr (Or.inl (⟨rfl,rfl⟩))⟩
    · exact ⟨8,12,hs,Or.inr (Or.inr (Or.inl (⟨rfl,rfl⟩)))⟩
    · exact ⟨8,9,hs,Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl⟩))))⟩
    · exact ⟨8,14,hs,Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl⟩))))⟩
  obtain ⟨V,K4,hVraw,hK4,hwV,hmapV,hoV,hnoV⟩ :=
    actual_nongrowing_five_relation (t-3) L 2 1 0 uC uE U
      (by omega) hU hpU (fixed_u_nongrowing_mode uC uE)
  subst K4
  have hV : Canonical (orbit 196 (t-4)) V L := by
    have htime : t-3-1 = t-4 := by omega
    simpa only [htime] using hVraw
  have hUV := five_family_fixed_u_nongrowing_sources uC uE _ hUcases hnoV
  obtain ⟨vC,vE,hpV,hVcases⟩ :
      ∃ C E, wordPrefix (columnSum V L) 5 = [1,0,10,C,E] ∧
        ((C = 1 ∧ E = 18) ∨ (C = 3 ∧ E = 3) ∨ (C = 3 ∧ E = 16) ∨ (C = 3 ∧ E = 9) ∨ (C = 3 ∧ E = 14) ∨ (C = 3 ∧ E = 17)) := by
    rcases hUV with ⟨_hc,_he,hs⟩ | ⟨_hc,_he,hs⟩ | ⟨_hc,_he,hs⟩ | ⟨_hc,_he,hs⟩ | ⟨_hc,_he,hs⟩ | ⟨_hc,_he,hs⟩
    · exact ⟨1,18,hs,Or.inl (⟨rfl,rfl⟩)⟩
    · exact ⟨3,3,hs,Or.inr (Or.inl (⟨rfl,rfl⟩))⟩
    · exact ⟨3,16,hs,Or.inr (Or.inr (Or.inl (⟨rfl,rfl⟩)))⟩
    · exact ⟨3,9,hs,Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl⟩))))⟩
    · exact ⟨3,14,hs,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl⟩)))))⟩
    · exact ⟨3,17,hs,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl⟩)))))⟩
  have hVC1 : 1 ≤ vC := by
    rcases hVcases with h | h | h | h | h | h <;> omega
  have hVC3 : vC ≤ 3 := by
    rcases hVcases with h | h | h | h | h | h <;> omega
  have hVzero := congrArg (fun s : List Nat => s.headD 0) hpV
  change columnSum V L 0 = 1 at hVzero
  have htV := actual_width_four_positive (t-4) L V (by omega) hV
  obtain ⟨W,K,hWraw,hwW,hmapW,hoW⟩ :=
    actual_head_one_growing_predecessor (t-4) L V htV (by omega) hV hVzero
  have hW : Canonical (orbit 196 (t-5)) W K := by
    have htime : t-4-1 = t-5 := by omega
    simpa only [htime] using hWraw
  let wCols := columnSum W K
  have haW : Admissible K wCols := canonical_admissible _ _ _ hW
  change nextWidth wCols K = L at hwW
  change DecimalDigits.carry wCols K = 1 at hoW
  have hKL : K+1 = L := by simpa [nextWidth,hoW] using hwW
  have hK : 8 ≤ K := by omega
  have hipW := (image_five wCols K L V (by omega) hmapW).trans hpV
  obtain ⟨hWzeroRaw,htailW⟩ :=
    fixed_growing_five_frame 1 0 10 vC vE wCols K haW (by omega) hoW hipW
  have hWzero : wCols 0 = 10 := by simpa [overflowFirst] using hWzeroRaw
  change OverflowTail [0,10,vC,vE] (segment wCols 1 4) 10 1 1 at htailW
  obtain ⟨r,n,zW,G,hr,hn,hzW,hG,hsegmentW,hEbound,hpreviousW,hvalueW,hterminalW⟩ :=
    five_family_one_zero_ten_growing_fifth vC vE hVC1 hVC3 _ htailW
  have hselected : vC = 3 ∧ (vE = 3 ∨ vE = 9) := by
    rcases hVcases with h | h | h | h | h | h <;> omega
  obtain ⟨hVC,hVEcases⟩ := hselected
  subst vC
  have hpW : wordPrefix wCols 5 = [10,9,0,3+9*r,G] :=
    fixed_prefix_five_of_tail wCols 10 9 0 (3+9*r) G hWzero hsegmentW
  have hWone := congrArg (fun s : List Nat => s.getD 0 0) hsegmentW
  have hWtwo := congrArg (fun s : List Nat => s.getD 1 0) hsegmentW
  change wCols 1 = 9 at hWone
  change wCols 2 = 0 at hWtwo
  have hpWthree : wordPrefix wCols 3 = [10,9,0] := by
    rw [prefix_three,hWzero,hWone,hWtwo]
  have htW := actual_width_four_positive (t-5) K W (by omega) hW
  have ht6 : 6 ≤ t := by omega
  obtain ⟨Q,H,hQraw,hwQ,hmapQ,hoQ,hHK⟩ :=
    actual_five_family_ten_nine_zero_growing_predecessor
      (t-5) K W (by omega) hW hpWthree
  have hQ : Canonical (orbit 196 (t-6)) Q H := by
    have htime : t-5-1 = t-6 := by omega
    simpa only [htime] using hQraw
  let qCols := columnSum Q H
  have haQ : Admissible H qCols := canonical_admissible _ _ _ hQ
  have hH : 7 ≤ H := by omega
  have hipQ := (image_five qCols H K W (by omega) hmapQ).trans hpW
  obtain ⟨hQzeroRaw,htailQ⟩ :=
    fixed_growing_five_frame 10 9 0 (3+9*r) G qCols H haQ (by omega) hoQ hipQ
  have hQzero : qCols 0 = 9 := by simpa [overflowFirst] using hQzeroRaw
  change OverflowTail [9,0,3+9*r,G] (segment qCols 1 4) 9 0 1 at htailQ
  obtain ⟨hr0,hG1,hG12,a,b,_zQ,F,haBit,hbBit,_hzQ,hF,hsegmentQ,
      _hpreviousQ,_hvalueQ,_hterminalQ,hF6⟩ :=
    five_family_ten_nine_zero_three_plus_growing_fifth r G hr _ htailQ
  have hfixedVE : vE = 9 ∧ G = 6 ∧ n = 0 := by
    have hval : vE = G % 10 + (3 + n) := by
      have hsmall : 3 + n < 10 := by omega
      simpa only [hr0,Nat.mul_zero,Nat.add_zero,SevenColumn.lowDigit,
        Nat.mod_eq_of_lt hsmall] using hvalueW
    have hterm := hterminalW
    simp only [SevenColumn.carry] at hterm
    have hnCases : n = 0 ∨ n = 1 := by omega
    rcases hnCases with hn0 | hn1
    · have hterm0 : (G + zW) / 10 = 0 := by
        simpa only [hn0] using hterm
      have hGlt : G < 10 := by omega
      have hvalue : vE = G + (3 + n) := by
        simpa only [Nat.mod_eq_of_lt hGlt] using hval
      have hv9 : vE = 9 := by
        rcases hVEcases with he3 | he9 <;> omega
      exact ⟨hv9, by omega, hn0⟩
    · have hterm1 : (G + zW) / 10 = 1 := by
        simpa only [hn1] using hterm
      have hG9 : 9 ≤ G := by omega
      have hGcases : G = 9 ∨ G = 10 ∨ G = 11 ∨ G = 12 := by omega
      exfalso
      rcases hGcases with rfl | rfl | rfl | rfl <;>
        rcases hVEcases with he3 | he9 <;> omega
  obtain ⟨hvE9,hG6,_hn0⟩ := hfixedVE
  have hpVfixed : wordPrefix (columnSum V L) 5 = [1,0,10,3,9] := by
    simpa only [hvE9] using hpV
  have hpWfixed : wordPrefix wCols 5 = [10,9,0,3,6] := by
    simpa only [hr0,hG6,Nat.mul_zero,Nat.add_zero] using hpW
  have htailWfixed : OverflowTail [0,10,3,9] (segment wCols 1 4) 10 1 1 := by
    simpa only [hvE9] using htailW
  have htailQfixed : OverflowTail [9,0,3,6] (segment qCols 1 4) 9 0 1 := by
    simpa only [hr0,hG6,Nat.mul_zero,Nat.add_zero] using htailQ
  obtain ⟨hFvalue,_hFlow⟩ := hF6 hG6
  have hsegmentQfixed : segment qCols 1 4 = [9,10,2+9*a,4+9*b] := by
    simpa only [hFvalue] using hsegmentQ
  have hpQfixed : wordPrefix qCols 5 = [9,9,10,2+9*a,4+9*b] :=
    fixed_prefix_five_of_tail qCols 9 9 10 (2+9*a) (4+9*b) hQzero hsegmentQfixed
  obtain ⟨hH9,hlowQ4,hlowQ5,hupperQ1,hupperQ2,hupperQ3,hupperQ4,
      z,hz,hupperQ5,hterminalQ,hcentralQ⟩ :=
    fixed_nine_nine_ten_actual_ports qCols H a b haQ hH haBit hbBit hoQ hpQfixed
  have hULast : columnSum V L 4 = 9 := by
    have h := congrArg (fun s : List Nat => s.getD 4 0) hpVfixed
    change columnSum V L 4 = 9 at h
    exact h
  have hUSelected : uC = 8 ∧ uE = 9 := by
    rcases hUV with ⟨hc,he,hs⟩ | ⟨hc,he,hs⟩ | ⟨hc,he,hs⟩ | ⟨hc,he,hs⟩ | ⟨hc,he,hs⟩ | ⟨hc,he,hs⟩
    · have h := congrArg (fun s : List Nat => s.getD 4 0) hs
      change columnSum V L 4 = 18 at h
      omega
    · have h := congrArg (fun s : List Nat => s.getD 4 0) hs
      change columnSum V L 4 = 3 at h
      omega
    · have h := congrArg (fun s : List Nat => s.getD 4 0) hs
      change columnSum V L 4 = 16 at h
      omega
    · exact ⟨hc,he⟩
    · have h := congrArg (fun s : List Nat => s.getD 4 0) hs
      change columnSum V L 4 = 14 at h
      omega
    · have h := congrArg (fun s : List Nat => s.getD 4 0) hs
      change columnSum V L 4 = 17 at h
      omega
  obtain ⟨hUC,hUE⟩ := hUSelected
  have hpUfixed : wordPrefix (columnSum U L) 5 = [2,1,0,8,9] := by
    simpa only [hUC,hUE] using hpU
  have hTLast : columnSum U L 4 = 9 := by
    have h := congrArg (fun s : List Nat => s.getD 4 0) hpUfixed
    change columnSum U L 4 = 9 at h
    exact h
  have hTSelected : tC = 17 ∧ tE = 9 := by
    rcases hTU with ⟨hc,he,hs⟩ | ⟨hc,he,hs⟩ | ⟨hc,he,hs⟩ | ⟨hc,he,hs⟩ | ⟨hc,he,hs⟩
    · have h := congrArg (fun s : List Nat => s.getD 4 0) hs
      change columnSum U L 4 = 17 at h
      omega
    · have h := congrArg (fun s : List Nat => s.getD 4 0) hs
      change columnSum U L 4 = 7 at h
      omega
    · have h := congrArg (fun s : List Nat => s.getD 4 0) hs
      change columnSum U L 4 = 12 at h
      omega
    · exact ⟨hc,he⟩
    · have h := congrArg (fun s : List Nat => s.getD 4 0) hs
      change columnSum U L 4 = 14 at h
      omega
  obtain ⟨hTC,hTE⟩ := hTSelected
  have hpTfixed : wordPrefix (columnSum T L) 5 = [4,2,0,17,9] := by
    simpa only [hTC,hTE] using hpT
  have hRLast : columnSum T L 4 = 9 := by
    have h := congrArg (fun s : List Nat => s.getD 4 0) hpTfixed
    change columnSum T L 4 = 9 at h
    exact h
  have hRSelected : rC = 14 ∧ rE = 9 := by
    rcases hRT with ⟨hc,he,hs⟩ | ⟨hc,he,hs⟩ | ⟨hc,he,hs⟩ | ⟨hc,he,hs⟩
    · have h := congrArg (fun s : List Nat => s.getD 4 0) hs
      change columnSum T L 4 = 15 at h
      omega
    · have h := congrArg (fun s : List Nat => s.getD 4 0) hs
      change columnSum T L 4 = 14 at h
      omega
    · exact ⟨hc,he⟩
    · have h := congrArg (fun s : List Nat => s.getD 4 0) hs
      change columnSum T L 4 = 4 at h
      omega
  obtain ⟨hRC,hRE⟩ := hRSelected
  have hpRfixed : wordPrefix (columnSum R L) 5 = [8,4,1,14,9] := by
    simpa only [hRC,hRE] using hpR
  refine ⟨R,T,U,V,W,Q,K,H,a,b,z,?_⟩
  exact {
    initial := hd
    initialPrefix := hp
    initialWidth := by omega
    initialTime := ht6
    rCanonical := hR
    rWidth := hwR
    rMap := hmapR
    rMode := hoR
    rIncoming := hnoR
    rPrefix := hpRfixed
    tCanonical := hT
    tWidth := hwT
    tMap := hmapT
    tMode := hoT
    tIncoming := by simpa only [hRC,hRE] using hnoT
    tPrefix := hpTfixed
    uCanonical := hU
    uWidth := hwU
    uMap := hmapU
    uMode := hoU
    uIncoming := by simpa only [hTC,hTE] using hnoU
    uPrefix := hpUfixed
    vCanonical := hV
    vWidth := hwV
    vMap := hmapV
    vMode := hoV
    vIncoming := by simpa only [hUC,hUE] using hnoV
    vPrefix := hpVfixed
    wCanonical := hW
    wLength := hKL
    wWidthEq := hwW
    wMap := hmapW
    wMode := hoW
    wIncoming := htailWfixed
    wPrefix := hpWfixed
    qCanonical := hQ
    qLength := hHK
    qWidthLower := hH9
    qWidthEq := hwQ
    qMap := hmapQ
    qMode := hoQ
    qIncoming := htailQfixed
    qA := haBit
    qB := hbBit
    qZ := hz
    qPrefix := hpQfixed
    qLowerFour := hlowQ4
    qLowerFive := hlowQ5
    qUpperOne := hupperQ1
    qUpperTwo := hupperQ2
    qUpperThree := hupperQ3
    qUpperFour := hupperQ4
    qUpperFive := hupperQ5
    qTerminal := hterminalQ
    qCentral := hcentralQ }

/-- Refine the supplied original C history using its SAME retained S witness.
The original record and every earlier forward map remain available. -/
theorem five_family_fifteen_eleven_fixed_six_predecessors
    (t L : Nat) (d : Nat → Nat)
    (h : FiveFamilyFifteenElevenFixedAncestry t L d) :
    FiveFamilyFifteenElevenFixedAncestry t L d ∧
    ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H+1 = L ∧
      wordPrefix (columnSum f H) 5 = [16,8,3,9,0] ∧
      ∃ R T U V W Q K J a b z,
        FiveFamilyFixedSSixPredecessors (t-2) H f R T U V W Q K J a b z := by
  have hcopy := h
  rcases hcopy with
    ⟨_hd,_hL,_hp,e,K,f,H,_z,_he,hf,hKL,hHK,hH9,_hw,_hcols,_ho,
      _hno,_hs,_hwf,_hcolsf,_hof,_htail,hS,_hz,_hterminal⟩
  obtain ⟨R,T,U,V,W,Q,K',J,a,b,z,hNew⟩ :=
    actual_five_family_fixed_s_six_predecessors (t-2) H f hH9 hf hS
  exact ⟨h,f,H,hf,by omega,hS,R,T,U,V,W,Q,K',J,a,b,z,hNew⟩

#print axioms actual_five_family_fixed_s_six_predecessors
#print axioms five_family_fifteen_eleven_fixed_six_predecessors

end Actual196TwoFourteenOuterOneZero
