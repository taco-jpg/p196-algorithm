import P196.Actual196C2BOneHNineRetainedLowAncestry
import P196.Actual196C2BOneHNineZeroReturnNinthCoupling
import P196.Actual196C2BOneHNineRetainedOneTenthScalar

/-!
Join the retained root-one predecessor history to the SAME downstream words.
The original three zero-return ports stay explicit. Root two remains retained.
The three frame utilities are exact attributed RetainedLowAncestry copies.
-/
namespace Actual196C2BOneHNineRetainedOneExcluded

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneHNineRetainedLowAncestry
open Actual196C2BOneHNineZeroReturnNinthCoupling
open Actual196C2BOneHNineRetainedOneTenthScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem growing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) (hpos : 0 < i)
    (hg : DecimalDigits.carry q K = 1) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi hg
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he

private theorem nongrowing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

private theorem carry_bit (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i≤K) : DecimalDigits.carry q i<2 :=
  Nat.lt_succ_of_le (DecimalDigits.carry_bounded q K ha.2.2.1 i hi)

private theorem small_carry_zero (x b : Nat) (hx : x≤8) (hb : b<2) :
    SevenColumn.carry x b=0 := by
  unfold SevenColumn.carry
  omega

private theorem large_carry_one (x b : Nat)
    (hx : 10≤x) (hX : x<19) (hb : b<2) :
    SevenColumn.carry x b=1 := by
  unfold SevenColumn.carry
  omega

private theorem nine_carry_one_bit (b : Nat) (hb : b<2)
    (he : SevenColumn.carry 9 b=1) : b=1 := by
  unfold SevenColumn.carry at he
  omega

private theorem four_output_high (b x : Nat) (hb : b<2) (hx : 9≤x)
    (he : x=SevenColumn.lowDigit 4 0+SevenColumn.lowDigit 4 b) :
    b=1 ∧ x=9 := by
  have hc : b=0 ∨ b=1 := by omega
  rcases hc with rfl | rfl
  · have hx8 : x=8 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using he
    exact False.elim (by omega)
  · have hx9 : x=9 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using he
    exact ⟨rfl,hx9⟩

private theorem ten_output_one_reverse (b : Nat) (hb : b<2)
    (he : 1=SevenColumn.lowDigit 10 1+SevenColumn.lowDigit 10 b) : b=0 := by
  have hc : b=0 ∨ b=1 := by omega
  rcases hc with rfl | rfl
  · rfl
  · have hbad : (1 : Nat)=2 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using he
    cases hbad

private theorem width_mono (T K : Nat) (hw : T+1=K) : T≤K := by
  omega

private theorem five_six_lower_zero (x : Nat) (hx : x=5 ∨ x=6) :
    SevenColumn.carry x 1=0 := by
  rcases hx with rfl | rfl <;> rfl

private theorem one_two_without_one (x : Nat)
    (hl : 1≤x) (hu : x≤2) (hn : x≠1) : x=2 := by
  omega

private theorem root_one_forward_tenth
    (T K L M s k : Nat) (R H U Q P F A E D S : Nat → Nat)
    (hT20 : 20≤T)
    (frame : HNineOuterNinthRestriction T K L M s k R H U Q P F A E D S)
    (hR8 : R 8=1)
    (hp7 : DecimalDigits.carry P (L-7)=1)
    (hf7 : DecimalDigits.carry F (L-7)=0)
    (ha7 : DecimalDigits.carry A (M-7)=0) :
    R 9=5 ∨ R 9=14 := by
  have inner := frame.previous.previous.previous
  have full := inner.previous
  have eighth := frame.previous.zero_return hp7 hf7 ha7
  have ninth := frame.zero_return_ninth hp7 hf7 ha7
  have hK20 : 20≤K := Nat.le_trans hT20 (width_mono T K full.width_RH)
  have hL20 : 20≤L := Nat.le_trans hK20 (width_mono K L full.width_HU)
  have h8T : 8<T := Nat.lt_of_lt_of_le (by decide : 8<20) hT20
  have h9T : 9<T := Nat.lt_of_lt_of_le (by decide : 9<20) hT20
  have h8K : 8<K := Nat.lt_of_lt_of_le (by decide : 8<20) hK20
  have h9K : 9<K := Nat.lt_of_lt_of_le (by decide : 9<20) hK20
  have h8L : 8<L := Nat.lt_of_lt_of_le (by decide : 8<20) hL20
  have h9L : 9<L := Nat.lt_of_lt_of_le (by decide : 9<20) hL20

  have hRl8 : DecimalDigits.carry R 8=1 := by
    change SevenColumn.carry (R 7) (DecimalDigits.carry R 7)=1
    rw [eighth.parent_eighth]
    exact large_carry_one 11 (DecimalDigits.carry R 7) (by decide) (by decide)
      (carry_bit R T 7 full.r_admissible
        (Nat.le_trans (by decide : 7≤20) hT20))
  have hRl9 : DecimalDigits.carry R 9=0 := by
    change SevenColumn.carry (R 8) (DecimalDigits.carry R 8)=0
    rw [hR8,hRl8]
    rfl
  have hHl8 : DecimalDigits.carry H 8=0 := by
    change SevenColumn.carry (H 7) (DecimalDigits.carry H 7)=0
    rw [eighth.inner_eighth]
    exact small_carry_zero 1 (DecimalDigits.carry H 7) (by decide)
      (carry_bit H K 7 full.h_admissible
        (Nat.le_trans (by decide : 7≤20) hK20))
  have hUl8 : DecimalDigits.carry U 8=0 := by
    change SevenColumn.carry (U 7) (DecimalDigits.carry U 7)=0
    rw [eighth.first_eighth]
    exact small_carry_zero 7 (DecimalDigits.carry U 7) (by decide)
      (carry_bit U L 7 full.u_admissible
        (Nat.le_trans (by decide : 7≤20) hL20))

  have hRrev8 := reverse_frame R T 8 full.r_admissible h8T
  change SevenColumn.carry (R 8) (DecimalDigits.carry R (T-9))=
    DecimalDigits.carry R (T-8) at hRrev8
  rw [hR8] at hRrev8
  have hRb8 : DecimalDigits.carry R (T-8)=0 :=
    hRrev8.symm.trans
      (small_carry_zero 1 (DecimalDigits.carry R (T-9)) (by decide)
        (carry_bit R T (T-9) full.r_admissible (Nat.sub_le T 9)))

  have hRH8 := growing_emission R T 8 full.r_admissible h8T
    (by decide) full.grow_R
  rw [full.map_RH 8 h8K] at hRH8
  change H 8=SevenColumn.lowDigit (R 8) (DecimalDigits.carry R 8)+
    SevenColumn.lowDigit (R 7) (DecimalDigits.carry R (T-8)) at hRH8
  rw [hR8,hRl8,eighth.parent_eighth,hRb8] at hRH8
  have hH8 : H 8=3 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hRH8

  have hHU8 := growing_emission H K 8 full.h_admissible h8K
    (by decide) full.grow_H
  rw [full.map_HU 8 h8L] at hHU8
  change U 8=SevenColumn.lowDigit (H 8) (DecimalDigits.carry H 8)+
    SevenColumn.lowDigit (H 7) (DecimalDigits.carry H (K-8)) at hHU8
  rw [hH8,hHl8,eighth.inner_eighth,ninth.inner_reverse_eight_zero] at hHU8
  have hU8 : U 8=4 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hHU8
  have hUl9 : DecimalDigits.carry U 9=0 := by
    change SevenColumn.carry (U 8) (DecimalDigits.carry U 8)=0
    rw [hU8,hUl8]
    rfl

  have hUQ8 := nongrowing_emission U L 8 full.u_admissible h8L full.nongrow_U
  rw [full.map_UQ 8 h8L] at hUQ8
  change Q 8=SevenColumn.lowDigit (U 8) (DecimalDigits.carry U 8)+
    SevenColumn.lowDigit (U 8) (DecimalDigits.carry U (L-9)) at hUQ8
  rw [hU8,hUl8] at hUQ8
  obtain ⟨hUb9,hQ8⟩ := four_output_high (DecimalDigits.carry U (L-9)) (Q 8)
    (carry_bit U L (L-9) full.u_admissible (Nat.sub_le L 9))
    ninth.second_ninth_lower hUQ8
  have hQrev8 := reverse_frame Q L 8 full.q_admissible h8L
  change SevenColumn.carry (Q 8) (DecimalDigits.carry Q (L-9))=
    DecimalDigits.carry Q (L-8) at hQrev8
  rw [hQ8,eighth.second_reverse_eight_one] at hQrev8
  have hQb9 := nine_carry_one_bit (DecimalDigits.carry Q (L-9))
    (carry_bit Q L (L-9) full.q_admissible (Nat.sub_le L 9)) hQrev8

  have hRrev9 := reverse_frame R T 9 full.r_admissible h9T
  change SevenColumn.carry (R 9) (DecimalDigits.carry R (T-10))=
    DecimalDigits.carry R (T-9) at hRrev9
  have hHrev9 := reverse_frame H K 9 full.h_admissible h9K
  change SevenColumn.carry (H 9) (DecimalDigits.carry H (K-10))=
    DecimalDigits.carry H (K-9) at hHrev9
  have hUrev9 := reverse_frame U L 9 full.u_admissible h9L
  change SevenColumn.carry (U 9) (DecimalDigits.carry U (L-10))=
    DecimalDigits.carry U (L-9) at hUrev9
  rw [hUb9] at hUrev9
  have hQrev9 := reverse_frame Q L 9 full.q_admissible h9L
  change SevenColumn.carry (Q 9) (DecimalDigits.carry Q (L-10))=
    DecimalDigits.carry Q (L-9) at hQrev9
  rw [hQb9] at hQrev9

  have hRH9 := growing_emission R T 9 full.r_admissible h9T
    (by decide) full.grow_R
  rw [full.map_RH 9 h9K] at hRH9
  change H 9=SevenColumn.lowDigit (R 9) (DecimalDigits.carry R 9)+
    SevenColumn.lowDigit (R 8) (DecimalDigits.carry R (T-9)) at hRH9
  rw [hRl9,hR8,←hRrev9] at hRH9
  have hHU9 := growing_emission H K 9 full.h_admissible h9K
    (by decide) full.grow_H
  rw [full.map_HU 9 h9L] at hHU9
  change U 9=SevenColumn.lowDigit (H 9) (DecimalDigits.carry H 9)+
    SevenColumn.lowDigit (H 8) (DecimalDigits.carry H (K-9)) at hHU9
  rw [ninth.inner_lower_nine_zero,hH8,←hHrev9] at hHU9
  have hUQ9 := nongrowing_emission U L 9 full.u_admissible h9L full.nongrow_U
  rw [full.map_UQ 9 h9L] at hUQ9
  change Q 9=SevenColumn.lowDigit (U 9) (DecimalDigits.carry U 9)+
    SevenColumn.lowDigit (U 9) (DecimalDigits.carry U (L-10)) at hUQ9
  rw [hUl9] at hUQ9
  exact forward_tenth_cases (R 9) (H 9) (U 9) (Q 9)
    (DecimalDigits.carry R (T-10)) (DecimalDigits.carry H (K-10))
    (DecimalDigits.carry U (L-10)) (DecimalDigits.carry Q (L-10))
    (Nat.lt_succ_of_le (full.r_admissible.2.2.1 9 h9T))
    (carry_bit R T (T-10) full.r_admissible (Nat.sub_le T 10))
    (carry_bit H K (K-10) full.h_admissible (Nat.sub_le K 10))
    (carry_bit U L (L-10) full.u_admissible (Nat.sub_le L 10))
    (carry_bit Q L (L-10) full.q_admissible (Nat.sub_le L 10))
    hRH9 hHU9 hUQ9 hUrev9 hQrev9

private theorem root_one_earlier_impossible
    (t T : Nat) (rd : Nat → Nat)
    (history : RetainedLowRootHistory t T 1 rd)
    (hR9 : columnSum rd T 9=5 ∨ columnSum rd T 9=14) : False := by
  obtain ⟨e,b,c,he,hb,hc,hEp,hBp,_hCp,hnE,hnB,hnC,
    _hwE,_hwB,_hwC,hER,hBE,hCB,hBr9,hCl9,hCr9,hCmin,_hCmax,terminal⟩ :=
    history.earlier
  obtain ⟨d,N,hd,hN,_hageD,_hwidthD,hgD,hDC,_hDp,
    _hDl8,_hDl9,_hDr8,_hDr9,_hCr9again,hCmod,_hCbound,hDcases⟩ :=
    terminal.predecessor
  let R0 := columnSum rd T
  let E0 := columnSum e T
  let B0 := columnSum b T
  let C0 := columnSum c T
  let D0 := columnSum d N
  have hEa : Admissible T E0 := canonical_admissible _ _ _ he
  have hBa : Admissible T B0 := canonical_admissible _ _ _ hb
  have hCa : Admissible T C0 := canonical_admissible _ _ _ hc
  have hDa : Admissible N D0 := canonical_admissible _ _ _ hd
  have h8T : 8<T := Nat.lt_of_lt_of_le (by decide : 8<20) history.width
  have h9T : 9<T := Nat.lt_of_lt_of_le (by decide : 9<20) history.width
  have h10T : 10<T := Nat.lt_of_lt_of_le (by decide : 10<20) history.width
  have h9N : 9<N := Nat.lt_of_lt_of_le (by decide : 9<19) hN
  have h10N : 10<N := Nat.lt_of_lt_of_le (by decide : 10<19) hN
  have hE7 : E0 7=15 := congrArg (fun xs : List Nat => xs.getD 7 0) hEp
  have hE8 : E0 8=10 := congrArg (fun xs : List Nat => xs.getD 8 0) hEp
  have hB8 : B0 8=4 := congrArg (fun xs : List Nat => xs.getD 8 0) hBp
  have hR8 : R0 8=1 :=
    congrArg (fun xs : List Nat => xs.getD 8 0) history.original.2.1

  have hEl8 : DecimalDigits.carry E0 8=1 := by
    change SevenColumn.carry (E0 7) (DecimalDigits.carry E0 7)=1
    rw [hE7]
    exact large_carry_one 15 (DecimalDigits.carry E0 7) (by decide) (by decide)
      (carry_bit E0 T 7 hEa (Nat.le_trans (by decide : 7≤20) history.width))
  have hEl9 : DecimalDigits.carry E0 9=1 := by
    change SevenColumn.carry (E0 8) (DecimalDigits.carry E0 8)=1
    rw [hE8,hEl8]
    rfl
  have hBl9 : DecimalDigits.carry B0 9=0 := by
    change SevenColumn.carry (B0 8) (DecimalDigits.carry B0 8)=0
    rw [hB8]
    exact small_carry_zero 4 (DecimalDigits.carry B0 8) (by decide)
      (carry_bit B0 T 8 hBa (Nat.le_trans (by decide : 8≤20) history.width))

  have hER8 := nongrowing_emission E0 T 8 hEa h8T hnE
  rw [hER 8 h8T] at hER8
  change R0 8=SevenColumn.lowDigit (E0 8) (DecimalDigits.carry E0 8)+
    SevenColumn.lowDigit (E0 8) (DecimalDigits.carry E0 (T-9)) at hER8
  rw [hR8,hE8,hEl8] at hER8
  have hEb9 : DecimalDigits.carry E0 (T-9)=0 :=
    ten_output_one_reverse (DecimalDigits.carry E0 (T-9))
      (carry_bit E0 T (T-9) hEa (Nat.sub_le T 9)) hER8

  have hCRev9 := reverse_frame C0 T 9 hCa h9T
  change SevenColumn.carry (C0 9) (DecimalDigits.carry C0 (T-10))=
    DecimalDigits.carry C0 (T-9) at hCRev9
  rw [hCr9] at hCRev9
  have hBRev9 := reverse_frame B0 T 9 hBa h9T
  change SevenColumn.carry (B0 9) (DecimalDigits.carry B0 (T-10))=
    DecimalDigits.carry B0 (T-9) at hBRev9
  rw [hBr9] at hBRev9
  have hERev9 := reverse_frame E0 T 9 hEa h9T
  change SevenColumn.carry (E0 9) (DecimalDigits.carry E0 (T-10))=
    DecimalDigits.carry E0 (T-9) at hERev9
  rw [hEb9] at hERev9

  have hCB9 := nongrowing_emission C0 T 9 hCa h9T hnC
  rw [hCB 9 h9T] at hCB9
  change B0 9=SevenColumn.lowDigit (C0 9) (DecimalDigits.carry C0 9)+
    SevenColumn.lowDigit (C0 9) (DecimalDigits.carry C0 (T-10)) at hCB9
  rw [hCl9] at hCB9
  have hBE9 := nongrowing_emission B0 T 9 hBa h9T hnB
  rw [hBE 9 h9T] at hBE9
  change E0 9=SevenColumn.lowDigit (B0 9) (DecimalDigits.carry B0 9)+
    SevenColumn.lowDigit (B0 9) (DecimalDigits.carry B0 (T-10)) at hBE9
  rw [hBl9] at hBE9
  have hER9 := nongrowing_emission E0 T 9 hEa h9T hnE
  rw [hER 9 h9T] at hER9
  change R0 9=SevenColumn.lowDigit (E0 9) (DecimalDigits.carry E0 9)+
    SevenColumn.lowDigit (E0 9) (DecimalDigits.carry E0 (T-10)) at hER9
  rw [hEl9] at hER9
  have hDcase : D0 9=9 ∨ 14≤D0 9 := by
    rcases hDcases hCmin with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  obtain ⟨hD9,hC9,hCb10,hBb10⟩ := earlier_tenth_cases
    (D0 9) (C0 9) (B0 9) (E0 9) (R0 9)
    (DecimalDigits.carry C0 (T-10)) (DecimalDigits.carry B0 (T-10))
    (DecimalDigits.carry E0 (T-10))
    (Nat.lt_succ_of_le (hDa.2.2.1 9 h9N))
    (carry_bit C0 T (T-10) hCa (Nat.sub_le T 10))
    (carry_bit B0 T (T-10) hBa (Nat.sub_le T 10))
    (carry_bit E0 T (T-10) hEa (Nat.sub_le T 10))
    hDcase hCmod hCB9 hBE9 hER9 hCRev9 hBRev9 hERev9 hR9

  have hCl10 : DecimalDigits.carry C0 10=0 := by
    change SevenColumn.carry (C0 9) (DecimalDigits.carry C0 9)=0
    rw [hCl9]
    exact five_six_lower_zero (C0 9) hC9
  have hCRev10 := reverse_frame C0 T 10 hCa h10T
  change SevenColumn.carry (C0 10) (DecimalDigits.carry C0 (T-11))=
    DecimalDigits.carry C0 (T-10) at hCRev10
  rw [hCb10] at hCRev10
  have hBRev10 := reverse_frame B0 T 10 hBa h10T
  change SevenColumn.carry (B0 10) (DecimalDigits.carry B0 (T-11))=
    DecimalDigits.carry B0 (T-10) at hBRev10
  rw [hBb10] at hBRev10
  have hCB10 := nongrowing_emission C0 T 10 hCa h10T hnC
  rw [hCB 10 h10T] at hCB10
  change B0 10=SevenColumn.lowDigit (C0 10) (DecimalDigits.carry C0 10)+
    SevenColumn.lowDigit (C0 10) (DecimalDigits.carry C0 (T-11)) at hCB10
  rw [hCl10] at hCB10
  have hupper : C0 10≤4 := nongrowing_zero_ports_upper
    (C0 10) (B0 10) (DecimalDigits.carry C0 (T-11))
    (DecimalDigits.carry B0 (T-11)) hCRev10 hBRev10 hCB10

  have hDC10 := growing_emission D0 N 10 hDa h10N (by decide) hgD
  rw [hDC 10 h10T] at hDC10
  change C0 10=SevenColumn.lowDigit (D0 10) (DecimalDigits.carry D0 10)+
    SevenColumn.lowDigit (D0 9) (DecimalDigits.carry D0 (N-10)) at hDC10
  have hdelay := fifteen_sixteen_delay_lower (D0 9)
    (DecimalDigits.carry D0 (N-10)) hD9
    (carry_bit D0 N (N-10) hDa (Nat.sub_le N 10))
  have hlower : 5≤C0 10 := by
    rw [hDC10]
    exact Nat.le_trans hdelay (Nat.le_add_left _ _)
  exact (by decide : ¬ ((5 : Nat)≤4)) (Nat.le_trans hlower hupper)

theorem retained_low_one_frame_impossible
    (t T K L M s k : Nat) (rd : Nat → Nat)
    (H U Q P F A E D S : Nat → Nat)
    (history : RetainedLowRootHistory t T 1 rd)
    (frame : HNineOuterNinthRestriction T K L M s k
      (columnSum rd T) H U Q P F A E D S)
    (hp7 : DecimalDigits.carry P (L-7)=1)
    (hf7 : DecimalDigits.carry F (L-7)=0)
    (ha7 : DecimalDigits.carry A (M-7)=0) : False := by
  have hR8 : columnSum rd T 8=1 :=
    congrArg (fun xs : List Nat => xs.getD 8 0) history.original.2.1
  have hR9 := root_one_forward_tenth T K L M s k (columnSum rd T)
    H U Q P F A E D S history.width frame hR8 hp7 hf7 ha7
  exact root_one_earlier_impossible t T rd history hR9

theorem actual_retained_low_root_two
    (t T K L M s k x : Nat) (rd : Nat → Nat)
    (H U Q P F A E D S : Nat → Nat)
    (hd : Canonical (orbit 196 t) rd T)
    (hp : wordPrefix (columnSum rd T) 9=[9,14,11,5,4,5,9,11,x])
    (hx : 1≤x ∧ x≤2)
    (frame : HNineOuterNinthRestriction T K L M s k
      (columnSum rd T) H U Q P F A E D S)
    (hp7 : DecimalDigits.carry P (L-7)=1)
    (hf7 : DecimalDigits.carry F (L-7)=0)
    (ha7 : DecimalDigits.carry A (M-7)=0) : x=2 := by
  have full := frame.previous.previous.previous.previous
  have history := actual_retained_low_root_history t T x rd
    full.width_R hd hp hx
  by_cases hx1 : x=1
  · subst x
    exact False.elim (retained_low_one_frame_impossible t T K L M s k rd
      H U Q P F A E D S history frame hp7 hf7 ha7)
  · exact one_two_without_one x hx.1 hx.2 hx1

#print axioms retained_low_one_frame_impossible
#print axioms actual_retained_low_root_two

end Actual196C2BOneHNineRetainedOneExcluded
