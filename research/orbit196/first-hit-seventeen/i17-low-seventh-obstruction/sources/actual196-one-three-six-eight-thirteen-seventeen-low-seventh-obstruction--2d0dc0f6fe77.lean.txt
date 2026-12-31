import Lean
import P196.Actual196TenTwoFourCommonSixteenNineCoupling
import P196.Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
import P196.Actual196TenTwoFourCommonGrowingPredecessor

/-!
A complete actual-branch obstruction for
[1,3,6,8,13,17,17,x] with x at most nine.

The two actual predecessors remain the SAME canonical words supplied by
the accepted incoming and common-predecessor interfaces. The word proof
uses their two complete growing maps. Both reverse ports beyond the
seventh column remain the actual carries of those words.

The two private carry/emission interfaces below are references to the
accepted cc5d module, with no copied proof. The earlier common six-column
frame, actual predecessor construction and unique incoming classification
are reused with zero additional proof credit. No inverse enumeration,
FirstHit replacement, or global exclusion is asserted.
-/
namespace Actual196OneThreeSixEightThirteenSeventeenLowSeventhObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenTwoFourCommonGrowingSourceFrame
open Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
open Actual196TenTwoFourCommonGrowingPredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "seventeenCommonAccepted%" n:ident : term => do
  let name := Lean.mkPrivateNameCore
    `P196.Actual196TenTwoFourCommonSixteenNineCoupling
    (`Actual196TenTwoFourCommonSixteenNineCoupling ++ n.getId)
  pure (Lean.mkIdent name)

private theorem seventeen_seventh_width
    (i : Nat → Nat) (M : Nat) (hi : Admissible M i) (hM : 8≤M)
    (hp : wordPrefix i 6=[1,3,6,8,13,17]) (h6 : i 6=17) :
    10≤M := by
  have h1 : i 1=3 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 : i 2=6 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  by_cases hwide : 10≤M
  · exact hwide
  · have hcases : M=8 ∨ M=9 := by omega
    rcases hcases with rfl | rfl
    · have hs := hi.2.2.2.1 1 (by decide)
      change i 1=i 6 at hs
      omega
    · have hs := hi.2.2.2.1 2 (by decide)
      change i 2=i 6 at hs
      omega

private theorem bounded_seventeen_source
    (A x y : Nat) (hA : A≤12) (hx : x<2) (hy : y<2)
    (hem : 17=SevenColumn.lowDigit A 0+SevenColumn.lowDigit 8 x)
    (hrev : SevenColumn.carry A y=x) :
    A=9 ∧ x=0 ∧ y=0 := by
  have hx01 : x=0 ∨ x=1 := by omega
  rcases hx01 with hx0 | hx1
  · have hvalue := hem
    simp only [hx0,SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod] at hvalue
    have hA9 : A=9 := by omega
    have hback := hrev
    rw [hA9,hx0] at hback
    change (9+y)/10=0 at hback
    exact ⟨hA9,hx0,by omega⟩
  · have hvalue := hem
    simp only [hx1,SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceMod] at hvalue
    have hA8 : A=8 := by omega
    have hback := hrev
    rw [hA8,hx1] at hback
    change (8+y)/10=1 at hback
    omega

private theorem nine_then_zero_impossible
    (A d e f : Nat) (hd : d<2) (he : e<2) (hf : f<2)
    (hzero : SevenColumn.lowDigit A f=0)
    (hreverse : SevenColumn.carry A f=e)
    (houtput : 9=SevenColumn.lowDigit A d+
      SevenColumn.lowDigit (2+9*d) e) : False := by
  have hsum : A+f=10*e := by
    have hm := Nat.mod_add_div (A+f) 10
    change (A+f)%10=0 at hzero
    change (A+f)/10=e at hreverse
    omega
  have hA : A=0 ∨ A=9 ∨ A=10 := by omega
  have hd01 : d=0 ∨ d=1 := by omega
  have he01 : e=0 ∨ e=1 := by omega
  rcases hA with rfl | rfl | rfl <;>
    rcases hd01 with rfl | rfl <;> rcases he01 with rfl | rfl
  all_goals
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMul,
      Nat.reduceMod] at houtput <;> omega

theorem common_growing_seventeen_low_seventh_impossible
    (q j i : Nat → Nat) (K L M : Nat)
    (hq : Admissible K q) (hj : Admissible L j) (hi : Admissible M i)
    (hM : 8≤M) (hKL : K+1=L) (hLM : L+1=M)
    (hqmode : DecimalDigits.carry q K=1)
    (hjmode : DecimalDigits.carry j L=1)
    (hQJ : ∀ k, k<L → nextColumns q K k=j k)
    (hJI : ∀ k, k<M → nextColumns j L k=i k)
    (hpJ : wordPrefix j 6=[10,2,4,4,9,8])
    (hpI : wordPrefix i 6=[1,3,6,8,13,17])
    (hi6 : i 6=17) (hi7 : i 7≤9) : False := by
  have hM10 := seventeen_seventh_width i M hi hM hpI hi6
  have hK8 : 8≤K := by omega
  have hL9 : 9≤L := by omega
  obtain ⟨a,b,c,d,e,hframe⟩ :=
    ten_two_four_four_nine_eight_growing_source q j K L hq (by omega)
      hKL hqmode hQJ hpJ
  have hq5 : q 5=2+9*d :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hframe.source_prefix
  have hj0 : j 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) hpJ
  have hj1 : j 1=2 := congrArg (fun xs : List Nat => xs.getD 1 0) hpJ
  have hj2 : j 2=4 := congrArg (fun xs : List Nat => xs.getD 2 0) hpJ
  have hj3 : j 3=4 := congrArg (fun xs : List Nat => xs.getD 3 0) hpJ
  have hj4 : j 4=9 := congrArg (fun xs : List Nat => xs.getD 4 0) hpJ
  have hj5 : j 5=8 := congrArg (fun xs : List Nat => xs.getD 5 0) hpJ
  have hjlo6 : DecimalDigits.carry j 6=0 := by
    simp only [DecimalDigits.carry,hj0,hj1,hj2,hj3,hj4,hj5,
      Nat.reduceAdd,Nat.reduceDiv]
  have hqemit6 := (seventeenCommonAccepted% growing_emission)
    q K 6 hq (by omega) (by decide) hqmode
  change nextColumns q K 6=
    SevenColumn.lowDigit (q 6) (DecimalDigits.carry q 6)+
    SevenColumn.lowDigit (q 5) (DecimalDigits.carry q (K-6)) at hqemit6
  rw [hQJ 6 (by omega),hframe.lower_six,hq5,hframe.reverse_six] at hqemit6
  have hlow : SevenColumn.lowDigit (q 6) d≤9 := by
    unfold SevenColumn.lowDigit
    have hm := Nat.mod_lt (q 6+d) (show 0<10 by decide)
    omega
  have hlast : SevenColumn.lowDigit (2+9*d) e≤3 := by
    have hd := hframe.d_bit
    have he := hframe.e_bit
    have hd01 : d=0 ∨ d=1 := by omega
    rcases hd01 with rfl | rfl <;> unfold SevenColumn.lowDigit <;> omega
  have hjbound : j 6≤12 := by omega
  have hjr6 := DecimalDigits.carry_bounded j L hj.2.2.1 (L-6) (Nat.sub_le L 6)
  have hjr7 := DecimalDigits.carry_bounded j L hj.2.2.1 (L-7) (Nat.sub_le L 7)
  have hjreverse6 := (seventeenCommonAccepted% reverse_frame)
    j L 6 hj (by omega)
  have hjreverse6' :
      SevenColumn.carry (j 6) (DecimalDigits.carry j (L-7))=
        DecimalDigits.carry j (L-6) := by
    simpa only [Nat.reduceAdd] using hjreverse6
  have hJemit6 := (seventeenCommonAccepted% growing_emission)
    j L 6 hj (by omega) (by decide) hjmode
  change nextColumns j L 6=
    SevenColumn.lowDigit (j 6) (DecimalDigits.carry j 6)+
    SevenColumn.lowDigit (j 5) (DecimalDigits.carry j (L-6)) at hJemit6
  rw [hJI 6 (by omega),hi6,hjlo6,hj5] at hJemit6
  obtain ⟨hj6,_hjr6zero,hjr7zero⟩ :=
    bounded_seventeen_source (j 6) (DecimalDigits.carry j (L-6))
      (DecimalDigits.carry j (L-7)) hjbound (by omega) (by omega)
      hJemit6 hjreverse6'
  have hjlo7 : DecimalDigits.carry j 7=0 := by
    change (j 6+DecimalDigits.carry j 6)/10=0
    rw [hj6,hjlo6]
  have hJemit7 := (seventeenCommonAccepted% growing_emission)
    j L 7 hj (by omega) (by decide) hjmode
  change nextColumns j L 7=
    SevenColumn.lowDigit (j 7) (DecimalDigits.carry j 7)+
    SevenColumn.lowDigit (j 6) (DecimalDigits.carry j (L-7)) at hJemit7
  rw [hJI 7 (by omega),hjlo7,hj6,hjr7zero] at hJemit7
  have hjzero : SevenColumn.lowDigit (j 7) 0=0 := by
    unfold SevenColumn.lowDigit at hJemit7 ⊢
    omega
  have hjreverse7 := (seventeenCommonAccepted% reverse_frame)
    j L 7 hj (by omega)
  have hjreverse7' :
      SevenColumn.carry (j 7) (DecimalDigits.carry j (L-8))=0 := by
    simpa only [Nat.reduceAdd,hjr7zero] using hjreverse7
  have hj7 : j 7=0 := by
    unfold SevenColumn.carry at hjreverse7'
    unfold SevenColumn.lowDigit at hjzero
    omega
  have hqemit7 := (seventeenCommonAccepted% growing_emission)
    q K 7 hq (by omega) (by decide) hqmode
  change nextColumns q K 7=
    SevenColumn.lowDigit (q 7) (DecimalDigits.carry q 7)+
    SevenColumn.lowDigit (q 6) (DecimalDigits.carry q (K-7)) at hqemit7
  rw [hQJ 7 (by omega),hj7] at hqemit7
  have hqzero : SevenColumn.lowDigit (q 6)
      (DecimalDigits.carry q (K-7))=0 := by omega
  have hqreverse6 := (seventeenCommonAccepted% reverse_frame)
    q K 6 hq (by omega)
  have hqreverse6' :
      SevenColumn.carry (q 6) (DecimalDigits.carry q (K-7))=e := by
    simpa only [Nat.reduceAdd,hframe.reverse_six] using hqreverse6
  have hqport := DecimalDigits.carry_bounded q K hq.2.2.1 (K-7) (Nat.sub_le K 7)
  rw [hj6] at hqemit6
  exact nine_then_zero_impossible (q 6) d e (DecimalDigits.carry q (K-7))
    hframe.d_bit hframe.e_bit (by omega) hqzero hqreverse6' hqemit6

theorem actual_one_three_six_eight_thirteen_seventeen_seventh_large
    (t L : Nat) (i : Nat → Nat) (hL : 8≤L)
    (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (h6 : columnSum i L 6=17) :
    10≤columnSum i L 7 := by
  by_cases hlarge : 10≤columnSum i L 7
  · exact hlarge
  · apply False.elim
    have hunique :=
      actual_one_three_six_eight_thirteen_seventeen_unique_incoming
        t L i (by omega) hi hp
    obtain ⟨j,J,_f,hj,hJ,_hjage,hJL,_hjwidth,hJI,hJmode,_hf,hJp,_hports⟩ :=
      hunique.2
    obtain ⟨q,K,hq,_hK,_hqage,hKJ,_hqwidth,hQJ,hQmode⟩ :=
      actual_ten_two_four_four_nine_eight_growing_predecessor
        (t-1) J j hJ hj hJp
    exact common_growing_seventeen_low_seventh_impossible
      (columnSum q K) (columnSum j J) (columnSum i L) K J L
      (canonical_admissible _ _ _ hq) (canonical_admissible _ _ _ hj)
      (canonical_admissible _ _ _ hi) hL hKJ hJL hQmode hJmode hQJ hJI
      hJp hp h6 (by omega)

#print axioms common_growing_seventeen_low_seventh_impossible
#print axioms actual_one_three_six_eight_thirteen_seventeen_seventh_large

end Actual196OneThreeSixEightThirteenSeventeenLowSeventhObstruction
