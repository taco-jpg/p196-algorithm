import Lean
import P196.CapActualFifteenEightFourteenAncestorModes
import P196.Actual196SevenNineTenCorrelatedFifthObstruction

/-!
A connected obstruction for the source-nine alternative of the selected
upper source bit. Every reduction uses the SAME genuine earlier canonical
word. The source-fourteen alternative and both original final bits remain.
Accepted inverse cells, zero-reverse balances and growing balances are
reused without independent scalar credit.
-/
namespace CapActualEightNineSixteenSeventeenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open CapActualSixFourteenThirteenFifthIncomingModes
open CapActualFifteenEightFourteenAncestorModes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "capEightNineAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SevenNineTenCorrelatedFifthObstruction
    (`Actual196TwoFourteenOuterOneZero ++ n.getId)))

private theorem growing_two_two_nine_four_impossible
    (s : List Nat) (h : OverflowTail [2,9,4] s 11 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,_s2,_hs1,hB,hq,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,r,_s3,_hs2,_hC,hr,hy2,he2,_tail2⟩ := overflow_uncons tail1
  have hprev : SevenColumn.lowDigit 11 p=1+p := by
    change (11+p)%10=1+p
    omega
  have hres : 1=SevenColumn.lowDigit A 1+p := by omega
  obtain ⟨hAshape,hAlower⟩ :=
    (capFifteenAncestor% zero_residue_source) A p q hA hp hq hy1 hres
  have hAr : SevenColumn.carry (9*p) q=p := by
    simpa only [hAshape] using hy1
  have hemB : 9=SevenColumn.lowDigit B p+SevenColumn.lowDigit (9*p) q := by
    have hem := he1
    rw [hAlower,hAshape] at hem
    exact hem
  have hBshape : B=9+9*q := by
    have hpcases : p=0 ∨ p=1 := by omega
    have hqcases : q=0 ∨ q=1 := by omega
    have hrcases : r=0 ∨ r=1 := by omega
    rcases hpcases with rfl | rfl <;>
      rcases hqcases with rfl | rfl <;>
      rcases hrcases with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.reduceMul,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
        at hAr hemB hy2 ⊢ <;> omega
  have hBlower : SevenColumn.carry B p=q := by
    rw [hBshape]
    have hpcases : p=0 ∨ p=1 := by omega
    have hqcases : q=0 ∨ q=1 := by omega
    rcases hpcases with rfl | rfl <;>
      rcases hqcases with rfl | rfl <;>
      simp only [SevenColumn.carry,Nat.reduceMul,Nat.reduceAdd,
        Nat.reduceDiv,Nat.add_zero] at hAr ⊢ <;> omega
  have hBr : SevenColumn.carry (9+9*q) r=q := by
    simpa only [hBshape] using hy2
  have hemC : 4=SevenColumn.lowDigit C q+
      SevenColumn.lowDigit (9+9*q) r := by
    have hem := he2
    rw [hAlower,hBlower,hBshape] at hem
    exact hem
  have hbound := growing_output_bounds 9 q 4 C r hq hr hBr hemC
  omega

private theorem actual_one_one_four_twelve_small_impossible
    (t L W : Nat) (d : Nat → Nat) (hL : 6≤L) (hW : W≤1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,1,4,12,W]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := ((capSixFourteenAccepted% image_five)
    q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hno := nongrowing_prefix q K 5 [1,1,4,12,W] ha (by omega) ho hip
    obtain ⟨A,z,_s,hs,hA,hz,hy,hev,_tail⟩ := nongrowing_uncons hno
    have h0 : A=0 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
      simpa using nongrowing_inverse_unique 1 A 0 0 z
        (by decide) (by decide) (by decide) hA (by decide) hz hy hev
    have hq0 : q 0=A := congrArg (fun xs : List Nat => xs.getD 0 0) hs
    have hpos := ha.2.1
    omega
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    obtain ⟨_h0,htail⟩ := (capSixFourteenAccepted% growing_five_frame)
      1 1 4 12 W (by decide) (by decide) q K ha (by omega) ho1 hip
    obtain ⟨A,p,_s1,_hs0,hA,hp,_hy0,he0,tail0⟩ := overflow_uncons htail
    obtain ⟨B,r,_s2,_hs1,hB,hr,hy1,he1,tail1⟩ := overflow_uncons tail0
    obtain ⟨C,s,_s3,_hs2,hC,hs,hy2,he2,tail2⟩ := overflow_uncons tail1
    obtain ⟨D,z,_s4,_hs3,_hD,hz,hy3,he3,_tail3⟩ := overflow_uncons tail2
    have hten : SevenColumn.lowDigit 10 p=p := by
      change (10+p)%10=p
      omega
    have hres : 1=SevenColumn.lowDigit A 1+p := by
      simpa only [Nat.reduceAdd,hten] using he0
    obtain ⟨hAshape,hAlower⟩ :=
      (capFifteenAncestor% zero_residue_source) A p r hA hp hr hy1 hres
    have hrA : SevenColumn.carry (0+9*p) r=p := by
      simpa only [hAshape,Nat.zero_add] using hy1
    have hemB : 0+4=SevenColumn.lowDigit B p+
        SevenColumn.lowDigit (0+9*p) r := by
      have hem := he1
      rw [hAlower,hAshape] at hem
      simpa only [Nat.zero_add] using hem
    obtain ⟨hBshape,hBlower⟩ := growing_source_balance
      0 4 p B r s (by decide) (by decide) hp hB hr hs hrA hemB hy2
    have hrB : SevenColumn.carry (4+9*r) s=r := by
      simpa only [hBshape] using hy2
    have hemC : 4+8=SevenColumn.lowDigit C r+
        SevenColumn.lowDigit (4+9*r) s := by
      have hem := he2
      rw [hAlower,hBlower,hBshape] at hem
      exact hem
    obtain ⟨hCshape,hClower⟩ := growing_source_balance
      4 8 r C s z (by decide) (by decide) hr hC hs hz hrB hemC hy3
    have hrC : SevenColumn.carry (8+9*s) z=s := by
      simpa only [hCshape] using hy3
    have hemD : W=SevenColumn.lowDigit D s+
        SevenColumn.lowDigit (8+9*s) z := by
      have hem := he3
      rw [hAlower,hBlower,hClower,hCshape] at hem
      exact hem
    have hbound := growing_output_bounds 8 s W D z hs hz hrC hemD
    omega


private theorem actual_two_two_nine_four_small_impossible
    (t L D : Nat) (d : Nat → Nat) (hL : 6≤L) (hD : D≤4)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[2,2,9,4,D]) : False := by
  have hmode : ∀ q K, Admissible K q → 5≤K →
      wordPrefix (nextColumns q K) 5=[2,2,9,4,D] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    by_cases ho : DecimalDigits.carry q K=0
    · exact ho
    · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      have ho1 : DecimalDigits.carry q K=1 := by omega
      have hip4 := congrArg (fun xs : List Nat => xs.take 4) hip
      change wordPrefix (nextColumns q K) 4=[2,2,9,4] at hip4
      obtain ⟨_h0,htail⟩ := growing_four_frame
        2 2 9 4 (by decide) (by decide) q K ha (by omega) ho1 hip4
      exact False.elim (growing_two_two_nine_four_impossible _ htail)
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (capSixFourteenAccepted% actual_nongrowing_five_relation)
      t L 2 2 9 4 D d hL hd hp hmode
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=1 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 2 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=1 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 2 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,hs2,_hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hClower⟩ := (capFifteenAncestor% zero_reverse_cell) 9 C z2 hy2 he2
  have hC4 : C=4 := by omega
  have hz21 : z2=1 := by omega
  rw [hClower,hz21] at tail2
  obtain ⟨A3,z3,_s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=12 ∧ z3=0 ∧ SevenColumn.carry A3 0=1 := by
    simpa using nongrowing_inverse_unique 4 A3 0 1 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨W,z4,s5,hs4,_hW,_hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have hsmall : W+z4<10 := by
    have hy := hy4
    unfold SevenColumn.carry at hy
    omega
  have hW1 : W≤1 := by
    by_cases hW9 : W=9
    · have hz40 : z4=0 := by omega
      have hem := he4
      rw [hW9,hz40] at hem
      change D=9 at hem
      omega
    · have hW8 : W≤8 := by omega
      have hm1 : (W+1)%10=W+1 := Nat.mod_eq_of_lt (by omega)
      have hmz : (W+z4)%10=W+z4 := Nat.mod_eq_of_lt hsmall
      have hem := he4
      change D=(W+1)%10+(W+z4)%10 at hem
      rw [hm1,hmz] at hem
      omega
  have hs5 : s5=[] := by cases tail4 <;> rfl
  have hsource : wordPrefix (columnSum e K) 5=[1,1,4,12,W] := by
    rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,h1.1,hC4,h3.1]
    all_goals rfl
  exact actual_one_one_four_twelve_small_impossible (t-1) K W e
    (by omega) hW1 he hsource


private theorem actual_four_four_eighteen_eight_small_impossible
    (t L E : Nat) (d : Nat → Nat) (hL : 6≤L) (hE : E≤9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[4,4,18,8,E]) : False := by
  have hmode : ∀ q K, Admissible K q → 5≤K →
      wordPrefix (nextColumns q K) 5=[4,4,18,8,E] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    by_cases ho : DecimalDigits.carry q K=0
    · exact ho
    · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      have ho1 : DecimalDigits.carry q K=1 := by omega
      have hip3 := congrArg (fun xs : List Nat => xs.take 3) hip
      change wordPrefix (nextColumns q K) 3=[4,4,18] at hip3
      obtain ⟨_h0,htail⟩ := (capTThreeTwoAccepted% growing_three_frame)
        4 4 18 (by decide) (by decide) q K ha (by omega) ho1 hip3
      obtain ⟨A,p,_s1,_hs0,hA,hp,_hy0,he0,tail0⟩ := overflow_uncons htail
      obtain ⟨B,r,_s2,_hs1,_hB,hr,hy1,he1,_tail1⟩ := overflow_uncons tail0
      have hthirteen : SevenColumn.lowDigit 13 p=3+p := by
        change (13+p)%10=3+p
        omega
      have hres : 1=SevenColumn.lowDigit A 1+p := by
        have hem := he0
        simp only [Nat.reduceAdd,hthirteen] at hem
        omega
      obtain ⟨hAshape,hAlower⟩ :=
        (capFifteenAncestor% zero_residue_source) A p r hA hp hr hy1 hres
      have hrA : SevenColumn.carry (0+9*p) r=p := by
        simpa only [hAshape,Nat.zero_add] using hy1
      have hemB : 18=SevenColumn.lowDigit B p+
          SevenColumn.lowDigit (0+9*p) r := by
        have hem := he1
        rw [hAlower,hAshape] at hem
        simpa only [Nat.zero_add] using hem
      have hbound := growing_output_bounds 0 p 18 B r hp hr hrA hemB
      omega
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (capSixFourteenAccepted% actual_nongrowing_five_relation)
      t L 4 4 18 8 E d hL hd hp hmode
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=2 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 4 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=2 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 4 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,hs2,_hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hClower⟩ :=
    (capFifteenAncestor% zero_reverse_cell) 18 C z2 hy2 he2
  have hC9 : C=9 := by omega
  have hz20 : z2=0 := by omega
  rw [hClower,hz20] at tail2
  obtain ⟨A3,z3,_s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=4 ∧ z3=0 ∧ SevenColumn.carry A3 0=0 := by
    simpa using nongrowing_inverse_unique 8 A3 0 0 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨D,z4,s5,hs4,_hD,_hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq4,_hDlower⟩ :=
    (capFifteenAncestor% zero_reverse_cell) E D z4 hy4 he4
  have hD4 : D≤4 := by omega
  have hs5 : s5=[] := by cases tail4 <;> rfl
  have hsource : wordPrefix (columnSum e K) 5=[2,2,9,4,D] := by
    rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,h1.1,hC9,h3.1]
    all_goals rfl
  exact actual_two_two_nine_four_small_impossible (t-1) K D e
    (by omega) hD4 he hsource


theorem actual_eight_nine_sixteen_seventeen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[8,9,16,17]) : False := by
  let v := columnSum d L
  have hv : Admissible L v := canonical_admissible _ _ _ hd
  have hv0 : v 0=8 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hv1 : v 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hv2 : v 2=16 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hv3 : v 3=17 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hL6 : 6≤L := by
    by_cases hL5 : L=5
    · have href := hv.2.2.2.1 1 (by omega)
      rw [hL5] at href
      change v 1=v 3 at href
      omega
    · omega
  have hp5 : wordPrefix (columnSum d L) 5=[8,9,16,17,v 4] := by
    change [v 0,v 1,v 2,v 3,v 4]=[8,9,16,17,v 4]
    rw [hv0,hv1,hv2,hv3]
  have hmode : ∀ q K, Admissible K q → 5≤K →
      wordPrefix (nextColumns q K) 5=[8,9,16,17,v 4] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    by_cases ho : DecimalDigits.carry q K=0
    · exact ho
    · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      have ho1 : DecimalDigits.carry q K=1 := by omega
      have hip3 := congrArg (fun xs : List Nat => xs.take 3) hip
      change wordPrefix (nextColumns q K) 3=[8,9,16] at hip3
      obtain ⟨_h0,htail⟩ := (capTThreeTwoAccepted% growing_three_frame)
        8 9 16 (by decide) (by decide) q K ha (by omega) ho1 hip3
      obtain ⟨A,p,_s1,_hs0,hA,hp,hy0,he0,tail0⟩ := overflow_uncons htail
      obtain ⟨B,r,_s2,_hs1,_hB,hr,hy1,he1,_tail1⟩ := overflow_uncons tail0
      obtain ⟨hAshape,hAlower⟩ := growing_source_balance
        8 1 1 A p r (by decide) (by decide) (by decide)
          hA hp hr hy0 he0 hy1
      have hrA : SevenColumn.carry (1+9*p) r=p := by
        simpa only [hAshape] using hy1
      have hemB : 16=SevenColumn.lowDigit B p+
          SevenColumn.lowDigit (1+9*p) r := by
        have hem := he1
        rw [hAlower,hAshape] at hem
        exact hem
      have hbound := growing_output_bounds 1 p 16 B r hp hr hrA hemB
      omega
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (capSixFourteenAccepted% actual_nongrowing_five_relation)
      t L 8 9 16 17 (v 4) d hL6 hd hp5 hmode
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=4 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 8 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,_hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hBlower⟩ :=
    (capFifteenAncestor% zero_reverse_cell) 9 B z1 hy1 he1
  have hB4 : B=4 := by omega
  have hz11 : z1=1 := by omega
  rw [hBlower,hz11] at tail1
  obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=18 ∧ z2=0 ∧ SevenColumn.carry C 0=1 := by
    simpa using nongrowing_inverse_unique 16 C 0 1 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,_s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=8 ∧ z3=0 ∧ SevenColumn.carry A3 1=0 := by
    simpa using nongrowing_inverse_unique 17 A3 1 0 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨E,z4,s5,hs4,_hE,_hz4,hy4,_he4,tail4⟩ := nongrowing_uncons tail3
  have hE9 : E≤9 := by
    have hy := hy4
    unfold SevenColumn.carry at hy
    omega
  have hs5 : s5=[] := by cases tail4 <;> rfl
  have hsource : wordPrefix (columnSum e K) 5=[4,4,18,8,E] := by
    rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,hB4,h2.1,h3.1]
    all_goals rfl
  exact actual_four_four_eighteen_eight_small_impossible (t-1) K E e
    (by omega) hE9 he hsource


def SeventeenNineThirteenSourceFourteenHistory
    (t L deltaBit : Nat) (d : Nat → Nat) : Prop :=
  5≤L ∧ deltaBit<2 ∧ Canonical (orbit 196 t) d L ∧
  wordPrefix (columnSum d L) 5=[17,9,13,16,9*deltaBit] ∧
  6≤L ∧ 0<t ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ K=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    NoOverflow [17,9,13,16,9*deltaBit] (wordPrefix (columnSum e K) 5) 0 0 ∧
    ∃ E z, E<19 ∧ z<2 ∧
      wordPrefix (columnSum e K) 5=[8,14,16,7,E] ∧
      SevenColumn.carry E z=1 ∧ z=deltaBit ∧
      ((deltaBit=0 ∧ E=10) ∨ (deltaBit=1 ∧ (E=9 ∨ E=14)))

theorem actual_seventeen_nine_thirteen_source_fourteen
    (t L deltaBit : Nat) (d : Nat → Nat) (hL : 5≤L) (hdeltaBit : deltaBit<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[17,9,13,16,9*deltaBit]) :
    SeventeenNineThirteenSourceFourteenHistory t L deltaBit d := by
  let v := columnSum d L
  have hv : Admissible L v := canonical_admissible _ _ _ hd
  have hv0 : v 0=17 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hv4 : v 4=9*deltaBit := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hL6 : 6≤L := by
    by_cases hL5 : L=5
    · have href := hv.2.2.2.1 0 (by omega)
      rw [hL5] at href
      change v 0=v 4 at href
      omega
    · omega
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := ((capSixFourteenAccepted% image_five)
    q K L d (by omega) hcols).trans hp
  have hhead : nextColumns q K 0=17 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hip
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    rw [if_pos ho] at hw
    exact hw
  have hno := nongrowing_prefix q K 5 [17,9,13,16,9*deltaBit] ha (by omega) ho hip
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=8 ∧ z0=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 17 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hcases := (capEightNineAccepted% nine_zero_one_complete_sources)
    B z1 hB hz1 hy1 he1
  rcases hcases with ⟨hB9,hz11,hBlower⟩ | ⟨hB14,hz11,hBlower⟩
  · rw [hBlower,hz11] at tail1
    obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 : C=16 ∧ z2=1 ∧ SevenColumn.carry C 0=1 := by
      simpa using nongrowing_inverse_unique 13 C 0 1 z2
        (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
    rw [h2.2.2,h2.2.1] at tail2
    obtain ⟨D,z3,_s4,hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 : D=17 ∧ z3=1 ∧ SevenColumn.carry D 1=1 := by
      simpa using nongrowing_inverse_unique 16 D 1 1 z3
        (by decide) (by decide) (by decide) hD (by decide) hz3 hy3 he3
    obtain ⟨E,_z4,s5,hs4,_hE,_hz4,_hy4,_he4,tail4⟩ := nongrowing_uncons tail3
    have hs5 : s5=[] := by cases tail4 <;> rfl
    have hsource : wordPrefix q 5=[8,9,16,17,E] := by
      rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,hB9,h2.1,h3.1]
      all_goals rfl
    have hsource4 := congrArg (fun xs : List Nat => xs.take 4) hsource
    change wordPrefix (columnSum e K) 4=[8,9,16,17] at hsource4
    exact False.elim (actual_eight_nine_sixteen_seventeen_impossible
      (t-1) K e (by omega) he hsource4)
  · rw [hBlower,hz11] at tail1
    obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 : C=16 ∧ z2=0 ∧ SevenColumn.carry C 1=1 := by
      simpa using nongrowing_inverse_unique 13 C 1 1 z2
        (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
    rw [h2.2.2,h2.2.1] at tail2
    obtain ⟨D,z3,_s4,hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 : D=7 ∧ z3=1 ∧ SevenColumn.carry D 1=0 := by
      simpa using nongrowing_inverse_unique 16 D 1 0 z3
        (by decide) (by decide) (by decide) hD (by decide) hz3 hy3 he3
    rw [h3.2.2,h3.2.1] at tail3
    obtain ⟨E,z4,s5,hs4,hE,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
    have hfinal : z4=deltaBit ∧
        ((deltaBit=0 ∧ E=10) ∨ (deltaBit=1 ∧ (E=9 ∨ E=14))) := by
      have hdcases : deltaBit=0 ∨ deltaBit=1 := by omega
      rcases hdcases with hd0 | hd1
      · have hem : 0=SevenColumn.lowDigit E 0+SevenColumn.lowDigit E z4 := by
          simpa only [hd0,Nat.mul_zero] using he4
        have hz := (capFifteenAncestor% zero_output_cell)
          E 0 1 z4 (by decide) hz4 hy4 hem
        have hE10 : E=10 := by simpa using hz.1
        exact ⟨by omega,Or.inl ⟨hd0,hE10⟩⟩
      · have hem : 9=SevenColumn.lowDigit E 0+SevenColumn.lowDigit E z4 := by
          simpa only [hd1,Nat.mul_one] using he4
        have hnine := (capEightNineAccepted% nine_zero_one_complete_sources)
          E z4 hE hz4 hy4 hem
        rcases hnine with ⟨hE9,hz41,_hElower⟩ | ⟨hE14,hz41,_hElower⟩
        · exact ⟨by omega,Or.inr ⟨hd1,Or.inl hE9⟩⟩
        · exact ⟨by omega,Or.inr ⟨hd1,Or.inr hE14⟩⟩
    have hs5 : s5=[] := by cases tail4 <;> rfl
    have hsource : wordPrefix q 5=[8,14,16,7,E] := by
      rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,hB14,h2.1,h3.1]
      all_goals rfl
    exact ⟨hL,hdeltaBit,hd,hp,hL6,ht,e,K,he,by omega,hKL,hw,hcols,ho,
      hno,E,z4,hE,hz4,hsource,hy4,hfinal.1,hfinal.2⟩

end CapActualEightNineSixteenSeventeenObstruction

#print axioms CapActualEightNineSixteenSeventeenObstruction.actual_eight_nine_sixteen_seventeen_impossible
#print axioms CapActualEightNineSixteenSeventeenObstruction.actual_seventeen_nine_thirteen_source_fourteen
