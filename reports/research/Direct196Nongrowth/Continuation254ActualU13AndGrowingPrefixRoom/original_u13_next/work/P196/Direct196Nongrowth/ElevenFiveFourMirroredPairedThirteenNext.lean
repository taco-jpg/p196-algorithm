import P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedThirteenReturn
import P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenFollowing

/- One E-only step after the retained U13 return. All selected-equality branches and the complete original parent are preserved. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedThirteenNext
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedThirteenReturn

def ReturnedThirteenNextRows (u : Nat → Nat) (L s : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (u s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9 ∧ carry u (L-(s+1))=1 ∧ carry T (L-(s+1))=0 ∧ carry R (L-(s+1))=0 ∧ carry u (s+1)=0 ∧ carry T (s+1)=1 ∧ carry R (s+1)=1) ∨
  (u s=10 ∧ T s=1 ∧ R s=4 ∧ Q s=9 ∧ carry u (L-(s+1))=1 ∧ carry T (L-(s+1))=1 ∧ carry R (L-(s+1))=0 ∧ carry u (s+1)=1 ∧ carry T (s+1)=0 ∧ carry R (s+1)=0) ∨
  (u s=10 ∧ T s=1 ∧ R s=4 ∧ Q s=10 ∧ carry u (L-(s+1))=1 ∧ carry T (L-(s+1))=1 ∧ carry R (L-(s+1))=1 ∧ carry u (s+1)=1 ∧ carry T (s+1)=0 ∧ carry R (s+1)=0) ∨
  (u s=11 ∧ T s=2 ∧ R s=5 ∧ Q s=11 ∧ carry u (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧ carry R (L-(s+1))=0 ∧ carry u (s+1)=1 ∧ carry T (s+1)=0 ∧ carry R (s+1)=0) ∨
  (u s=11 ∧ T s=2 ∧ R s=6 ∧ Q s=14 ∧ carry u (L-(s+1))=0 ∧ carry T (L-(s+1))=1 ∧ carry R (L-(s+1))=1 ∧ carry u (s+1)=1 ∧ carry T (s+1)=0 ∧ carry R (s+1)=0)

def PairedThirteenNextProfile
    (e u : Nat → Nat) (E L p selected : Nat) : Prop :=
  PairedThirteenReturnProfile e u E L p selected ∧
  (
    p+1<selected →
      let q := p+1
      let r := q+1
      let s := r+1
      let Q := nextColumns (nextColumns (nextColumns u L) L) L
      r<selected ∧ s<E ∧ s≤selected ∧ selected-s<selected-p ∧
      9≤u s ∧ u s≤11 ∧ ReturnedThirteenNextRows u L s ∧
      ((s<selected ∧ Q s=9 ∧ (u s=9 ∨ u s=10)) ∨
       (s=selected ∧ ((u s=10 ∧ Q s=10) ∨
         (u s=11 ∧ (Q s=11 ∨ Q s=14)))))
  )

private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega

private theorem one_cut_lower (v b : Nat)
    (hb : b≤1) (hCut : 1=(v+b)/10) : 9≤v := by
  omega

private theorem u_growth_upper (u out previous oldBack back : Nat)
    (hOut : out≤9) (hBack : back≤1)
    (hGrowth : u+10*oldBack=out+previous+back)
    (hPrevious : (previous=1 ∧ oldBack=0) ∨
      (previous=10 ∧ oldBack=1)) : u≤11 := by
  rcases hPrevious with ⟨hP,hB⟩ | ⟨hP,hB⟩ <;> omega

theorem physical_paired_thirteen_next
    (e u : Nat → Nat) (E L p selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hp0 : 0<p) (hRoom : p+2<E) (hOne : u 1=7)
    (hPrevious : e (p-1)=8+9*carry e (E-(p-1)))
    (hLow : carry e p=carry e (E-(p-1)))
    (hThirteen : u p=13)
    (hUL : carry u (p+1)=1) (hUB : carry u (L-(p+1))=0)
    (hTL : carry (nextColumns u L) (p+1)=0)
    (hTB : carry (nextColumns u L) (L-(p+1))=1)
    (hRL : carry (nextColumns (nextColumns u L) L) (p+1)=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(p+1))=1)
    (hBefore : p<selected)
    (hExit : nextColumns (nextColumns (nextColumns u L) L) L selected=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=14)
    (hRun : ∀ j, p<j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    PairedThirteenNextProfile e u E L p selected := by
  have hParent :=
    P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedThirteenReturn.physical_paired_thirteen_return
      e u E L p selected he hu hEL heg heu hU0 hT0 hR0 hp0 hRoom hOne
      hPrevious hLow hThirteen hUL hUB hTL hTB hRL hRB hBefore hExit hRun
  unfold PairedThirteenNextProfile
  refine ⟨hParent,?_⟩
  intro hQStrict
  let q := p+1
  let r := q+1
  let s := r+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  change r<selected ∧ s<E ∧ s≤selected ∧ selected-s<selected-p ∧
    9≤u s ∧ u s≤11 ∧ ReturnedThirteenNextRows u L s ∧
    ((s<selected ∧ Q s=9 ∧ (u s=9 ∨ u s=10)) ∨
     (s=selected ∧ ((u s=10 ∧ Q s=10) ∨
       (u s=11 ∧ (Q s=11 ∨ Q s=14)))))
  have hQStrictAt : q<selected := hQStrict
  rcases hParent.2.2.2.2 with hEqual | hStrict
  · have hSame : q=selected := hEqual.1
    omega
  · obtain ⟨_hQBefore,hRBefore,hSRoom,_hOldRank,_hSeed,
      _hEQ,_hELR,_hEQCases,hFour⟩ := hStrict
    have hrBefore : r<selected := hRBefore
    have hsE : s<E := hSRoom
    have hsL : s<L := by omega
    have hs0 : 0<s := Nat.zero_lt_succ r
    have hsPrevious : s-1=r := Nat.add_sub_cancel r 1
    have hsOrder : s≤selected := Nat.succ_le_of_lt hrBefore
    have hpS : p<s := by
      dsimp [q,r,s]
      omega
    have hRank : selected-s<selected-p := by omega
    obtain ⟨_hUR,_hTR,_hRR,_hQR,hUBS,hTBS,hRBS,
      hULS,hTLS,hRLS,_hER,_hELNext,hERCases⟩ := hFour
    have hUB : carry u (L-s)=1 := hUBS
    have hTB : carry T (L-s)=0 := hTBS
    have hRB : carry R (L-s)=0 := hRBS
    have hULowS : carry u s=0 := hULS
    have hTLowS : carry T s=1 := hTLS
    have hRLowS : carry R s=1 := hRLS
    have hEtaBound : carry u (L-(s+1))≤1 :=
      carry_bounded u L hu.2.2.1 (L-(s+1)) (Nat.sub_le _ _)
    have hUBack := back_equation u L s hu hsL
    rw [hUB] at hUBack
    have hLower : 9≤u s :=
      one_cut_lower (u s) (carry u (L-(s+1))) hEtaBound hUBack
    have hES := growth_identity e E s he heg hs0 hsE
    rw [hsPrevious,heu s hsL] at hES
    have hEOut : output e s≤9 := output_bounded e s
    have hEBackBound : carry e (E-s)≤1 :=
      carry_bounded e E he.2.2.1 (E-s) (Nat.sub_le _ _)
    have hOldE : (e r=1 ∧ carry e (E-r)=0) ∨
        (e r=10 ∧ carry e (E-r)=1) := by
      rcases hERCases with hOneAt | hTenAt
      · exact Or.inl ⟨hOneAt.1,hOneAt.2.1⟩
      · exact Or.inr ⟨hTenAt.1,hTenAt.2.1⟩
    have hUpper : u s≤11 :=
      u_growth_upper (u s) (output e s) (e r)
        (carry e (E-r)) (carry e (E-s)) hEOut hEBackBound hES hOldE
    have hCover : Q s=9 ∨ Q s=10 ∨ Q s=11 ∨ Q s=14 := by
      by_cases hAtSelected : s=selected
      · have hAt : Q s=10 ∨ Q s=11 ∨ Q s=14 := by
          rw [hAtSelected]
          exact hExit
        exact Or.inr hAt
      · have hsStrict : s<selected := by omega
        exact Or.inl (hRun s hpS hsStrict)
    have hRows : ReturnedThirteenNextRows u L s :=
      P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenFollowing.physical_low_zero_one_one_back_one_zero_zero
        u L s hu hsL hU0 hT0 hR0
        hULowS hUB hTLowS hTB hRLowS hRB hLower hUpper hCover
    have hUQ :
        (u s=9 ∧ Q s=9) ∨
        (u s=10 ∧ Q s=9) ∨
        (u s=10 ∧ Q s=10) ∨
        (u s=11 ∧ Q s=11) ∨
        (u s=11 ∧ Q s=14) := by
      rcases hRows with hRow | hRow | hRow | hRow | hRow
      · exact Or.inl ⟨hRow.1,hRow.2.2.2.1⟩
      · exact Or.inr (Or.inl ⟨hRow.1,hRow.2.2.2.1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hRow.1,hRow.2.2.2.1⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hRow.1,hRow.2.2.2.1⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hRow.1,hRow.2.2.2.1⟩)))
    refine ⟨hrBefore,hsE,hsOrder,hRank,hLower,hUpper,hRows,?_⟩
    by_cases hAtSelected : s=selected
    · have hExitAt : Q s=10 ∨ Q s=11 ∨ Q s=14 := by
        rw [hAtSelected]
        exact hExit
      have hNotNine : Q s≠9 := by
        intro hNine
        rcases hExitAt with hTen | hEleven | hFourteen
        · have hWrong : (9 : Nat)=10 := hNine.symm.trans hTen
          cases hWrong
        · have hWrong : (9 : Nat)=11 := hNine.symm.trans hEleven
          cases hWrong
        · have hWrong : (9 : Nat)=14 := hNine.symm.trans hFourteen
          cases hWrong
      refine Or.inr ⟨hAtSelected,?_⟩
      rcases hUQ with hRow | hRow | hRow | hRow | hRow
      · exact False.elim (hNotNine hRow.2)
      · exact False.elim (hNotNine hRow.2)
      · exact Or.inl hRow
      · exact Or.inr ⟨hRow.1,Or.inl hRow.2⟩
      · exact Or.inr ⟨hRow.1,Or.inr hRow.2⟩
    · have hsStrict : s<selected := by omega
      have hNine : Q s=9 := hRun s hpS hsStrict
      refine Or.inl ⟨hsStrict,hNine,?_⟩
      rcases hUQ with hRow | hRow | hRow | hRow | hRow
      · exact Or.inl hRow.1
      · exact Or.inr hRow.1
      · have hWrong : (9 : Nat)=10 := hNine.symm.trans hRow.2
        cases hWrong
      · have hWrong : (9 : Nat)=11 := hNine.symm.trans hRow.2
        cases hWrong
      · have hWrong : (9 : Nat)=14 := hNine.symm.trans hRow.2
        cases hWrong

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedThirteenNext.physical_paired_thirteen_next
end P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedThirteenNext
