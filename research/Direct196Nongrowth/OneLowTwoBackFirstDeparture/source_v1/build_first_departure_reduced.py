from pathlib import Path
import re,json,hashlib
R=Path('/workspace/scratch/ab208c869d0b');D=R/'research_cache/first_departure_reduced';D.mkdir(exist_ok=True)
nine=(R/'research_cache/one_low_two_back_nine_corridor/OneLowTwoBackNineCorridor.lean').read_text()
helpers='\n\n'.join(re.search(r'private theorem '+n+r'\b.*?(?=\nprivate theorem|\ntheorem|\nend )',nine,re.S).group(0).rstrip() for n in ['back_equation','growth_identity'])
header='''import P196.Direct196Nongrowth.OneLowTwoBackNineCorridor
import P196.Direct196Nongrowth.OneLowTwoBackEightDeparture
import P196.Direct196Nongrowth.OneLowTwoBackOddDeparture

/-! The first strict departure keeps the same selected column and histories.
No unconditional entry or whole-orbit conclusion is asserted. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackFirstDeparture
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackNineCorridor
open P196.Direct196Nongrowth.OneLowTwoBackEightDeparture
open P196.Direct196Nongrowth.OneLowTwoBackOddDeparture
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
'''
point='''
theorem physical_matched_one_no_eight
    (e u : Nat → Nat) (E L i : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hRoom : i+1<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hFrame : Frame e u E L i 1)
    (hNine : nextColumns (nextColumns (nextColumns u L) L) L i=9)
    (hNextCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q (i+1)=9 ∨ Q (i+1)=10 ∨ Q (i+1)=11 ∨ Q (i+1)=14) :
    u i≠8 := by
  intro hEight
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  rcases hFrame with ⟨hPrevious,hLow,hUL,hUB,hTL,hTB,hRL,hRB⟩
  have hi : i<E := by omega
  have hiL : i<L := by omega
  obtain ⟨hRows,hOutU,hOutT,hOutR⟩ := actual_boundary_rows u L i hu hiL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB (Or.inl hNine)
  have hCurrent : T i=17 ∧ R i=14 ∧
      carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧
      carry R (L-(i+1))=1 := by
    rcases hRows with h | h | h | h | h | h | h
    · omega
    · omega
    · exact ⟨h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
    · omega
    · omega
    · omega
    · omega
  obtain ⟨hT,hR,hNextUB,hNextTB,hNextRB⟩ := hCurrent
  have hNextUL : carry u (i+1)=0 := calc
    carry u (i+1)=(u i+1)/10 := hOutU
    _=0 := by rw [hEight]
  have hNextTL : carry T (i+1)=1 := calc
    carry T (i+1)=T i/10 := hOutT
    _=1 := by rw [hT]
  have hNextRL : carry R (i+1)=1 := calc
    carry R (i+1)=R i/10 := hOutR
    _=1 := by rw [hR]
  have hNext := actual_low_zero_one_one_back_zero_zero_one u L (i+1) hu
    (by omega) hU0 hT0 hR0 hNextUL hNextUB hNextTL hNextTB
    hNextRL hNextRB hNextCover
  have hThree : u (i+1)=3 := hNext.2.1
  have hGrowth := growth_identity e E i he heg hi0 hi
  rw [heu i hiL,hEight,hPrevious] at hGrowth
  have hColumn := column_equation e i
  rw [hLow] at hColumn
  have hBalance : e i+carry e (E-i)=7+10*carry e (i+1) := by omega
  have hBack := back_equation e E i he hi
  have hDelta := carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  have hB := carry_bounded e E he.2.2.1 (E-i) (Nat.sub_le _ _)
  have hL := carry_bounded e E he.2.2.1 (i+1) (by omega)
  have hAncestor : e i=7+9*carry e (E-i) := by
    have hCases : carry e (i+1)=0 ∨ carry e (i+1)=1 := by omega
    rcases hCases with hZero | hOne <;> omega
  have hFollowing := growth_identity e E (i+1) he heg (by omega) hRoom
  have hIndex : i+1-1=i := by omega
  rw [heu (i+1) (by omega),hThree,hIndex,hAncestor] at hFollowing
  omega
'''
orig=re.search(r'theorem first_non_nine_same_selected\b(.*?) := by',nine,re.S).group(1)
args=orig[:orig.index(' :\n    let T')]
result=orig[orig.index(' :\n    let T'):]
result=result.replace('carry R (L-(j+1)))','carry R (L-(j+1))) ∧\n      ((j<selected ∧ b=8 ∧ u j=8) ∨\n       (j<selected ∧ b=1 ∧ u j=4) ∨\n       (j=selected ∧ u j=8))')
composed='\ntheorem first_non_nine_reduced'+args+result+''' := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  obtain ⟨j,b,hStartJ,hJSelected,hB,hF,hNot,hPrefix,hValues,
      hEightBase,hSelectedEight,hStrict,hRows⟩ :=
    first_non_nine_same_selected e u E L start selected he hu hEL heg heu
      hStart0 hStartSelected hSelectedRoom hU0 hT0 hR0 hFrame hBefore hSelected
  have hReduced :
      (j<selected ∧ b=8 ∧ u j=8) ∨
      (j<selected ∧ b=1 ∧ u j=4) ∨
      (j=selected ∧ u j=8) := by
    by_cases hEq : j=selected
    · exact Or.inr (Or.inr ⟨hEq,hSelectedEight hEq⟩)
    · have hLess : j<selected := by omega
      rcases hB with hOne | hEight
      · have hOneFrame : Frame e u E L j 1 := by simpa only [hOne] using hF
        have hNextCover : Q (j+1)=9 ∨ Q (j+1)=10 ∨
            Q (j+1)=11 ∨ Q (j+1)=14 := by
          by_cases hAt : j+1=selected
          · exact Or.inr (by simpa only [hAt] using hSelected)
          · exact Or.inl (hBefore (j+1) (by omega) (by omega))
        have hNoEight := physical_matched_one_no_eight e u E L j he hu hEL heg heu
          (by omega) (by omega) hU0 hT0 hR0 hOneFrame (hStrict hLess) hNextCover
        rcases hOneFrame with ⟨hPrevious,hLow,hUL,hUB,hTL,hTB,hRL,hRB⟩
        have hNoSix := physical_matched_one_no_six e u E L j he hu hEL heg heu
          (by omega) (by omega) hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
          hPrevious hLow (hStrict hLess)
        have hFour : u j=4 := by omega
        exact Or.inr (Or.inl ⟨hLess,hOne,hFour⟩)
      · exact Or.inl ⟨hLess,hEight,hEightBase hEight⟩
  exact ⟨j,b,hStartJ,hJSelected,hB,hF,hNot,hPrefix,hValues,hEightBase,
    hSelectedEight,hStrict,hRows,hReduced⟩
'''
source=header+'\n'+helpers+'\n'+point+'\n'+composed+'\nend P196.Direct196Nongrowth.OneLowTwoBackFirstDeparture\n'
(D/'OneLowTwoBackFirstDeparture.lean').write_text(source)
print(json.dumps({'source_path':str(D/'OneLowTwoBackFirstDeparture.lean'),'bytes':len(source.encode()),'copied_private_helpers':['back_equation','growth_identity'],'new_public_endpoints':2,'status':'SOURCE_ONLY_UNCOMPILED','native':0}))
