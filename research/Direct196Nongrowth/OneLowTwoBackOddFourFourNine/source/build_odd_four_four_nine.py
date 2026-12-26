from pathlib import Path
import json,hashlib
R=Path('/workspace/scratch/ab208c869d0b');O=R/'research_cache/odd_four_four_nine';O.mkdir(exist_ok=True)
odd=(R/'research_cache/one_low_two_back_odd_departure/OneLowTwoBackOddDeparture.lean.txt').read_text()
first=(R/'research_cache/first_departure_reduced/OneLowTwoBackFirstDeparture.lean').read_text()
oldpoint=(R/'research_cache/u3_four_nine_r1/PublicPoint.lean.inc').read_text()
point=oldpoint.replace('actual_low_zero_zero_one_back_one_one_zero','actual_low_zero_zero_zero_back_one_one_one').replace('(hRLow : carry (nextColumns (nextColumns u L) L) i = 1)','(hRLow : carry (nextColumns (nextColumns u L) L) i = 0)').replace('(hRBack : carry (nextColumns (nextColumns u L) L) (L-i) = 0)','(hRBack : carry (nextColumns (nextColumns u L) L) (L-i) = 1)').replace('carry R (L-(i+1))=0','carry R (L-(i+1))=1').replace('carry R (i+1)=1','carry R (i+1)=0').replace('have hRL : carry R i = 1','have hRL : carry R i = 0').replace('have hRB : carry R (L-i) = 0','have hRB : carry R (L-i) = 1').replace('change 0 = (R i+phi)/10','change 1 = (R i+phi)/10').replace('hPhiZero','hPhiOne').replace('have hPhiOne : phi=0','have hPhiOne : phi=1').replace('change (R i+carry R i)/10=1','change (R i+carry R i)/10=0')
helpers=first[first.index('private theorem back_equation'):first.index('theorem physical_matched_one_no_eight')]
definitions='''def OddFourFourNineProgress (e u : Nat → Nat) (E L i selected : Nat) : Prop :=
  let j := i+1
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  j<selected ∧ k<selected ∧ k<E ∧ selected-k<selected-i ∧
  u k≤11 ∧ u k=9 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧
  carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧
  carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=0 ∧
  e j=1+9*carry e (E-j) ∧ carry e k=carry e (E-j) ∧
  e k=8+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k)

'''
start=odd.index('theorem selected_matched_one_four_following');end=odd.index(' := by',start)
header=odd[start:end];split=header.index(' :\n    let j')
args=header[:split].replace('theorem selected_matched_one_four_following','theorem selected_odd_four_four_nine').replace('(hSelectedRoom : selected<L)','(hSelectedRoom : selected<E)')
parent=header[split+3:]
selected=args+' :\n  ('+parent.strip()+') ∧\n  (u (i+1)=4 → OddFourFourNineProgress e u E L i selected) := by\n'+'''
  let j := i+1
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hSelectedL : selected<L := by omega
  have hParent := selected_matched_one_four_following e u E L i selected
    he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
    hPrevious hELow hFour hBefore hSelectedL hPrefix hExit
  refine ⟨hParent,?_⟩
  intro hFourJ
  obtain ⟨hECurrent,hLowCurrent,hJE,hRows,hEJ,hEJLow,hOutU,hOutT,hOutR⟩ := hParent.2.1
  have hFields : T j=9 ∧ R j=9 ∧ Q j=9 ∧
      carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=1 := by
    rcases hRows with h | h | h | h | h | h <;> omega
  obtain ⟨hTNineJ,hRNineJ,hQNineJ,hUBK,hTBK,hRBK⟩ := hFields
  have hJLe : j≤selected := by dsimp [j]; omega
  have hJStrict : j<selected := by
    by_cases hEq : j=selected
    · have hAt : Q selected=9 := by simpa only [hEq] using hQNineJ
      rcases hExit with h | h | h <;> omega
    · omega
  have hKLe : k≤selected := by dsimp [k]; omega
  have hKE : k<E := Nat.lt_of_le_of_lt hKLe hSelectedRoom
  have hKL : k<L := by omega
  have hULK : carry u k=0 := calc
    carry u k=u j/10 := hOutU
    _=0 := by rw [hFourJ]
  have hTLK : carry T k=0 := calc
    carry T k=T j/10 := hOutT
    _=0 := by rw [hTNineJ]
  have hRLK : carry R k=0 := calc
    carry R k=R j/10 := hOutR
    _=0 := by rw [hRNineJ]
  have hEJOne : e j=1+9*carry e (E-j) := by
    rw [hFourJ] at hEJ
    exact hEJ
  have hPred : k-1=j := by dsimp [k]; omega
  have hGrowth := growth_identity e E k he heg (by dsimp [k]; omega) hKE
  rw [heu k hKL,hPred,hEJOne] at hGrowth
  have hDigit : output e k<10 := by
    change (e k+carry e k)%10<10
    exact Nat.mod_lt _ (by decide)
  have hBeta := carry_bounded e E he.2.2.1 (E-k) (Nat.sub_le _ _)
  have hUpper : u k≤11 := by omega
  obtain ⟨hUNine,hTNine,hRNine,hQNine,hUBNext,hTBNext,hRBNext,hULNext,hTLNext,hRLNext⟩ :=
    actual_low_zero_zero_zero_back_one_one_one u L k hu hKL
      hU0 hT0 hR0 hULK hUBK hTLK hTBK hRLK hRBK hUpper
  have hKStrict : k<selected := by
    by_cases hEq : k=selected
    · have hAt : Q selected=9 := by simpa only [hEq] using hQNine
      rcases hExit with h | h | h <;> omega
    · omega
  have hRank : selected-k<selected-i := by dsimp [k,j] at *; omega
  have hColumn := column_equation e k
  have hMatched : carry e k=carry e (E-j) := hEJLow
  rw [hMatched] at hColumn
  rw [hUNine] at hGrowth
  have hBalance : e k+carry e (E-k)=8+10*carry e (k+1) := by omega
  have hBack := back_equation e E k he hKE
  have hDelta := carry_bounded e E he.2.2.1 (E-(k+1)) (Nat.sub_le _ _)
  have hLowBound := carry_bounded e E he.2.2.1 (k+1) (by omega)
  have hNext : e k=8+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k) := by
    have hCases : carry e (k+1)=0 ∨ carry e (k+1)=1 := by omega
    rcases hCases with hZero | hOne <;> constructor <;> omega
  exact ⟨hJStrict,hKStrict,hKE,hRank,hUpper,hUNine,hTNine,hRNine,hQNine,
    hUBNext,hTBNext,hRBNext,hULNext,hTLNext,hRLNext,hEJOne,hMatched,hNext.1,hNext.2⟩
'''
source='''import P196.Direct196Nongrowth.OneLowTwoBackOddDeparture

/-! The strict odd U4/U4 branch reaches an actual all-nine column before the SAME selected exit.
The selected<E caller is explicit. No permanent nine corridor or global entry is asserted. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackOddDeparture
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

'''+definitions+helpers+point+selected+'\nend P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine\n'
(O/'OneLowTwoBackOddFourFourNine.lean').write_text(source)
(O/'PROVENANCE.json').write_text(json.dumps(dict(status='UNCOMPILED_SOURCE',parent_source='ebbb2314495a53296b8bade9416fe895653bec9b',point_template='aa46da163677acd387eb8855e5f1079f33edc6df',point_change='R low1/back0 to low0/back1; phi0 to1; outgoing R1 to0',private_helpers='Literal back_equation and growth_identity reused from FirstDeparture; not recredited',callers='Selected wrapper keeps parent29 callers except selected<L explicitly strengthened to selected<E, available in FirstDeparture context',global_entry=False),indent=2)+'\n')
print(json.dumps(dict(path=str(O/'OneLowTwoBackOddFourFourNine.lean'),bytes=len(source.encode()),sha256=hashlib.sha256(source.encode()).hexdigest())))
