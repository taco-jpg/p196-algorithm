import P196.Direct196Overflow.COneAOneG47PairedHistory

/-!
SOURCE_ONLY_UNCOMPILED.
The original supplied G/H/J and R/P/current history remains the first
conjunct. This module refines its ninth-coordinate alternatives using
the original reflected carry recurrences and exact growing/flat emissions.
The six alternatives retain Hfar10 and Gfar9 jointly. No inverse, pruning,
orbit scan, new actual witness or extra width/clock premise is introduced.
This necessary local restriction does not exclude the G47 branch.
-/
namespace Direct196Overflow.COneAOneG47NextColumn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneOnePairedNine
open Direct196Overflow.COneAOneG47PairedHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseG47NextLift[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.EighthBoundaryLift
  let space := `Direct196Overflow.EighthBoundaryLift
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

def NextColumnCases (j h g r b k : Nat) : Prop :=
  (j=10 ∧ h=0 ∧ g=1 ∧ r=3 ∧ b=0 ∧ k=0) ∨
  (j=10 ∧ h=0 ∧ g=2 ∧ r=4 ∧ b=1 ∧ k=0) ∨
  (j=13 ∧ h=3 ∧ g=7 ∧ r=9 ∧ b=0 ∧ k=0) ∨
  (j=14 ∧ h=4 ∧ g=10 ∧ r=3 ∧ b=1 ∧ k=1) ∨
  (j=15 ∧ h=5 ∧ g=11 ∧ r=4 ∧ b=0 ∧ k=1) ∨
  (j=17 ∧ h=7 ∧ g=16 ∧ r=9 ∧ b=1 ∧ k=1)

private theorem next_column_cases_nat
    (j h g r c b k l : Nat)
    (jBound : j≤18) (gBound : g≤18)
    (cBit : c≤1) (bBit : b≤1) (kBit : k≤1) (lBit : l≤1)
    (reverseJ : 1=(j+c)/10)
    (emittedH : h=j%10)
    (reverseH : (h+b)/10=0)
    (emittedG : g=(h+1)%10+(h+b)%10)
    (reverseG : k=(g+l)/10)
    (emittedR : r=g%10+(2+k)%10)
    (alternatives : r=3 ∨ r=4 ∨ r=9) :
    NextColumnCases j h g r b k := by
  have hBound : h≤9 := by omega
  by_cases last : h=9
  · have zero : b=0 := by omega
    rw [last,zero] at emittedG
    have gNine : g=9 := by omega
    rw [gNine] at emittedR
    rcases alternatives with three | four | nine <;> omega
  · have hSmall : h≤8 := by omega
    have exactG : g=2*h+1+b := by omega
    have exactJ : j=h+10 := by omega
    have choices : k=0 ∨ k=1 := by omega
    unfold NextColumnCases
    rcases choices with zero | one
    · have gSmall : g≤9 := by omega
      have out : r=g+2 := by omega
      rcases alternatives with three | four | nine
      · exact Or.inl ⟨by omega,by omega,by omega,three,by omega,zero⟩
      · exact Or.inr (Or.inl ⟨by omega,by omega,by omega,four,by omega,zero⟩)
      · exact Or.inr (Or.inr (Or.inl
          ⟨by omega,by omega,by omega,nine,by omega,zero⟩))
    · have gLarge : 10≤g := by
        by_cases large : 10≤g
        · exact large
        · have gNine : g=9 := by omega
          rw [gNine,one] at emittedR
          rcases alternatives with three | four | nine <;> omega
      have out : r+7=g := by omega
      rcases alternatives with three | four | nine
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by omega,by omega,by omega,three,by omega,one⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by omega,by omega,by omega,four,by omega,one⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨by omega,by omega,by omega,nine,by omega,one⟩))))

theorem actual_g47_next_cases
    (t n H J : Nat) (d h j r p current : Nat → Nat)
    (canG : Canonical (orbit 196 t) d n)
    (canH : Canonical (orbit 196 (t-1)) h H)
    (canJ : Canonical (orbit 196 (t-2)) j J)
    (headG : wordPrefix (columnSum d n) 7=[10,15,1,16,16,16,11])
    (nextH : nextWidth (columnSum h H) H=n)
    (nextJ : nextWidth (columnSum j J) J=H)
    (mapH : ∀ k,k<n → nextColumns (columnSum h H) H k=columnSum d n k)
    (mapJ : ∀ k,k<H → nextColumns (columnSum j J) J k=columnSum h H k)
    (adR : Admissible (n+1) r) (adP : Admissible (n+1) p)
    (zeroR : carry r (n+1)=0) (zeroP : carry p (n+1)=0)
    (mapG : ∀ k,k<n+1 → nextColumns (columnSum d n) n k=r k)
    (mapR : ∀ k,k<n+1 → nextColumns r (n+1) k=p k)
    (mapP : ∀ k,k<n+1 → nextColumns p (n+1) k=current k)
    (cut : OneZeroCut (n+1) 7 r p) (nine : r 7=9) :
    (G47PairedHistoryAt t n H J d h j ∧
    r 8=9 ∧ p 7=9 ∧ p 8=9 ∧ OneZeroCut (n+1) 9 r p ∧
    (r 9=3 ∨ r 9=4 ∨ r 9=9)) ∧
    NextColumnCases (columnSum j J 9) (columnSum h H 9)
      (columnSum d n 9) (r 9)
      (carry (columnSum h H) (H-10)) (carry (columnSum d n) (n-9)) ∧
    carry (columnSum j J) 10=1 ∧
    carry (columnSum h H) 10=0 ∧
    carry (columnSum d n) 10=carry (columnSum d n) (n-9) := by
  have retained := actual_g47_paired_successor
    t n H J d h j r p current canG canH canJ headG nextH nextJ
    mapH mapJ adR adP zeroR zeroP mapG mapR mapP cut nine
  have history := retained.1
  have rCases := retained.2.2.2.2.2
  rcases history with
    ⟨_canG,_canH,_canJ,_nextH,_nextJ,_mapH,_mapJ,_headG,room,_clock,
      _headH,zeroH,exactH,oneJ,exactJ,_j0,_jSixCuts,_jSeven,jEight,
      _hSeven,_hEight,_gSeven,gEight,_low7H,_far7H,_low8H,_far8H,
      low9H,far9H,_jLowEight,_jFarSeven,_jFarEight,jLowNine,jFarNine,
      _gLowSeven,_gLowEight,gLowNine,_gFarSeven,_gFarEight⟩
  have adG := canonical_admissible _ _ _ canG
  have adH := canonical_admissible _ _ _ canH
  have adJ := canonical_admissible _ _ _ canJ
  have reverse9J := (folded_carry_transition (columnSum j J) J 9
    (by omega) adJ.2.2.2.1).2
  rw [jFarNine,show J-1-9=J-10 by omega] at reverse9J
  have emitted9J := reuseG47NextLift[growing_emission]
    (columnSum j J) J 9 adJ (by decide) (by omega) oneJ
  rw [mapJ 9 (by omega),jLowNine,show (9:Nat)-1=8 by decide,
    jEight,jFarNine] at emitted9J
  simp only [Nat.add_zero,show (9+1:Nat)%10=0 by decide] at emitted9J
  have reverse9H := (folded_carry_transition (columnSum h H) H 9
    (by omega) adH.2.2.2.1).2
  rw [far9H,show H-1-9=H-10 by omega] at reverse9H
  have emitted9H := folded_emission_no_overflow (columnSum h H) H 9
    (by omega) adH.2.2.2.1 zeroH
  rw [mapH 9 (by omega),low9H,show H-1-9=H-10 by omega] at emitted9H
  have g0 : columnSum d n 0=10 :=
    congrArg (fun w : List Nat => w.getD 0 0) headG
  have growingG := OverflowNormalizationNine.outer_large_overflow
    (columnSum d n) n adG (by omega)
  have reverse9G := (folded_carry_transition (columnSum d n) n 9
    (by omega) adG.2.2.2.1).2
  rw [show n-1-9=n-10 by omega] at reverse9G
  have emitted9G := reuseG47NextLift[growing_emission]
    (columnSum d n) n 9 adG (by decide) (by omega) growingG
  rw [mapG 9 (by omega),gLowNine,show (9:Nat)-1=8 by decide,gEight] at emitted9G
  simp only [Nat.add_zero] at emitted9G
  have sixCases := next_column_cases_nat
    (columnSum j J 9) (columnSum h H 9) (columnSum d n 9) (r 9)
    (carry (columnSum j J) (J-10)) (carry (columnSum h H) (H-10))
    (carry (columnSum d n) (n-9)) (carry (columnSum d n) (n-10))
    (adJ.2.2.1 9 (by omega)) (adG.2.2.1 9 (by omega))
    (carry_bounded (columnSum j J) J adJ.2.2.1 (J-10) (by omega))
    (carry_bounded (columnSum h H) H adH.2.2.1 (H-10) (by omega))
    (carry_bounded (columnSum d n) n adG.2.2.1 (n-9) (by omega))
    (carry_bounded (columnSum d n) n adG.2.2.1 (n-10) (by omega))
    reverse9J emitted9J reverse9H.symm emitted9H reverse9G emitted9G rCases
  have ordinary9J := (folded_carry_transition (columnSum j J) J 9
    (by omega) adJ.2.2.2.1).1
  have ordinary9H := (folded_carry_transition (columnSum h H) H 9
    (by omega) adH.2.2.2.1).1
  have ordinary9G := (folded_carry_transition (columnSum d n) n 9
    (by omega) adG.2.2.2.1).1
  rw [jLowNine] at ordinary9J
  rw [low9H] at ordinary9H
  rw [gLowNine] at ordinary9G
  simp only [Nat.add_zero] at ordinary9J ordinary9G
  have ports : carry (columnSum j J) 10=1 ∧
      carry (columnSum h H) 10=0 ∧
      carry (columnSum d n) 10=carry (columnSum d n) (n-9) := by
    have choices := sixCases
    rcases choices with branch | branch | branch | branch | branch | branch
    all_goals
      rcases branch with ⟨jValue,hValue,gValue,_rValue,_farH,farG⟩
      rw [jValue] at ordinary9J
      rw [hValue] at ordinary9H
      rw [gValue] at ordinary9G
      exact ⟨by omega,by omega,by omega⟩
  exact ⟨retained,sixCases,ports⟩

#print axioms NextColumnCases
#print axioms actual_g47_next_cases
end Direct196Overflow.COneAOneG47NextColumn
