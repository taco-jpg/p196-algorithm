import P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction

/-! Further restrictions from the SAME complete positive 304*k return.
The phase-eleven obstruction treats the new tails [5 or8,6,2,5].
The phase-nine conclusion constrains the actual fifth-last forward carry
when the last four cap coefficients are [6,10,10,6].
Neither statement supplies a clock observation, an adjacent equality,
or realization of any remaining candidate tail.

SOURCE ONLY: the imported PhaseElevenTailRestriction and this consumer
are not yet compiled in a compatible native context.
-/
namespace NeutralNineCap.EightBulkPhaseNineCarryRefinement

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkEvenTerminalBoundary
open NeutralNineCap.EightBulkWidthTwoScalarObstruction
open NeutralNineCap.EightBulkPhaseElevenTailRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingPhaseNineRefinementLateFibers" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.late_tail_fibers))

macro "existingPhaseNineRefinementReverseHead" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.reverse_head_at_last))

macro "existingPhaseNineRefinementOddRaw" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.odd_raw_terminal_cell))

macro "existingPhaseNineRefinementOddExit" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction
    `NeutralNineCap.EightBulkPhaseElevenTailRestriction.odd_terminal_exit_zero))

/-- The genuine forward carry entering the phase-nine fifth-last cap
cell. For width at least5, complete-row index3+w equals8+(w-5). -/
def fifthLastLowAtNine (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 9) (rightFrameAt 9).lowIn (3+(R 0).length)

/-- Additional scalar refinement for a phase-eleven tail [5 or8,6,2,5].
This is a new source-only draft, separate from the frozen three endpoints.
The physical wrapper below supplies all premises from the same return. -/
private theorem phase_eleven_six_scalar
    (A L H : Nat → Nat → Nat)
    (hA : ∀ u i, A u i≤18) (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤3 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤3 → H u i=(A u i+H u (i+1))/10)
    (h11 : H 11 4=0) (h12 : H 12 4=1) (h13 : H 13 4=0)
    (h14 : H 14 4=0) (h15 : H 15 4=0)
    (h16 : H 16 4=1) (h17 : H 17 4=0)
    (hodd : ∀ u, u=11 ∨ u=13 ∨ u=17 → ∀ i, i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10)
    (heven : ∀ u, u=12 ∨ u=14 ∨ u=16 → ∀ i, 1≤i → i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10)
    (ha : A 11 0=5 ∨ A 11 0=8)
    (hb : A 11 1=6) (hc : A 11 2=2) (hd : A 11 3=5)
    (raw16 : A 16 3=10+L 15 4)
    (crop15last : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10)
    (crop15middle : A 16 1=
      (A 15 2+L 15 2)%10+(A 15 2+H 15 3)%10)
    (term16 : 2=L 16 4+(A 16 3+1)%10)
    (term18 : 1=L 18 4+A 18 3%10)
    (exit17 : L 17 4=0) : False := by
  have late := existingPhaseNineRefinementLateFibers A L H hA hL hlow hhigh h16 h17
    (heven 16 (Or.inr (Or.inr rfl)) 3 (by omega) (by omega))
    (hodd 17 (Or.inr (Or.inr rfl)) 3 (by omega))
    raw16 term16 term18 exit17
  have l110 := hL 11 0
  have l111 := hL 11 1
  have l112 := hL 11 2
  have l113 := hL 11 3
  have lo110 : L 11 1=(A 11 0+L 11 0)/10 := hlow 11 0 (by omega)
  have lo111 : L 11 2=(A 11 1+L 11 1)/10 := hlow 11 1 (by omega)
  have lo112 : L 11 3=(A 11 2+L 11 2)/10 := hlow 11 2 (by omega)
  have hi111 : H 11 1=(A 11 1+H 11 2)/10 := hhigh 11 1 (by omega)
  have hi112 : H 11 2=(A 11 2+H 11 3)/10 := hhigh 11 2 (by omega)
  have hi113 : H 11 3=(A 11 3+H 11 4)/10 := hhigh 11 3 (by omega)
  have od110 : A 12 0=(A 11 0+L 11 0)%10+(A 11 0+H 11 1)%10 := hodd 11 (Or.inl rfl) 0 (by omega)
  have od111 : A 12 1=(A 11 1+L 11 1)%10+(A 11 1+H 11 2)%10 := hodd 11 (Or.inl rfl) 1 (by omega)
  have od112 : A 12 2=(A 11 2+L 11 2)%10+(A 11 2+H 11 3)%10 := hodd 11 (Or.inl rfl) 2 (by omega)
  have od113 : A 12 3=(A 11 3+L 11 3)%10+(A 11 3+H 11 4)%10 := hodd 11 (Or.inl rfl) 3 (by omega)
  have l120 := hL 12 0
  have l121 := hL 12 1
  have l122 := hL 12 2
  have l123 := hL 12 3
  have lo120 : L 12 1=(A 12 0+L 12 0)/10 := hlow 12 0 (by omega)
  have lo121 : L 12 2=(A 12 1+L 12 1)/10 := hlow 12 1 (by omega)
  have lo122 : L 12 3=(A 12 2+L 12 2)/10 := hlow 12 2 (by omega)
  have hi121 : H 12 1=(A 12 1+H 12 2)/10 := hhigh 12 1 (by omega)
  have hi122 : H 12 2=(A 12 2+H 12 3)/10 := hhigh 12 2 (by omega)
  have hi123 : H 12 3=(A 12 3+H 12 4)/10 := hhigh 12 3 (by omega)
  have ev121 : A 13 1=(A 12 1+L 12 1)%10+(A 12 0+H 12 1)%10 := heven 12 (Or.inl rfl) 1 (by omega) (by omega)
  have ev122 : A 13 2=(A 12 2+L 12 2)%10+(A 12 1+H 12 2)%10 := heven 12 (Or.inl rfl) 2 (by omega) (by omega)
  have ev123 : A 13 3=(A 12 3+L 12 3)%10+(A 12 2+H 12 3)%10 := heven 12 (Or.inl rfl) 3 (by omega) (by omega)

  have l131 := hL 13 1
  have l132 := hL 13 2
  have l133 := hL 13 3
  have lo131 : L 13 2=(A 13 1+L 13 1)/10 := hlow 13 1 (by omega)
  have lo132 : L 13 3=(A 13 2+L 13 2)/10 := hlow 13 2 (by omega)
  have hi132 : H 13 2=(A 13 2+H 13 3)/10 := hhigh 13 2 (by omega)
  have hi133 : H 13 3=(A 13 3+H 13 4)/10 := hhigh 13 3 (by omega)
  have od131 : A 14 1=(A 13 1+L 13 1)%10+(A 13 1+H 13 2)%10 := hodd 13 (Or.inr (Or.inl rfl)) 1 (by omega)
  have od132 : A 14 2=(A 13 2+L 13 2)%10+(A 13 2+H 13 3)%10 := hodd 13 (Or.inr (Or.inl rfl)) 2 (by omega)
  have od133 : A 14 3=(A 13 3+L 13 3)%10+(A 13 3+H 13 4)%10 := hodd 13 (Or.inr (Or.inl rfl)) 3 (by omega)

  have l141 := hL 14 1
  have l142 := hL 14 2
  have l143 := hL 14 3
  have lo141 : L 14 2=(A 14 1+L 14 1)/10 := hlow 14 1 (by omega)
  have lo142 : L 14 3=(A 14 2+L 14 2)/10 := hlow 14 2 (by omega)
  have hi142 : H 14 2=(A 14 2+H 14 3)/10 := hhigh 14 2 (by omega)
  have hi143 : H 14 3=(A 14 3+H 14 4)/10 := hhigh 14 3 (by omega)
  have ev142 : A 15 2=(A 14 2+L 14 2)%10+(A 14 1+H 14 2)%10 := heven 14 (Or.inr (Or.inl rfl)) 2 (by omega) (by omega)
  have ev143 : A 15 3=(A 14 3+L 14 3)%10+(A 14 2+H 14 3)%10 := heven 14 (Or.inr (Or.inl rfl)) 3 (by omega) (by omega)

  have l152 := hL 15 2
  have l153 := hL 15 3
  have lo152 : L 15 3=(A 15 2+L 15 2)/10 := hlow 15 2 (by omega)
  have hi153 : H 15 3=(A 15 3+H 15 4)/10 := hhigh 15 3 (by omega)
  have l161 := hL 16 1
  have l162 := hL 16 2
  have l163 := hL 16 3
  have lo161 : L 16 2=(A 16 1+L 16 1)/10 := hlow 16 1 (by omega)
  have lo162 : L 16 3=(A 16 2+L 16 2)/10 := hlow 16 2 (by omega)
  have hi162 : H 16 2=(A 16 2+H 16 3)/10 := hhigh 16 2 (by omega)
  have hi163 : H 16 3=(A 16 3+H 16 4)/10 := hhigh 16 3 (by omega)
  have ev162 : A 17 2=(A 16 2+L 16 2)%10+(A 16 1+H 16 2)%10 := heven 16 (Or.inr (Or.inr rfl)) 2 (by omega) (by omega)
  have ev163 : A 17 3=(A 16 3+L 16 3)%10+(A 16 2+H 16 3)%10 := heven 16 (Or.inr (Or.inr rfl)) 3 (by omega) (by omega)
  have l172 := hL 17 2
  have lo172 : L 17 3=(A 17 2+L 17 2)/10 := hlow 17 2 (by omega)


  rcases ha with hfive | height
  · have row12 : A 12 0=10+L 11 0 ∧ A 12 1=12 ∧
        A 12 2=4 ∧ A 12 3=10 := by omega
    have row13 : A 13 1=4+L 11 0 ∧ A 13 2=7 ∧ A 13 3=5 := by omega
    have row14 : 8≤A 14 1 ∧ A 14 1≤11 ∧ A 14 2=14 ∧ A 14 3=10 := by omega
    have row15 : A 15 3=6 ∧
        A 15 2=4+(A 14 1+L 14 1)/10+(A 14 1+1)%10 := by omega
    have p16 : A 16 2=12+L 15 3 := by omega
    have forced : A 16 2=13 ∧ L 15 3=1 := by
      rcases late.2.2.2 with hf | hn | ht <;> omega
    have middle15 : A 14 1=8 ∧ A 15 2=13 := by omega
    have middle16 : A 16 1=6+L 15 2 := by omega
    have row17 : 10≤A 17 2 ∧ A 17 2≤11 ∧ A 17 3=5 := by omega
    have lastCarry17 : L 17 3=1 := by omega
    rcases late.2.2.1 with hz | hf <;> omega
  · have row12 : A 12 0=16+L 11 0 ∧ A 12 1=12 ∧
        A 12 2=4 ∧ A 12 3=10 := by omega
    have row13 : A 13 1=10+L 11 0 ∧ A 13 2=7 ∧ A 13 3=5 := by omega
    have row14 : A 14 2=15 ∧ A 14 3=10 := by omega
    have last15 : A 15 3=7 := by omega
    have middle16 : A 16 2=14+L 15 3 := by omega
    rcases late.2.2.2 with hf | hn | ht <;> omega

/-- A phase-eleven actual tail [a,6,2,5] cannot have a=5 or a=8. -/
theorem returning_phase_eleven_six_tail_obstruction
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hb : capCell k R 11 3=6)
    (hc : capCell k R 11 2=2)
    (hd : capCell k R 11 1=5) :
    capCell k R 11 4≠5 ∧ capCell k R 11 4≠8 := by
  have impossible (ha : capCell k R 11 4=5 ∨ capCell k R 11 4=8) : False := by
    let Q := fun u => fullRow k R u
    let j := 4+(R 0).length
    let A := fun u i => cell (Q u) (j+i)
    let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
    let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
    have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
      existingPhaseElevenEdge k R hk h u
    have hlen (u : Nat) : (Q u).length=j+4 := by
      have hb := (existingPhaseElevenPorts u).1
      have hr := existingPhaseElevenWidth k R hk h u
      simp only [Q,fullRow,List.length_append,hb,hr,j] <;> omega
    have hcrop (u : Nat) (hu : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤18)) :
        (rightFrameAt u).targetLeft.length=0 := by
      have hc : u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=16 ∨ u=17 ∨ u=18 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hA (u i : Nat) : A u i≤18 :=
      existingPhaseElevenCellBound (Q u) (hedge u).1 (j+i)
    have hL (u i : Nat) : L u i≤1 :=
      existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
        (j+i) (low_in_le u)
    have hlow (u i : Nat) (hi : i≤3) :
        L u (i+1)=(A u i+L u i)/10 := by
      have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
        (by rw [hlen]; omega)
      simpa only [A,L,Nat.add_assoc] using hh
    have hhigh (u i : Nat) (hi : i≤3) :
        H u i=(A u i+H u (i+1))/10 := by
      have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
        (by rw [hlen]; omega)
      simpa only [A,H,Nat.add_assoc] using hh
    have hhighEnd (u : Nat) : H u 4=(rightFrameAt u).highIn := by
      change exitCarry ((Q u).drop (j+4)).reverse (rightFrameAt u).highIn=_
      rw [←hlen u,List.drop_length] <;> rfl
    have hlowEnd (u : Nat) : L u 4=exitCarry (Q u) (rightFrameAt u).lowIn := by
      change exitCarry ((Q u).take (j+4)) (rightFrameAt u).lowIn=_
      rw [←hlen u,List.take_length]
    have hlast (u : Nat) : (Q u).reverse.headD 0=A u 3 :=
      existingPhaseNineRefinementReverseHead (Q u) (j+3) (by rw [hlen] <;> omega)
    have hodd (u : Nat) (hu : u=11 ∨ u=13 ∨ u=17)
        (i : Nat) (hi : i≤3) :
        A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10 := by
      have hb : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤18) := by
        rcases hu with rfl | rfl | rfl <;> omega
      have hp : ¬u%2=0 := by
        rcases hu with rfl | rfl | rfl <;> omega
      have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
        (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
        (by rw [hcrop u hb]; omega) (by rw [hcrop u hb,Nat.sub_zero,hlen]; omega)
      simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
    have heven (u : Nat) (hu : u=12 ∨ u=14 ∨ u=16)
        (i : Nat) (hi : 1≤i) (hi3 : i≤3) :
        A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10 := by
      have hb : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤18) := by
        rcases hu with rfl | rfl | rfl <;> omega
      have hp : u%2=0 := by
        rcases hu with rfl | rfl | rfl <;> omega
      have hj : j+i-1=j+(i-1) := by omega
      have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
        (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
        (by rw [hcrop u hb]; omega) (by rw [hcrop u hb,Nat.sub_zero,hlen]; omega)
      simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_true,hj] using hs
    have crop15last : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10 := by
      have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
      have hp : ¬15%2=0 := by omega
      have hj : j+3-1=j+2 := by omega
      have hh : highAt (Q 15) (rightFrameAt 15).highIn (j+4)=0 := by
        change H 15 4=0
        rw [hhighEnd] <;> rfl
      have hs := right_cap_interior_step 15 (j+3) (Q 15) (Q 16)
        (hedge 15) (by dsimp [j]; omega) (by rw [hlen]; omega)
        (by rw [hc]; dsimp [j]; omega) (by rw [hc,hlen]; omega)
      simpa only [A,L,H,cell,hc,hj,hp,ite_false,Nat.add_assoc,hh,Nat.add_zero] using hs
    have crop15middle : A 16 1=
        (A 15 2+L 15 2)%10+(A 15 2+H 15 3)%10 := by
      have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
      have hp : ¬15%2=0 := by omega
      have hj : j+2-1=j+1 := by omega
      have hs := right_cap_interior_step 15 (j+2) (Q 15) (Q 16)
        (hedge 15) (by dsimp [j]; omega) (by rw [hlen]; omega)
        (by rw [hc]; dsimp [j]; omega) (by rw [hc,hlen]; omega)
      simpa only [A,L,H,cell,hc,hj,hp,ite_false,Nat.add_assoc] using hs
    have raw16 : A 16 3=10+L 15 4 := by
      have he : exitCarry (Q 15) (rightFrameAt 15).lowIn≤1 :=
        exit_bound (Q 15) (rightFrameAt 15).lowIn (low_in_le 15) (hedge 15).1
      have fhi : (rightFrameAt 15).highIn=0 := rfl
      have fl0 : (rightFrameAt 15).lowHead0=[5] := rfl
      have fl1 : (rightFrameAt 15).lowHead1=[6] := rfl
      have fh0 : (rightFrameAt 15).highLeft0=[] := rfl
      have fh1 : (rightFrameAt 15).highLeft1=[] := rfl
      have fr0 : (rightFrameAt 15).highRight0=[5] := rfl
      have fr1 : (rightFrameAt 15).highRight1=[5] := rfl
      have hpad : (if exitCarry (Q 15) (rightFrameAt 15).lowIn=0
          then (rightFrameAt 15).lowHead0 else (rightFrameAt 15).lowHead1)=
          [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] := by
        have hb : exitCarry (Q 15) (rightFrameAt 15).lowIn=0 ∨
            exitCarry (Q 15) (rightFrameAt 15).lowIn=1 := by omega
        rcases hb with hb | hb
        · simpa only [hb,ite_true,Nat.add_zero] using fl0
        · simpa only [hb,Nat.one_ne_zero,ite_false] using fl1
      have hwin : frameWindow (rightFrameAt 15) (Q 15)=
          window (Q 15) (rightFrameAt 15).lowIn 0
            [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] [] [5] := by
        simp only [frameWindow,hpad,fh0,fh1,fr0,fr1,fhi,ite_self]
      have hraw : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=
          10+exitCarry (Q 15) (rightFrameAt 15).lowIn := by
        rw [hwin]
        have hh := existingPhaseNineRefinementOddRaw (Q 15) (rightFrameAt 15).lowIn 0
          (5+exitCarry (Q 15) (rightFrameAt 15).lowIn) 5
        omega
      have hout := (hedge 15).2.2.1
      change frameWindow (rightFrameAt 15) (Q 15)=
        (rightFrameAt 15).targetLeft++Q 16++[] at hout
      have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
      have hj : (rightFrameAt 15).targetLeft.length+(j+3)=(Q 15).length := by
        rw [hc,hlen]
        omega
      have hm := existingPhaseElevenMiddleGet (rightFrameAt 15).targetLeft (Q 16) []
        (j+3) (by rw [hlen]; omega)
      rw [hj] at hm
      have hh := congrArg (fun W : List Nat => W.getD (Q 15).length 0) hout
      have ht : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=A 16 3 :=
        hh.trans hm
      rw [hlowEnd]
      exact ht.symm.trans hraw
    have term16 : 2=L 16 4+(A 16 3+1)%10 := by
      have ht := even_edge_last_output 16 (periodicRow (304*k) R 16) (Q 17)
        (by rw [existingPhaseElevenWidth k R hk h 16]; omega) (hedge 16)
        (by rfl) (by rfl) (by change (Q 16).length=(Q 17).length; rw [hlen,hlen])
      change 2=0+exitCarry (Q 16) (rightFrameAt 16).lowIn+
        ((Q 16).reverse.headD 0+1)%10 at ht
      simpa only [Nat.zero_add,←hlowEnd 16,hlast 16] using ht
    have term18 : 1=L 18 4+A 18 3%10 := by
      have ht := even_edge_last_output 18 (periodicRow (304*k) R 18) (Q 19)
        (by rw [existingPhaseElevenWidth k R hk h 18]; omega) (hedge 18)
        (by rfl) (by rfl) (by change (Q 18).length=(Q 19).length; rw [hlen,hlen])
      change 5=4+exitCarry (Q 18) (rightFrameAt 18).lowIn+
        ((Q 18).reverse.headD 0+0)%10 at ht
      simp only [Nat.add_zero,←hlowEnd 18,hlast 18] at ht
      omega
    have exit17 : L 17 4=0 := by
      rw [hlowEnd]
      exact existingPhaseNineRefinementOddExit (rightFrameAt 17) (Q 17) (Q 18) 2
        (low_in_le 17) (hedge 17) (by rw [hlen,hlen])
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have hcap (i : Nat) (hi : i≤3) : A 11 i=capCell k R 11 (4-i) := by
      have hb : (word 11).length=8 := (existingPhaseElevenPorts 11).1
      have hj : j+i=(word 11).length+((R 0).length-(4-i)) := by
        dsimp [j]
        omega
      change (word 11++periodicRow (304*k) R 11).getD (j+i) 0=
        (periodicRow (304*k) R 11).getD ((R 0).length-(4-i)) 0
      rw [hj]
      exact existingPhaseElevenAppendGet (word 11) (periodicRow (304*k) R 11)
        ((R 0).length-(4-i))
    have hc0 : A 11 0=capCell k R 11 4 := hcap 0 (by omega)
    have hc1 : A 11 1=capCell k R 11 3 := hcap 1 (by omega)
    have hc2 : A 11 2=capCell k R 11 2 := hcap 2 (by omega)
    have hc3 : A 11 3=capCell k R 11 1 := hcap 3 (by omega)
    exact phase_eleven_six_scalar A L H hA hL hlow hhigh
      (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
      (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
      (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
      (by rw [hhighEnd] <;> rfl) hodd heven
      (by simpa only [hc0] using ha) (by simpa only [hc1] using hb)
      (by simpa only [hc2] using hc) (by simpa only [hc3] using hd)
      raw16 crop15last crop15middle term16 term18 exit17
  exact ⟨fun ha => impossible (Or.inl ha),fun ha => impossible (Or.inr ha)⟩

/-- Under the actual phase-nine tail [6,10,10,6], the values6,7,10,11
each force the displayed actual forward carry. Other values and remaining
tails are not classified or asserted to occur by this theorem. -/
theorem returning_phase_nine_fifth_last_carry_restriction
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    (capCell k R 9 5=6 → fifthLastLowAtNine k R=0) ∧
    (capCell k R 9 5=7 → fifthLastLowAtNine k R=1) ∧
    (capCell k R 9 5=10 → fifthLastLowAtNine k R=1) ∧
    (capCell k R 9 5=11 → fifthLastLowAtNine k R=0) := by
  let Q := fun u => fullRow k R u
  let j := 4+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  let y := cell (Q 9) (j-1)
  let p := cell (Q 10) (j-1)
  let s9 := lowAt (Q 9) (rightFrameAt 9).lowIn (j-1)
  let s10 := lowAt (Q 10) (rightFrameAt 10).lowIn (j-1)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+4 := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr,j] <;> omega
  have hcap (u i : Nat) (hi : i≤3) : A u i=capCell k R u (4-i) := by
    have hb : (word u).length=8 := (existingPhaseElevenPorts u).1
    have hj : j+i=(word u).length+((R 0).length-(4-i)) := by
      dsimp [j]
      omega
    change (word u++periodicRow (304*k) R u).getD (j+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(4-i)) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
      ((R 0).length-(4-i))
  have hycap : y=capCell k R 9 5 := by
    have hb : (word 9).length=8 := (existingPhaseElevenPorts 9).1
    have hj : j-1=(word 9).length+((R 0).length-5) := by
      dsimp [j]
      omega
    change (word 9++periodicRow (304*k) R 9).getD (j-1) 0=
      (periodicRow (304*k) R 9).getD ((R 0).length-5) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word 9) (periodicRow (304*k) R 9)
      ((R 0).length-5)
  have hs9cap : s9=fifthLastLowAtNine k R := by
    have hj : j-1=3+(R 0).length := by dsimp [j]; omega
    change lowAt (Q 9) (rightFrameAt 9).lowIn (j-1)=
      lowAt (Q 9) (rightFrameAt 9).lowIn (3+(R 0).length)
    rw [hj]
  have start : A 9 0=6 ∧ A 9 1=10 ∧ A 9 2=10 ∧ A 9 3=6 := by
    have h0 : A 9 0=capCell k R 9 4 := hcap 9 0 (by omega)
    have h1 : A 9 1=capCell k R 9 3 := hcap 9 1 (by omega)
    have h2 : A 9 2=capCell k R 9 2 := hcap 9 2 (by omega)
    have h3 : A 9 3=capCell k R 9 1 := hcap 9 3 (by omega)
    omega
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hs9 : s9≤1 :=
    existingPhaseElevenLowBound (Q 9) (hedge 9).1 (rightFrameAt 9).lowIn
      (j-1) (low_in_le 9)
  have hs10 : s10≤1 :=
    existingPhaseElevenLowBound (Q 10) (hedge 10).1 (rightFrameAt 10).lowIn
      (j-1) (low_in_le 10)
  have hlow (u i : Nat) (hi : i≤3) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤3) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 4=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+4)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length] <;> rfl
  have h9 : H 9 4=0 := by rw [hhighEnd] <;> rfl
  have h10 : H 10 4=1 := by rw [hhighEnd] <;> rfl
  have inlet9 : L 9 0=(y+s9)/10 := by
    have hh := existingPhaseElevenLowSucc (Q 9) (rightFrameAt 9).lowIn (j-1)
      (by rw [hlen]; dsimp [j]; omega)
    have hj : j-1+1=j := by dsimp [j]; omega
    simpa only [L,y,s9,hj,Nat.add_zero] using hh
  have inlet10 : L 10 0=(p+s10)/10 := by
    have hh := existingPhaseElevenLowSucc (Q 10) (rightFrameAt 10).lowIn (j-1)
      (by rw [hlen]; dsimp [j]; omega)
    have hj : j-1+1=j := by dsimp [j]; omega
    simpa only [L,p,s10,hj,Nat.add_zero] using hh
  have predecessor9 : p=(y+s9)%10+(y+H 9 0)%10 := by
    have hc : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hp : ¬9%2=0 := by omega
    have hj : j-1+1=j := by dsimp [j]; omega
    have hs := right_cap_interior_step 9 (j-1) (Q 9) (Q 10)
      (hedge 9) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [p,y,s9,H,cell,hc,Nat.sub_zero,hp,ite_false,hj,Nat.add_zero] using hs
  have hodd9 (i : Nat) (hi : i≤3) :
      A 10 i=(A 9 i+L 9 i)%10+(A 9 i+H 9 (i+1))%10 := by
    have hc : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hp : ¬9%2=0 := by omega
    have hs := right_cap_interior_step 9 (j+i) (Q 9) (Q 10)
      (hedge 9) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
  have edge100 : A 11 0=(A 10 0+L 10 0)%10+(p+H 10 0)%10 := by
    have hc : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hp : 10%2=0 := by omega
    have hs := right_cap_interior_step 10 j (Q 10) (Q 11)
      (hedge 10) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,p,cell,hc,Nat.sub_zero,Nat.add_zero,hp,ite_true] using hs
  have heven10 (i : Nat) (hi : 1≤i) (hi3 : i≤3) :
      A 11 i=(A 10 i+L 10 i)%10+(A 10 (i-1)+H 10 i)%10 := by
    have hc : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hp : 10%2=0 := by omega
    have hj : j+i-1=j+(i-1) := by omega
    have hs := right_cap_interior_step 10 (j+i) (Q 10) (Q 11)
      (hedge 10) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_true,hj] using hs
  have l90 := hL 9 0
  have l91 := hL 9 1
  have l92 := hL 9 2
  have l93 := hL 9 3
  have lo90 : L 9 1=(A 9 0+L 9 0)/10 := hlow 9 0 (by omega)
  have lo91 : L 9 2=(A 9 1+L 9 1)/10 := hlow 9 1 (by omega)
  have lo92 : L 9 3=(A 9 2+L 9 2)/10 := hlow 9 2 (by omega)
  have hi90 : H 9 0=(A 9 0+H 9 1)/10 := hhigh 9 0 (by omega)
  have hi91 : H 9 1=(A 9 1+H 9 2)/10 := hhigh 9 1 (by omega)
  have hi92 : H 9 2=(A 9 2+H 9 3)/10 := hhigh 9 2 (by omega)
  have hi93 : H 9 3=(A 9 3+H 9 4)/10 := hhigh 9 3 (by omega)
  have od90 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+H 9 1)%10 := hodd9 0 (by omega)
  have od91 : A 10 1=(A 9 1+L 9 1)%10+(A 9 1+H 9 2)%10 := hodd9 1 (by omega)
  have od92 : A 10 2=(A 9 2+L 9 2)%10+(A 9 2+H 9 3)%10 := hodd9 2 (by omega)
  have od93 : A 10 3=(A 9 3+L 9 3)%10+(A 9 3+H 9 4)%10 := hodd9 3 (by omega)
  have l100 := hL 10 0
  have l101 := hL 10 1
  have l102 := hL 10 2
  have l103 := hL 10 3
  have lo100 : L 10 1=(A 10 0+L 10 0)/10 := hlow 10 0 (by omega)
  have lo101 : L 10 2=(A 10 1+L 10 1)/10 := hlow 10 1 (by omega)
  have lo102 : L 10 3=(A 10 2+L 10 2)/10 := hlow 10 2 (by omega)
  have hi100 : H 10 0=(A 10 0+H 10 1)/10 := hhigh 10 0 (by omega)
  have hi101 : H 10 1=(A 10 1+H 10 2)/10 := hhigh 10 1 (by omega)
  have hi102 : H 10 2=(A 10 2+H 10 3)/10 := hhigh 10 2 (by omega)
  have hi103 : H 10 3=(A 10 3+H 10 4)/10 := hhigh 10 3 (by omega)
  have ev101 : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+H 10 1)%10 := heven10 1 (by omega) (by omega)
  have ev102 : A 11 2=(A 10 2+L 10 2)%10+(A 10 1+H 10 2)%10 := heven10 2 (by omega) (by omega)
  have ev103 : A 11 3=(A 10 3+L 10 3)%10+(A 10 2+H 10 3)%10 := heven10 3 (by omega) (by omega)
  have c0 : A 11 0=capCell k R 11 4 := hcap 11 0 (by omega)
  have c1 : A 11 1=capCell k R 11 3 := hcap 11 1 (by omega)
  have c2 : A 11 2=capCell k R 11 2 := hcap 11 2 (by omega)
  have c3 : A 11 3=capCell k R 11 1 := hcap 11 3 (by omega)
  have impossible
      (hbad : ((y=6 ∧ s9=1) ∨ (y=7 ∧ s9=0)) ∨
        ((y=10 ∧ s9=0) ∨ (y=11 ∧ s9=1))) : False := by
    rcases hbad with hsmall | hlarge
    · have row10 : A 10 0=13 ∧ A 10 1=1 ∧ A 10 2=1 ∧
          A 10 3=13 ∧ (p=13 ∨ p=14) := by
        rcases hsmall with hh | hh <;> omega
      have row11 : (A 11 0=8 ∨ A 11 0=9) ∧
          A 11 1=5 ∧ A 11 2=2 ∧ A 11 3=5 := by
        rcases row10.2.2.2.2 with hp | hp <;> omega
      have noTail := returning_phase_eleven_tail_obstruction k R hk h (by omega)
        (by omega) (by omega) (by omega)
      rcases row11.1 with hh | hh
      · exact noTail.1 (by omega)
      · exact noTail.2 (by omega)
    · have row10 : A 10 0=14 ∧ A 10 1=1 ∧ A 10 2=1 ∧
          A 10 3=13 ∧ (p=0 ∨ p=3) := by
        rcases hlarge with hh | hh <;> omega
      have row11 : (A 11 0=5 ∨ A 11 0=8) ∧
          A 11 1=6 ∧ A 11 2=2 ∧ A 11 3=5 := by
        rcases row10.2.2.2.2 with hp | hp <;> omega
      have noTail := returning_phase_eleven_six_tail_obstruction k R hk h (by omega)
        (by omega) (by omega) (by omega)
      rcases row11.1 with hh | hh
      · exact noTail.1 (by omega)
      · exact noTail.2 (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · intro hy
    have hy' : y=6 := hycap.trans hy
    have hs : s9=0 := by
      apply Classical.byContradiction
      intro hn
      have ho : s9=1 := by omega
      exact impossible (Or.inl (Or.inl ⟨hy',ho⟩))
    exact hs9cap.symm.trans hs
  · intro hy
    have hy' : y=7 := hycap.trans hy
    have hs : s9=1 := by
      apply Classical.byContradiction
      intro hn
      have ho : s9=0 := by omega
      exact impossible (Or.inl (Or.inr ⟨hy',ho⟩))
    exact hs9cap.symm.trans hs
  · intro hy
    have hy' : y=10 := hycap.trans hy
    have hs : s9=1 := by
      apply Classical.byContradiction
      intro hn
      have ho : s9=0 := by omega
      exact impossible (Or.inr (Or.inl ⟨hy',ho⟩))
    exact hs9cap.symm.trans hs
  · intro hy
    have hy' : y=11 := hycap.trans hy
    have hs : s9=0 := by
      apply Classical.byContradiction
      intro hn
      have ho : s9=1 := by omega
      exact impossible (Or.inr (Or.inr ⟨hy',ho⟩))
    exact hs9cap.symm.trans hs


/-! Source-only successor: every declaration above remains byte-identical. -/

/-- The late terminal fiber also bounds every phase-eleven tail [a,6,2,5].
The actual phase-fifteen zero exit excludes the wrapped last-digit alternative. -/
private theorem phase_eleven_six_head_bound_scalar
    (A L H : Nat → Nat → Nat)
    (hA : ∀ u i, A u i≤18) (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤3 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤3 → H u i=(A u i+H u (i+1))/10)
    (h11 : H 11 4=0) (h12 : H 12 4=1) (h13 : H 13 4=0)
    (h14 : H 14 4=0) (h15 : H 15 4=0)
    (h16 : H 16 4=1) (h17 : H 17 4=0)
    (hodd : ∀ u, u=11 ∨ u=13 ∨ u=17 → ∀ i, i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10)
    (heven : ∀ u, u=12 ∨ u=14 ∨ u=16 → ∀ i, 1≤i → i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10)
    (hb : A 11 1=6) (hc : A 11 2=2) (hd : A 11 3=5)
    (raw16 : A 16 3=10+L 15 4)
    (crop15last : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10)
    (crop15middle : A 16 1=
      (A 15 2+L 15 2)%10+(A 15 2+H 15 3)%10)
    (term16 : 2=L 16 4+(A 16 3+1)%10)
    (term18 : 1=L 18 4+A 18 3%10)
    (exit17 : L 17 4=0) : A 11 0≤7 := by
  have late := existingPhaseNineRefinementLateFibers A L H hA hL hlow hhigh h16 h17
    (heven 16 (Or.inr (Or.inr rfl)) 3 (by omega) (by omega))
    (hodd 17 (Or.inr (Or.inr rfl)) 3 (by omega))
    raw16 term16 term18 exit17
  have l110 := hL 11 0
  have l111 := hL 11 1
  have l112 := hL 11 2
  have l113 := hL 11 3
  have lo110 : L 11 1=(A 11 0+L 11 0)/10 := hlow 11 0 (by omega)
  have lo111 : L 11 2=(A 11 1+L 11 1)/10 := hlow 11 1 (by omega)
  have lo112 : L 11 3=(A 11 2+L 11 2)/10 := hlow 11 2 (by omega)
  have hi111 : H 11 1=(A 11 1+H 11 2)/10 := hhigh 11 1 (by omega)
  have hi112 : H 11 2=(A 11 2+H 11 3)/10 := hhigh 11 2 (by omega)
  have hi113 : H 11 3=(A 11 3+H 11 4)/10 := hhigh 11 3 (by omega)
  have od110 : A 12 0=(A 11 0+L 11 0)%10+(A 11 0+H 11 1)%10 := hodd 11 (Or.inl rfl) 0 (by omega)
  have od111 : A 12 1=(A 11 1+L 11 1)%10+(A 11 1+H 11 2)%10 := hodd 11 (Or.inl rfl) 1 (by omega)
  have od112 : A 12 2=(A 11 2+L 11 2)%10+(A 11 2+H 11 3)%10 := hodd 11 (Or.inl rfl) 2 (by omega)
  have od113 : A 12 3=(A 11 3+L 11 3)%10+(A 11 3+H 11 4)%10 := hodd 11 (Or.inl rfl) 3 (by omega)
  have l120 := hL 12 0
  have l121 := hL 12 1
  have l122 := hL 12 2
  have l123 := hL 12 3
  have lo120 : L 12 1=(A 12 0+L 12 0)/10 := hlow 12 0 (by omega)
  have lo121 : L 12 2=(A 12 1+L 12 1)/10 := hlow 12 1 (by omega)
  have lo122 : L 12 3=(A 12 2+L 12 2)/10 := hlow 12 2 (by omega)
  have hi121 : H 12 1=(A 12 1+H 12 2)/10 := hhigh 12 1 (by omega)
  have hi122 : H 12 2=(A 12 2+H 12 3)/10 := hhigh 12 2 (by omega)
  have hi123 : H 12 3=(A 12 3+H 12 4)/10 := hhigh 12 3 (by omega)
  have ev121 : A 13 1=(A 12 1+L 12 1)%10+(A 12 0+H 12 1)%10 := heven 12 (Or.inl rfl) 1 (by omega) (by omega)
  have ev122 : A 13 2=(A 12 2+L 12 2)%10+(A 12 1+H 12 2)%10 := heven 12 (Or.inl rfl) 2 (by omega) (by omega)
  have ev123 : A 13 3=(A 12 3+L 12 3)%10+(A 12 2+H 12 3)%10 := heven 12 (Or.inl rfl) 3 (by omega) (by omega)
  have l131 := hL 13 1
  have l132 := hL 13 2
  have l133 := hL 13 3
  have lo131 : L 13 2=(A 13 1+L 13 1)/10 := hlow 13 1 (by omega)
  have lo132 : L 13 3=(A 13 2+L 13 2)/10 := hlow 13 2 (by omega)
  have hi132 : H 13 2=(A 13 2+H 13 3)/10 := hhigh 13 2 (by omega)
  have hi133 : H 13 3=(A 13 3+H 13 4)/10 := hhigh 13 3 (by omega)
  have od132 : A 14 2=(A 13 2+L 13 2)%10+(A 13 2+H 13 3)%10 := hodd 13 (Or.inr (Or.inl rfl)) 2 (by omega)
  have od133 : A 14 3=(A 13 3+L 13 3)%10+(A 13 3+H 13 4)%10 := hodd 13 (Or.inr (Or.inl rfl)) 3 (by omega)
  have l142 := hL 14 2
  have l143 := hL 14 3
  have lo142 : L 14 3=(A 14 2+L 14 2)/10 := hlow 14 2 (by omega)
  have hi143 : H 14 3=(A 14 3+H 14 4)/10 := hhigh 14 3 (by omega)
  have ev143 : A 15 3=(A 14 3+L 14 3)%10+(A 14 2+H 14 3)%10 := heven 14 (Or.inr (Or.inl rfl)) 3 (by omega) (by omega)
  have l153 := hL 15 3
  have lo153 : L 15 4=(A 15 3+L 15 3)/10 := hlow 15 3 (by omega)
  have lowExit15 : L 15 4=0 := late.2.1

  have row12 :
      A 12 0=(A 11 0+L 11 0)%10+A 11 0%10 ∧
      A 12 1=12+L 11 1 ∧ A 12 2=4 ∧ A 12 3=10 := by omega
  have row13 :
      A 13 1=2+L 11 1+L 12 1+(A 12 0+1)%10 ∧
      A 13 2=7+L 11 1 ∧ A 13 3=5 := by omega
  have row14 : A 14 2=14+2*L 11 1+L 13 2 ∧ A 14 3=10 := by omega
  have last15 : A 15 3=6+2*L 11 1+L 13 2 := by omega
  have last15Bounds : 6≤A 15 3 ∧ A 15 3≤9 := by omega
  have noWrap15 : A 15 3+L 15 3<10 := by omega
  have middle16 : A 16 2=2*A 15 3+L 15 3 := by omega
  have forced : L 11 1=0 ∧ L 13 2=0 ∧ A 15 3=6 ∧ L 15 3=1 := by
    rcases late.2.2.2 with hf | hn | ht <;> omega
  apply Classical.byContradiction
  intro hn
  have lower11 : 8≤A 11 0 := by omega
  have upper11 : A 11 0≤9 := by omega
  have first12 : 16≤A 12 0 ∧ A 12 0≤18 := by omega
  have carry12 : L 12 1=1 := by omega
  have middle13 : 10≤A 13 1 := by omega
  omega

/-- A phase-eleven actual tail [a,6,2,5] has a≤7. The coefficients are
four genuine cap cells; no claim concerns a hypothetical shorter cap. -/
theorem returning_phase_eleven_six_head_bound
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hb : capCell k R 11 3=6)
    (hc : capCell k R 11 2=2)
    (hd : capCell k R 11 1=5) :
    capCell k R 11 4≤7 := by
  have impossible (ha : 8≤capCell k R 11 4) : False := by
    let Q := fun u => fullRow k R u
    let j := 4+(R 0).length
    let A := fun u i => cell (Q u) (j+i)
    let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
    let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
    have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
      existingPhaseElevenEdge k R hk h u
    have hlen (u : Nat) : (Q u).length=j+4 := by
      have hb := (existingPhaseElevenPorts u).1
      have hr := existingPhaseElevenWidth k R hk h u
      simp only [Q,fullRow,List.length_append,hb,hr,j] <;> omega
    have hcrop (u : Nat) (hu : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤18)) :
        (rightFrameAt u).targetLeft.length=0 := by
      have hc : u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=16 ∨ u=17 ∨ u=18 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hA (u i : Nat) : A u i≤18 :=
      existingPhaseElevenCellBound (Q u) (hedge u).1 (j+i)
    have hL (u i : Nat) : L u i≤1 :=
      existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
        (j+i) (low_in_le u)
    have hlow (u i : Nat) (hi : i≤3) :
        L u (i+1)=(A u i+L u i)/10 := by
      have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
        (by rw [hlen]; omega)
      simpa only [A,L,Nat.add_assoc] using hh
    have hhigh (u i : Nat) (hi : i≤3) :
        H u i=(A u i+H u (i+1))/10 := by
      have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
        (by rw [hlen]; omega)
      simpa only [A,H,Nat.add_assoc] using hh
    have hhighEnd (u : Nat) : H u 4=(rightFrameAt u).highIn := by
      change exitCarry ((Q u).drop (j+4)).reverse (rightFrameAt u).highIn=_
      rw [←hlen u,List.drop_length] <;> rfl
    have hlowEnd (u : Nat) : L u 4=exitCarry (Q u) (rightFrameAt u).lowIn := by
      change exitCarry ((Q u).take (j+4)) (rightFrameAt u).lowIn=_
      rw [←hlen u,List.take_length]
    have hlast (u : Nat) : (Q u).reverse.headD 0=A u 3 :=
      existingPhaseNineRefinementReverseHead (Q u) (j+3) (by rw [hlen] <;> omega)
    have hodd (u : Nat) (hu : u=11 ∨ u=13 ∨ u=17)
        (i : Nat) (hi : i≤3) :
        A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10 := by
      have hb : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤18) := by
        rcases hu with rfl | rfl | rfl <;> omega
      have hp : ¬u%2=0 := by
        rcases hu with rfl | rfl | rfl <;> omega
      have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
        (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
        (by rw [hcrop u hb]; omega) (by rw [hcrop u hb,Nat.sub_zero,hlen]; omega)
      simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
    have heven (u : Nat) (hu : u=12 ∨ u=14 ∨ u=16)
        (i : Nat) (hi : 1≤i) (hi3 : i≤3) :
        A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10 := by
      have hb : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤18) := by
        rcases hu with rfl | rfl | rfl <;> omega
      have hp : u%2=0 := by
        rcases hu with rfl | rfl | rfl <;> omega
      have hj : j+i-1=j+(i-1) := by omega
      have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
        (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
        (by rw [hcrop u hb]; omega) (by rw [hcrop u hb,Nat.sub_zero,hlen]; omega)
      simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_true,hj] using hs
    have crop15last : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10 := by
      have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
      have hp : ¬15%2=0 := by omega
      have hj : j+3-1=j+2 := by omega
      have hh : highAt (Q 15) (rightFrameAt 15).highIn (j+4)=0 := by
        change H 15 4=0
        rw [hhighEnd] <;> rfl
      have hs := right_cap_interior_step 15 (j+3) (Q 15) (Q 16)
        (hedge 15) (by dsimp [j]; omega) (by rw [hlen]; omega)
        (by rw [hc]; dsimp [j]; omega) (by rw [hc,hlen]; omega)
      simpa only [A,L,H,cell,hc,hj,hp,ite_false,Nat.add_assoc,hh,Nat.add_zero] using hs
    have crop15middle : A 16 1=
        (A 15 2+L 15 2)%10+(A 15 2+H 15 3)%10 := by
      have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
      have hp : ¬15%2=0 := by omega
      have hj : j+2-1=j+1 := by omega
      have hs := right_cap_interior_step 15 (j+2) (Q 15) (Q 16)
        (hedge 15) (by dsimp [j]; omega) (by rw [hlen]; omega)
        (by rw [hc]; dsimp [j]; omega) (by rw [hc,hlen]; omega)
      simpa only [A,L,H,cell,hc,hj,hp,ite_false,Nat.add_assoc] using hs
    have raw16 : A 16 3=10+L 15 4 := by
      have he : exitCarry (Q 15) (rightFrameAt 15).lowIn≤1 :=
        exit_bound (Q 15) (rightFrameAt 15).lowIn (low_in_le 15) (hedge 15).1
      have fhi : (rightFrameAt 15).highIn=0 := rfl
      have fl0 : (rightFrameAt 15).lowHead0=[5] := rfl
      have fl1 : (rightFrameAt 15).lowHead1=[6] := rfl
      have fh0 : (rightFrameAt 15).highLeft0=[] := rfl
      have fh1 : (rightFrameAt 15).highLeft1=[] := rfl
      have fr0 : (rightFrameAt 15).highRight0=[5] := rfl
      have fr1 : (rightFrameAt 15).highRight1=[5] := rfl
      have hpad : (if exitCarry (Q 15) (rightFrameAt 15).lowIn=0
          then (rightFrameAt 15).lowHead0 else (rightFrameAt 15).lowHead1)=
          [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] := by
        have hb : exitCarry (Q 15) (rightFrameAt 15).lowIn=0 ∨
            exitCarry (Q 15) (rightFrameAt 15).lowIn=1 := by omega
        rcases hb with hb | hb
        · simpa only [hb,ite_true,Nat.add_zero] using fl0
        · simpa only [hb,Nat.one_ne_zero,ite_false] using fl1
      have hwin : frameWindow (rightFrameAt 15) (Q 15)=
          window (Q 15) (rightFrameAt 15).lowIn 0
            [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] [] [5] := by
        simp only [frameWindow,hpad,fh0,fh1,fr0,fr1,fhi,ite_self]
      have hraw : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=
          10+exitCarry (Q 15) (rightFrameAt 15).lowIn := by
        rw [hwin]
        have hh := existingPhaseNineRefinementOddRaw (Q 15) (rightFrameAt 15).lowIn 0
          (5+exitCarry (Q 15) (rightFrameAt 15).lowIn) 5
        omega
      have hout := (hedge 15).2.2.1
      change frameWindow (rightFrameAt 15) (Q 15)=
        (rightFrameAt 15).targetLeft++Q 16++[] at hout
      have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
      have hj : (rightFrameAt 15).targetLeft.length+(j+3)=(Q 15).length := by
        rw [hc,hlen]
        omega
      have hm := existingPhaseElevenMiddleGet (rightFrameAt 15).targetLeft (Q 16) []
        (j+3) (by rw [hlen]; omega)
      rw [hj] at hm
      have hh := congrArg (fun W : List Nat => W.getD (Q 15).length 0) hout
      have ht : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=A 16 3 :=
        hh.trans hm
      rw [hlowEnd]
      exact ht.symm.trans hraw
    have term16 : 2=L 16 4+(A 16 3+1)%10 := by
      have ht := even_edge_last_output 16 (periodicRow (304*k) R 16) (Q 17)
        (by rw [existingPhaseElevenWidth k R hk h 16]; omega) (hedge 16)
        (by rfl) (by rfl) (by change (Q 16).length=(Q 17).length; rw [hlen,hlen])
      change 2=0+exitCarry (Q 16) (rightFrameAt 16).lowIn+
        ((Q 16).reverse.headD 0+1)%10 at ht
      simpa only [Nat.zero_add,←hlowEnd 16,hlast 16] using ht
    have term18 : 1=L 18 4+A 18 3%10 := by
      have ht := even_edge_last_output 18 (periodicRow (304*k) R 18) (Q 19)
        (by rw [existingPhaseElevenWidth k R hk h 18]; omega) (hedge 18)
        (by rfl) (by rfl) (by change (Q 18).length=(Q 19).length; rw [hlen,hlen])
      change 5=4+exitCarry (Q 18) (rightFrameAt 18).lowIn+
        ((Q 18).reverse.headD 0+0)%10 at ht
      simp only [Nat.add_zero,←hlowEnd 18,hlast 18] at ht
      omega
    have exit17 : L 17 4=0 := by
      rw [hlowEnd]
      exact existingPhaseNineRefinementOddExit (rightFrameAt 17) (Q 17) (Q 18) 2
        (low_in_le 17) (hedge 17) (by rw [hlen,hlen])
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have hcap (i : Nat) (hi : i≤3) : A 11 i=capCell k R 11 (4-i) := by
      have hb : (word 11).length=8 := (existingPhaseElevenPorts 11).1
      have hj : j+i=(word 11).length+((R 0).length-(4-i)) := by
        dsimp [j]
        omega
      change (word 11++periodicRow (304*k) R 11).getD (j+i) 0=
        (periodicRow (304*k) R 11).getD ((R 0).length-(4-i)) 0
      rw [hj]
      exact existingPhaseElevenAppendGet (word 11) (periodicRow (304*k) R 11)
        ((R 0).length-(4-i))
    have hc0 : A 11 0=capCell k R 11 4 := hcap 0 (by omega)
    have hc1 : A 11 1=capCell k R 11 3 := hcap 1 (by omega)
    have hc2 : A 11 2=capCell k R 11 2 := hcap 2 (by omega)
    have hc3 : A 11 3=capCell k R 11 1 := hcap 3 (by omega)
    have bound := phase_eleven_six_head_bound_scalar A L H hA hL hlow hhigh
      (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
      (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
      (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
      (by rw [hhighEnd] <;> rfl) hodd heven
      (by simpa only [hc1] using hb)
      (by simpa only [hc2] using hc) (by simpa only [hc3] using hd)
      raw16 crop15last crop15middle term16 term18 exit17
    omega
  apply Classical.byContradiction
  intro hn
  exact impossible (by omega)


/-- Necessary phase-nine fifth-last values and one additional entering carry.
The same actual tail [6,10,10,6] excludes12,13,16,17,18; value14 forces carry1.
The remaining values are not claimed to occur or to supply clock observations. -/
theorem returning_phase_nine_fifth_last_value_restriction
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    capCell k R 9 5≤15 ∧ capCell k R 9 5≠12 ∧ capCell k R 9 5≠13 ∧
    (capCell k R 9 5=14 → fifthLastLowAtNine k R=1) := by
  let Q := fun u => fullRow k R u
  let j := 4+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  let y := cell (Q 9) (j-1)
  let p := cell (Q 10) (j-1)
  let s9 := lowAt (Q 9) (rightFrameAt 9).lowIn (j-1)
  let s10 := lowAt (Q 10) (rightFrameAt 10).lowIn (j-1)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+4 := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr,j] <;> omega
  have hcap (u i : Nat) (hi : i≤3) : A u i=capCell k R u (4-i) := by
    have hb : (word u).length=8 := (existingPhaseElevenPorts u).1
    have hj : j+i=(word u).length+((R 0).length-(4-i)) := by
      dsimp [j]
      omega
    change (word u++periodicRow (304*k) R u).getD (j+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(4-i)) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
      ((R 0).length-(4-i))
  have hycap : y=capCell k R 9 5 := by
    have hb : (word 9).length=8 := (existingPhaseElevenPorts 9).1
    have hj : j-1=(word 9).length+((R 0).length-5) := by
      dsimp [j]
      omega
    change (word 9++periodicRow (304*k) R 9).getD (j-1) 0=
      (periodicRow (304*k) R 9).getD ((R 0).length-5) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word 9) (periodicRow (304*k) R 9)
      ((R 0).length-5)
  have hs9cap : s9=fifthLastLowAtNine k R := by
    have hj : j-1=3+(R 0).length := by dsimp [j]; omega
    change lowAt (Q 9) (rightFrameAt 9).lowIn (j-1)=
      lowAt (Q 9) (rightFrameAt 9).lowIn (3+(R 0).length)
    rw [hj]
  have start : A 9 0=6 ∧ A 9 1=10 ∧ A 9 2=10 ∧ A 9 3=6 := by
    have h0 : A 9 0=capCell k R 9 4 := hcap 9 0 (by omega)
    have h1 : A 9 1=capCell k R 9 3 := hcap 9 1 (by omega)
    have h2 : A 9 2=capCell k R 9 2 := hcap 9 2 (by omega)
    have h3 : A 9 3=capCell k R 9 1 := hcap 9 3 (by omega)
    omega
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hybound : y≤18 :=
    existingPhaseElevenCellBound (Q 9) (hedge 9).1 (j-1)
  have hs9 : s9≤1 :=
    existingPhaseElevenLowBound (Q 9) (hedge 9).1 (rightFrameAt 9).lowIn
      (j-1) (low_in_le 9)
  have hs10 : s10≤1 :=
    existingPhaseElevenLowBound (Q 10) (hedge 10).1 (rightFrameAt 10).lowIn
      (j-1) (low_in_le 10)
  have hlow (u i : Nat) (hi : i≤3) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤3) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 4=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+4)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length] <;> rfl
  have h9 : H 9 4=0 := by rw [hhighEnd] <;> rfl
  have h10 : H 10 4=1 := by rw [hhighEnd] <;> rfl
  have inlet9 : L 9 0=(y+s9)/10 := by
    have hh := existingPhaseElevenLowSucc (Q 9) (rightFrameAt 9).lowIn (j-1)
      (by rw [hlen]; dsimp [j]; omega)
    have hj : j-1+1=j := by dsimp [j]; omega
    simpa only [L,y,s9,hj,Nat.add_zero] using hh
  have inlet10 : L 10 0=(p+s10)/10 := by
    have hh := existingPhaseElevenLowSucc (Q 10) (rightFrameAt 10).lowIn (j-1)
      (by rw [hlen]; dsimp [j]; omega)
    have hj : j-1+1=j := by dsimp [j]; omega
    simpa only [L,p,s10,hj,Nat.add_zero] using hh
  have predecessor9 : p=(y+s9)%10+(y+H 9 0)%10 := by
    have hc : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hp : ¬9%2=0 := by omega
    have hj : j-1+1=j := by dsimp [j]; omega
    have hs := right_cap_interior_step 9 (j-1) (Q 9) (Q 10)
      (hedge 9) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [p,y,s9,H,cell,hc,Nat.sub_zero,hp,ite_false,hj,Nat.add_zero] using hs
  have hodd9 (i : Nat) (hi : i≤3) :
      A 10 i=(A 9 i+L 9 i)%10+(A 9 i+H 9 (i+1))%10 := by
    have hc : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hp : ¬9%2=0 := by omega
    have hs := right_cap_interior_step 9 (j+i) (Q 9) (Q 10)
      (hedge 9) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
  have edge100 : A 11 0=(A 10 0+L 10 0)%10+(p+H 10 0)%10 := by
    have hc : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hp : 10%2=0 := by omega
    have hs := right_cap_interior_step 10 j (Q 10) (Q 11)
      (hedge 10) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,p,cell,hc,Nat.sub_zero,Nat.add_zero,hp,ite_true] using hs
  have heven10 (i : Nat) (hi : 1≤i) (hi3 : i≤3) :
      A 11 i=(A 10 i+L 10 i)%10+(A 10 (i-1)+H 10 i)%10 := by
    have hc : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hp : 10%2=0 := by omega
    have hj : j+i-1=j+(i-1) := by omega
    have hs := right_cap_interior_step 10 (j+i) (Q 10) (Q 11)
      (hedge 10) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_true,hj] using hs
  have l90 := hL 9 0
  have l91 := hL 9 1
  have l92 := hL 9 2
  have l93 := hL 9 3
  have lo90 : L 9 1=(A 9 0+L 9 0)/10 := hlow 9 0 (by omega)
  have lo91 : L 9 2=(A 9 1+L 9 1)/10 := hlow 9 1 (by omega)
  have lo92 : L 9 3=(A 9 2+L 9 2)/10 := hlow 9 2 (by omega)
  have hi90 : H 9 0=(A 9 0+H 9 1)/10 := hhigh 9 0 (by omega)
  have hi91 : H 9 1=(A 9 1+H 9 2)/10 := hhigh 9 1 (by omega)
  have hi92 : H 9 2=(A 9 2+H 9 3)/10 := hhigh 9 2 (by omega)
  have hi93 : H 9 3=(A 9 3+H 9 4)/10 := hhigh 9 3 (by omega)
  have od90 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+H 9 1)%10 := hodd9 0 (by omega)
  have od91 : A 10 1=(A 9 1+L 9 1)%10+(A 9 1+H 9 2)%10 := hodd9 1 (by omega)
  have od92 : A 10 2=(A 9 2+L 9 2)%10+(A 9 2+H 9 3)%10 := hodd9 2 (by omega)
  have od93 : A 10 3=(A 9 3+L 9 3)%10+(A 9 3+H 9 4)%10 := hodd9 3 (by omega)
  have l100 := hL 10 0
  have l101 := hL 10 1
  have l102 := hL 10 2
  have l103 := hL 10 3
  have lo100 : L 10 1=(A 10 0+L 10 0)/10 := hlow 10 0 (by omega)
  have lo101 : L 10 2=(A 10 1+L 10 1)/10 := hlow 10 1 (by omega)
  have lo102 : L 10 3=(A 10 2+L 10 2)/10 := hlow 10 2 (by omega)
  have hi100 : H 10 0=(A 10 0+H 10 1)/10 := hhigh 10 0 (by omega)
  have hi101 : H 10 1=(A 10 1+H 10 2)/10 := hhigh 10 1 (by omega)
  have hi102 : H 10 2=(A 10 2+H 10 3)/10 := hhigh 10 2 (by omega)
  have hi103 : H 10 3=(A 10 3+H 10 4)/10 := hhigh 10 3 (by omega)
  have ev101 : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+H 10 1)%10 := heven10 1 (by omega) (by omega)
  have ev102 : A 11 2=(A 10 2+L 10 2)%10+(A 10 1+H 10 2)%10 := heven10 2 (by omega) (by omega)
  have ev103 : A 11 3=(A 10 3+L 10 3)%10+(A 10 2+H 10 3)%10 := heven10 3 (by omega) (by omega)
  have c0 : A 11 0=capCell k R 11 4 := hcap 11 0 (by omega)
  have c1 : A 11 1=capCell k R 11 3 := hcap 11 1 (by omega)
  have c2 : A 11 2=capCell k R 11 2 := hcap 11 2 (by omega)
  have c3 : A 11 3=capCell k R 11 1 := hcap 11 3 (by omega)
  have impossible
      (hbad : (y=12 ∨ y=13 ∨ y=16 ∨ y=17 ∨ y=18) ∨ (y=14 ∧ s9=0)) :
      False := by
    have row10 : A 10 0=14 ∧ A 10 1=1 ∧ A 10 2=1 ∧
        A 10 3=13 ∧ ((4≤p ∧ p≤8) ∨ (12≤p ∧ p≤17)) := by
      rcases hbad with hvalues | hfourteen
      · rcases hvalues with hh | hh | hh | hh | hh <;> omega
      · omega
    have row11 : 8≤A 11 0 ∧ A 11 1=6 ∧ A 11 2=2 ∧ A 11 3=5 := by
      rcases row10.2.2.2.2 with hp | hp <;> omega
    have headBound := returning_phase_eleven_six_head_bound k R hk h (by omega)
      (by omega) (by omega) (by omega)
    omega
  have noValues : ¬(y=12 ∨ y=13 ∨ y=16 ∨ y=17 ∨ y=18) :=
    fun hh => impossible (Or.inl hh)
  refine ⟨?_,?_,?_,?_⟩
  · omega
  · omega
  · omega
  · intro hy
    have hy' : y=14 := hycap.trans hy
    have hs : s9=1 := by
      apply Classical.byContradiction
      intro hn
      have hz : s9=0 := by omega
      exact impossible (Or.inr ⟨hy',hz⟩)
    exact hs9cap.symm.trans hs

/-- A later actual terminal pair restricts the phase-seventeen penult.
The two branches preserve the actual phase-seventeen last cell and carry. -/
private theorem phase_seventeen_penult_twenty_fiber
    (A L H : Nat → Nat → Nat)
    (hA : ∀ u i, A u i≤18) (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤3 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤3 → H u i=(A u i+H u (i+1))/10)
    (h17 : H 17 4=0) (h18 : H 18 4=0) (h19 : H 19 4=0)
    (odd172 : A 18 2=(A 17 2+L 17 2)%10+(A 17 2+H 17 3)%10)
    (odd173 : A 18 3=(A 17 3+L 17 3)%10+(A 17 3+H 17 4)%10)
    (even183 : A 19 3=(A 18 3+L 18 3)%10+(A 18 2+H 18 3)%10)
    (odd193 : A 20 3=(A 19 3+L 19 3)%10+(A 19 3+H 19 4)%10)
    (term20 : 5=L 20 4+(A 20 3+1)%10)
    (exit19 : L 19 4=0)
    (tail17 : (A 17 3=0 ∧ L 17 3=1) ∨ (A 17 3=5 ∧ L 17 3=0)) :
    (A 17 3=0 → A 17 2=10 ∨ A 17 2=12 ∨ A 17 2=15 ∨ A 17 2=17) ∧
    (A 17 3=5 → A 17 2=0 ∨ A 17 2=2 ∨ A 17 2=5 ∨ A 17 2=7) := by
  have lo203 : L 20 4=(A 20 3+L 20 3)/10 := hlow 20 3 (by omega)
  have fiber20 := terminal_fiber 5 1 (A 20 3) (L 20 3)
    (by omega) (hA 20 3) (hL 20 3) (by omega)
  have last20 : A 20 3=4 ∨ A 20 3=13 := by
    simpa [terminalBase] using fiber20.2
  have lo193 : L 19 4=(A 19 3+L 19 3)/10 := hlow 19 3 (by omega)
  have l193 := hL 19 3
  have small19 : A 19 3+L 19 3<10 := by omega
  have last19 : A 19 3=2 ∨ A 19 3=6 := by
    rcases last20 with hf | ht <;> omega
  have lo172 : L 17 3=(A 17 2+L 17 2)/10 := hlow 17 2 (by omega)
  have hi173 : H 17 3=(A 17 3+H 17 4)/10 := hhigh 17 3 (by omega)
  have lo182 : L 18 3=(A 18 2+L 18 2)/10 := hlow 18 2 (by omega)
  have hi183 : H 18 3=(A 18 3+H 18 4)/10 := hhigh 18 3 (by omega)
  have l172 := hL 17 2
  have l182 := hL 18 2
  have l183 := hL 18 3
  have a172 := hA 17 2
  constructor
  · intro hz
    have inlet17 : L 17 3=1 := by omega
    have last18 : A 18 3=1 := by omega
    have reduced19 : A 19 3=1+(A 18 2+L 18 2)/10+A 18 2%10 := by
      omega
    have penult18 : A 18 2=1 ∨ A 18 2=5 ∨ A 18 2=10 ∨ A 18 2=14 := by
      rcases last19 with ht | hs
      · have ff := terminal_fiber 1 0 (A 18 2) (L 18 2)
          (by omega) (hA 18 2) l182 (by omega)
        have hf : A 18 2=1 ∨ A 18 2=10 := by
          simpa [terminalBase] using ff.2
        omega
      · have ff := terminal_fiber 5 0 (A 18 2) (L 18 2)
          (by omega) (hA 18 2) l182 (by omega)
        have hf : A 18 2=5 ∨ A 18 2=14 := by
          simpa [terminalBase] using ff.2
        omega
    rcases penult18 with ho | hf | ht | hfour <;> omega
  · intro hf
    have inlet17 : L 17 3=0 := by omega
    have last18 : A 18 3=10 := by omega
    have reduced19 : A 19 3=(A 18 2+L 18 2)/10+(A 18 2+1)%10 := by
      omega
    have penult18 : A 18 2=1 ∨ A 18 2=5 ∨ A 18 2=10 ∨ A 18 2=14 := by
      rcases last19 with ht | hs
      · have ff := terminal_fiber 2 1 (A 18 2) (L 18 2)
          (by omega) (hA 18 2) l182 (by omega)
        have hx : A 18 2=1 ∨ A 18 2=10 := by
          simpa [terminalBase] using ff.2
        omega
      · have ff := terminal_fiber 6 1 (A 18 2) (L 18 2)
          (by omega) (hA 18 2) l182 (by omega)
        have hx : A 18 2=5 ∨ A 18 2=14 := by
          simpa [terminalBase] using ff.2
        omega
    rcases penult18 with ho | hf | ht | hfour <;> omega

private theorem phase_eleven_twenty_scalar
    (A L H : Nat → Nat → Nat)
    (hA : ∀ u i, A u i≤18) (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤3 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤3 → H u i=(A u i+H u (i+1))/10)
    (h11 : H 11 4=0) (h12 : H 12 4=1) (h13 : H 13 4=0)
    (h14 : H 14 4=0) (h15 : H 15 4=0)
    (h16 : H 16 4=1) (h17 : H 17 4=0)
    (h18 : H 18 4=0) (h19 : H 19 4=0)
    (hodd : ∀ u, u=11 ∨ u=13 ∨ u=17 ∨ u=19 → ∀ i, i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10)
    (heven : ∀ u, u=12 ∨ u=14 ∨ u=16 ∨ u=18 → ∀ i, 1≤i → i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10)
    (hc : A 11 2=2) (hd : A 11 3=5)
    (small : A 11 1=6 → A 11 0≤7)
    (raw16 : A 16 3=10+L 15 4)
    (crop15last : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10)
    (crop15middle : A 16 1=
      (A 15 2+L 15 2)%10+(A 15 2+H 15 3)%10)
    (term16 : 2=L 16 4+(A 16 3+1)%10)
    (term18 : 1=L 18 4+A 18 3%10)
    (exit17 : L 17 4=0)
    (term20 : 5=L 20 4+(A 20 3+1)%10) (exit19 : L 19 4=0) :
    (A 11 1=5 → A 11 0≠12) ∧
    (A 11 1=6 →
      (A 11 0=0 ∧ L 11 0=0) ∨ (A 11 0=2 ∧ L 11 0=0) ∨
      (A 11 0=4 ∧ L 11 0=1) ∨ (A 11 0=6 ∧ L 11 0=1)) := by
  have late := existingPhaseNineRefinementLateFibers A L H hA hL hlow hhigh h16 h17
    (heven 16 (Or.inr (Or.inr (Or.inl rfl))) 3 (by omega) (by omega))
    (hodd 17 (Or.inr (Or.inr (Or.inl rfl))) 3 (by omega))
    raw16 term16 term18 exit17
  have later := phase_seventeen_penult_twenty_fiber A L H hA hL hlow hhigh
    h17 h18 h19
    (hodd 17 (Or.inr (Or.inr (Or.inl rfl))) 2 (by omega))
    (hodd 17 (Or.inr (Or.inr (Or.inl rfl))) 3 (by omega))
    (heven 18 (Or.inr (Or.inr (Or.inr rfl))) 3 (by omega) (by omega))
    (hodd 19 (Or.inr (Or.inr (Or.inr rfl))) 3 (by omega))
    term20 exit19 late.2.2.1
  have l110 := hL 11 0
  have l111 := hL 11 1
  have l112 := hL 11 2
  have l113 := hL 11 3
  have lo110 : L 11 1=(A 11 0+L 11 0)/10 := hlow 11 0 (by omega)
  have lo111 : L 11 2=(A 11 1+L 11 1)/10 := hlow 11 1 (by omega)
  have lo112 : L 11 3=(A 11 2+L 11 2)/10 := hlow 11 2 (by omega)
  have hi111 : H 11 1=(A 11 1+H 11 2)/10 := hhigh 11 1 (by omega)
  have hi112 : H 11 2=(A 11 2+H 11 3)/10 := hhigh 11 2 (by omega)
  have hi113 : H 11 3=(A 11 3+H 11 4)/10 := hhigh 11 3 (by omega)
  have od110 : A 12 0=(A 11 0+L 11 0)%10+(A 11 0+H 11 1)%10 := hodd 11 (Or.inl rfl) 0 (by omega)
  have od111 : A 12 1=(A 11 1+L 11 1)%10+(A 11 1+H 11 2)%10 := hodd 11 (Or.inl rfl) 1 (by omega)
  have od112 : A 12 2=(A 11 2+L 11 2)%10+(A 11 2+H 11 3)%10 := hodd 11 (Or.inl rfl) 2 (by omega)
  have od113 : A 12 3=(A 11 3+L 11 3)%10+(A 11 3+H 11 4)%10 := hodd 11 (Or.inl rfl) 3 (by omega)
  have l120 := hL 12 0
  have l121 := hL 12 1
  have l122 := hL 12 2
  have l123 := hL 12 3
  have lo120 : L 12 1=(A 12 0+L 12 0)/10 := hlow 12 0 (by omega)
  have lo121 : L 12 2=(A 12 1+L 12 1)/10 := hlow 12 1 (by omega)
  have lo122 : L 12 3=(A 12 2+L 12 2)/10 := hlow 12 2 (by omega)
  have hi121 : H 12 1=(A 12 1+H 12 2)/10 := hhigh 12 1 (by omega)
  have hi122 : H 12 2=(A 12 2+H 12 3)/10 := hhigh 12 2 (by omega)
  have hi123 : H 12 3=(A 12 3+H 12 4)/10 := hhigh 12 3 (by omega)
  have ev121 : A 13 1=(A 12 1+L 12 1)%10+(A 12 0+H 12 1)%10 := heven 12 (Or.inl rfl) 1 (by omega) (by omega)
  have ev122 : A 13 2=(A 12 2+L 12 2)%10+(A 12 1+H 12 2)%10 := heven 12 (Or.inl rfl) 2 (by omega) (by omega)
  have ev123 : A 13 3=(A 12 3+L 12 3)%10+(A 12 2+H 12 3)%10 := heven 12 (Or.inl rfl) 3 (by omega) (by omega)
  have l131 := hL 13 1
  have l132 := hL 13 2
  have l133 := hL 13 3
  have lo131 : L 13 2=(A 13 1+L 13 1)/10 := hlow 13 1 (by omega)
  have lo132 : L 13 3=(A 13 2+L 13 2)/10 := hlow 13 2 (by omega)
  have hi132 : H 13 2=(A 13 2+H 13 3)/10 := hhigh 13 2 (by omega)
  have hi133 : H 13 3=(A 13 3+H 13 4)/10 := hhigh 13 3 (by omega)
  have od132 : A 14 2=(A 13 2+L 13 2)%10+(A 13 2+H 13 3)%10 := hodd 13 (Or.inr (Or.inl rfl)) 2 (by omega)
  have od133 : A 14 3=(A 13 3+L 13 3)%10+(A 13 3+H 13 4)%10 := hodd 13 (Or.inr (Or.inl rfl)) 3 (by omega)
  have l142 := hL 14 2
  have l143 := hL 14 3
  have lo142 : L 14 3=(A 14 2+L 14 2)/10 := hlow 14 2 (by omega)
  have hi143 : H 14 3=(A 14 3+H 14 4)/10 := hhigh 14 3 (by omega)
  have ev143 : A 15 3=(A 14 3+L 14 3)%10+(A 14 2+H 14 3)%10 := heven 14 (Or.inr (Or.inl rfl)) 3 (by omega) (by omega)
  have l153 := hL 15 3
  have lo153 : L 15 4=(A 15 3+L 15 3)/10 := hlow 15 3 (by omega)
  have lowExit15 : L 15 4=0 := late.2.1

  have od131 : A 14 1=(A 13 1+L 13 1)%10+(A 13 1+H 13 2)%10 := hodd 13 (Or.inr (Or.inl rfl)) 1 (by omega)
  have l141 := hL 14 1
  have lo141 : L 14 2=(A 14 1+L 14 1)/10 := hlow 14 1 (by omega)
  have hi142 : H 14 2=(A 14 2+H 14 3)/10 := hhigh 14 2 (by omega)
  have ev142 : A 15 2=(A 14 2+L 14 2)%10+(A 14 1+H 14 2)%10 := heven 14 (Or.inr (Or.inl rfl)) 2 (by omega) (by omega)
  have l152 := hL 15 2
  have lo152 : L 15 3=(A 15 2+L 15 2)/10 := hlow 15 2 (by omega)
  have hi153 : H 15 3=(A 15 3+H 15 4)/10 := hhigh 15 3 (by omega)
  have l161 := hL 16 1
  have l162 := hL 16 2
  have l163 := hL 16 3
  have lo161 : L 16 2=(A 16 1+L 16 1)/10 := hlow 16 1 (by omega)
  have lo162 : L 16 3=(A 16 2+L 16 2)/10 := hlow 16 2 (by omega)
  have hi162 : H 16 2=(A 16 2+H 16 3)/10 := hhigh 16 2 (by omega)
  have hi163 : H 16 3=(A 16 3+H 16 4)/10 := hhigh 16 3 (by omega)
  have ev162 : A 17 2=(A 16 2+L 16 2)%10+(A 16 1+H 16 2)%10 := heven 16 (Or.inr (Or.inr (Or.inl rfl))) 2 (by omega) (by omega)
  have ev163 : A 17 3=(A 16 3+L 16 3)%10+(A 16 2+H 16 3)%10 := heven 16 (Or.inr (Or.inr (Or.inl rfl))) 3 (by omega) (by omega)
  have a120 := hA 12 0
  have a141 := hA 14 1
  constructor
  · intro hb ha
    have q11 : L 11 1=1 := by omega
    have row12 :
        A 12 0=4+L 11 0 ∧ A 12 1=11 ∧ A 12 2=4 ∧ A 12 3=10 := by omega
    have firstCarry12 : L 12 1=0 := by omega
    have row13 :
        A 13 1=6+L 11 0 ∧ A 13 2=6 ∧ A 13 3=5 := by omega
    have row14 : A 14 2=12+L 13 2 ∧ A 14 3=10 := by omega
    have last15 : A 15 3=4+L 13 2 := by omega
    have noWrap15 : A 15 3+L 15 3<10 := by omega
    have middle16 : A 16 2=2*A 15 3+L 15 3 := by omega
    have forced : L 13 2=0 ∧ A 15 3=4 ∧ L 15 3=1 ∧ A 16 2=9 := by
      rcases late.2.2.2 with hf | hn | ht <;> omega
    have second14 : A 14 1=2*A 13 1+L 13 1 := by omega
    have second14Bounds : 12≤A 14 1 ∧ A 14 1≤15 := by omega
    have secondCarry14 : L 14 2=1 := by omega
    have second15 : A 15 2=3+(A 14 1+1)%10 := by omega
    have second15Upper : A 15 2≤9 := by omega
    have forced15 : A 15 2=9 ∧ L 15 2=1 := by omega
    have first16 : A 16 1=9 := by omega
    have last17 : A 17 3=0 := by
      rcases late.2.2.1 with hz | hf <;> omega
    have penult17 := later.1 last17
    have carry16 : L 16 2=0 ∨ L 16 2=1 := by omega
    rcases carry16 with hz | ho <;>
      rcases penult17 with ht | htw | hf | hs <;> omega
  · intro hb
    have small11 := small hb
    have row12 :
        A 12 0=(A 11 0+L 11 0)%10+A 11 0%10 ∧
        A 12 1=12+L 11 1 ∧ A 12 2=4 ∧ A 12 3=10 := by omega
    have row13 :
        A 13 1=2+L 11 1+L 12 1+(A 12 0+1)%10 ∧
        A 13 2=7+L 11 1 ∧ A 13 3=5 := by omega
    have row14 : A 14 2=14+2*L 11 1+L 13 2 ∧ A 14 3=10 := by omega
    have last15 : A 15 3=6+2*L 11 1+L 13 2 := by omega
    have last15Bounds : 6≤A 15 3 ∧ A 15 3≤9 := by omega
    have noWrap15 : A 15 3+L 15 3<10 := by omega
    have middle16 : A 16 2=2*A 15 3+L 15 3 := by omega
    have forced : L 11 1=0 ∧ L 13 2=0 ∧ A 15 3=6 ∧
        L 15 3=1 ∧ A 16 2=13 := by
      rcases late.2.2.2 with hf | hn | ht <;> omega
    have second14 : A 14 1=2*A 13 1+L 13 1 := by omega
    have second15 : A 15 2=4+L 14 2+(A 14 1+1)%10 := by omega
    have second15Bounds : 9≤A 15 2 ∧ A 15 2≤14 := by omega
    have first16Upper : A 16 1≤9 := by
      by_cases hsmall : A 15 2<10 <;> omega
    have last17 : A 17 3=5 := by omega
    have penult17 := later.2 last17
    have penult17Eq : A 17 2=3+L 16 2+(A 16 1+1)%10 := by omega
    have first16 : A 16 1=1 ∨ A 16 1=3 := by
      by_cases hn : A 16 1=9
      · rcases penult17 with hz | ht | hf | hs <;> omega
      · have carry16 : L 16 2=0 := by omega
        rcases penult17 with hz | ht | hf | hs <;> omega
    have forced15 : (A 15 2=10 ∨ A 15 2=11) ∧ L 15 2=1 := by
      rcases first16 with ho | ht <;> omega
    have second14Values : A 14 1=5 ∨ A 14 1=6 ∨ A 14 1=14 ∨ A 14 1=15 := by
      rcases forced15.1 with ht | he
      · have ff := terminal_fiber 6 1 (A 14 1) (L 14 1)
          (by omega) a141 l141 (by omega)
        have hf : A 14 1=5 ∨ A 14 1=14 := by
          simpa [terminalBase] using ff.2
        omega
      · have ff := terminal_fiber 7 1 (A 14 1) (L 14 1)
          (by omega) a141 l141 (by omega)
        have hf : A 14 1=6 ∨ A 14 1=15 := by
          simpa [terminalBase] using ff.2
        omega
    have second13 : A 13 1=2 ∨ A 13 1=3 ∨ A 13 1=7 := by
      rcases second14Values with hf | hs | hfour | hfif <;> omega
    have first12 : A 12 0=2*A 11 0+L 11 0 := by omega
    have first12Values : A 12 0=0 ∨ A 12 0=4 ∨ A 12 0=9 ∨ A 12 0=13 := by
      rcases second13 with ht | hthree | hs
      · have ff := terminal_fiber 0 1 (A 12 0) (L 12 0)
          (by omega) a120 l120 (by omega)
        have hf : A 12 0=0 ∨ A 12 0=9 := by
          simpa [terminalBase] using ff.2
        omega
      · have ff := terminal_fiber 1 1 (A 12 0) (L 12 0)
          (by omega) a120 l120 (by omega)
        have hf : A 12 0=0 ∨ A 12 0=9 := by
          simpa [terminalBase] using ff.2
        omega
      · have ff := terminal_fiber 5 1 (A 12 0) (L 12 0)
          (by omega) a120 l120 (by omega)
        have hf : A 12 0=4 ∨ A 12 0=13 := by
          simpa [terminalBase] using ff.2
        omega
    rcases first12Values with hz | hf | hn | ht <;> omega

/-- The genuine forward carry entering the phase-eleven fourth-last cap cell. -/
def fourthLastLowAtEleven (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (4+(R 0).length)

/-- The actual history through phase20 gives two further phase-eleven restrictions.
The entering carry in the second clause is the same physical prefix carry. -/
theorem returning_phase_eleven_late_twenty_restrictions
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hc : capCell k R 11 2=2) (hd : capCell k R 11 1=5) :
    (capCell k R 11 3=5 → capCell k R 11 4≠12) ∧
    (capCell k R 11 3=6 →
      (capCell k R 11 4=0 ∧ fourthLastLowAtEleven k R=0) ∨
      (capCell k R 11 4=2 ∧ fourthLastLowAtEleven k R=0) ∨
      (capCell k R 11 4=4 ∧ fourthLastLowAtEleven k R=1) ∨
      (capCell k R 11 4=6 ∧ fourthLastLowAtEleven k R=1)) := by
  let Q := fun u => fullRow k R u
  let j := 4+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+4 := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr,j] <;> omega
  have hcrop (u : Nat) (hu : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤20)) :
      (rightFrameAt u).targetLeft.length=0 := by
    have hc : u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=16 ∨ u=17 ∨ u=18 ∨ u=19 ∨ u=20 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hA (u i : Nat) : A u i≤18 :=
    existingPhaseElevenCellBound (Q u) (hedge u).1 (j+i)
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hlow (u i : Nat) (hi : i≤3) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤3) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 4=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+4)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length] <;> rfl
  have hlowEnd (u : Nat) : L u 4=exitCarry (Q u) (rightFrameAt u).lowIn := by
    change exitCarry ((Q u).take (j+4)) (rightFrameAt u).lowIn=_
    rw [←hlen u,List.take_length]
  have hlast (u : Nat) : (Q u).reverse.headD 0=A u 3 :=
    existingPhaseNineRefinementReverseHead (Q u) (j+3) (by rw [hlen] <;> omega)
  have hodd (u : Nat) (hu : u=11 ∨ u=13 ∨ u=17 ∨ u=19)
      (i : Nat) (hi : i≤3) :
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10 := by
    have hb : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤20) := by
      rcases hu with rfl | rfl | rfl | rfl <;> omega
    have hp : ¬u%2=0 := by
      rcases hu with rfl | rfl | rfl | rfl <;> omega
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hcrop u hb]; omega) (by rw [hcrop u hb,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
  have heven (u : Nat) (hu : u=12 ∨ u=14 ∨ u=16 ∨ u=18)
      (i : Nat) (hi : 1≤i) (hi3 : i≤3) :
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10 := by
    have hb : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤20) := by
      rcases hu with rfl | rfl | rfl | rfl <;> omega
    have hp : u%2=0 := by
      rcases hu with rfl | rfl | rfl | rfl <;> omega
    have hj : j+i-1=j+(i-1) := by omega
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hcrop u hb]; omega) (by rw [hcrop u hb,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_true,hj] using hs
  have crop15last : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10 := by
    have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
    have hp : ¬15%2=0 := by omega
    have hj : j+3-1=j+2 := by omega
    have hh : highAt (Q 15) (rightFrameAt 15).highIn (j+4)=0 := by
      change H 15 4=0
      rw [hhighEnd] <;> rfl
    have hs := right_cap_interior_step 15 (j+3) (Q 15) (Q 16)
      (hedge 15) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; dsimp [j]; omega) (by rw [hc,hlen]; omega)
    simpa only [A,L,H,cell,hc,hj,hp,ite_false,Nat.add_assoc,hh,Nat.add_zero] using hs
  have crop15middle : A 16 1=
      (A 15 2+L 15 2)%10+(A 15 2+H 15 3)%10 := by
    have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
    have hp : ¬15%2=0 := by omega
    have hj : j+2-1=j+1 := by omega
    have hs := right_cap_interior_step 15 (j+2) (Q 15) (Q 16)
      (hedge 15) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; dsimp [j]; omega) (by rw [hc,hlen]; omega)
    simpa only [A,L,H,cell,hc,hj,hp,ite_false,Nat.add_assoc] using hs
  have raw16 : A 16 3=10+L 15 4 := by
    have he : exitCarry (Q 15) (rightFrameAt 15).lowIn≤1 :=
      exit_bound (Q 15) (rightFrameAt 15).lowIn (low_in_le 15) (hedge 15).1
    have fhi : (rightFrameAt 15).highIn=0 := rfl
    have fl0 : (rightFrameAt 15).lowHead0=[5] := rfl
    have fl1 : (rightFrameAt 15).lowHead1=[6] := rfl
    have fh0 : (rightFrameAt 15).highLeft0=[] := rfl
    have fh1 : (rightFrameAt 15).highLeft1=[] := rfl
    have fr0 : (rightFrameAt 15).highRight0=[5] := rfl
    have fr1 : (rightFrameAt 15).highRight1=[5] := rfl
    have hpad : (if exitCarry (Q 15) (rightFrameAt 15).lowIn=0
        then (rightFrameAt 15).lowHead0 else (rightFrameAt 15).lowHead1)=
        [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] := by
      have hb : exitCarry (Q 15) (rightFrameAt 15).lowIn=0 ∨
          exitCarry (Q 15) (rightFrameAt 15).lowIn=1 := by omega
      rcases hb with hb | hb
      · simpa only [hb,ite_true,Nat.add_zero] using fl0
      · simpa only [hb,Nat.one_ne_zero,ite_false] using fl1
    have hwin : frameWindow (rightFrameAt 15) (Q 15)=
        window (Q 15) (rightFrameAt 15).lowIn 0
          [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] [] [5] := by
      simp only [frameWindow,hpad,fh0,fh1,fr0,fr1,fhi,ite_self]
    have hraw : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=
        10+exitCarry (Q 15) (rightFrameAt 15).lowIn := by
      rw [hwin]
      have hh := existingPhaseNineRefinementOddRaw (Q 15) (rightFrameAt 15).lowIn 0
        (5+exitCarry (Q 15) (rightFrameAt 15).lowIn) 5
      omega
    have hout := (hedge 15).2.2.1
    change frameWindow (rightFrameAt 15) (Q 15)=
      (rightFrameAt 15).targetLeft++Q 16++[] at hout
    have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
    have hj : (rightFrameAt 15).targetLeft.length+(j+3)=(Q 15).length := by
      rw [hc,hlen]
      omega
    have hm := existingPhaseElevenMiddleGet (rightFrameAt 15).targetLeft (Q 16) []
      (j+3) (by rw [hlen]; omega)
    rw [hj] at hm
    have hh := congrArg (fun W : List Nat => W.getD (Q 15).length 0) hout
    have ht : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=A 16 3 :=
      hh.trans hm
    rw [hlowEnd]
    exact ht.symm.trans hraw
  have term16 : 2=L 16 4+(A 16 3+1)%10 := by
    have ht := even_edge_last_output 16 (periodicRow (304*k) R 16) (Q 17)
      (by rw [existingPhaseElevenWidth k R hk h 16]; omega) (hedge 16)
      (by rfl) (by rfl) (by change (Q 16).length=(Q 17).length; rw [hlen,hlen])
    change 2=0+exitCarry (Q 16) (rightFrameAt 16).lowIn+
      ((Q 16).reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add,←hlowEnd 16,hlast 16] using ht
  have term18 : 1=L 18 4+A 18 3%10 := by
    have ht := even_edge_last_output 18 (periodicRow (304*k) R 18) (Q 19)
      (by rw [existingPhaseElevenWidth k R hk h 18]; omega) (hedge 18)
      (by rfl) (by rfl) (by change (Q 18).length=(Q 19).length; rw [hlen,hlen])
    change 5=4+exitCarry (Q 18) (rightFrameAt 18).lowIn+
      ((Q 18).reverse.headD 0+0)%10 at ht
    simp only [Nat.add_zero,←hlowEnd 18,hlast 18] at ht
    omega
  have exit17 : L 17 4=0 := by
    rw [hlowEnd]
    exact existingPhaseNineRefinementOddExit (rightFrameAt 17) (Q 17) (Q 18) 2
      (low_in_le 17) (hedge 17) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have term20 : 5=L 20 4+(A 20 3+1)%10 := by
    have ht := even_edge_last_output 20 (periodicRow (304*k) R 20) (Q 21)
      (by rw [existingPhaseElevenWidth k R hk h 20]; omega) (hedge 20)
      (by rfl) (by rfl) (by change (Q 20).length=(Q 21).length; rw [hlen,hlen])
    change 5=0+exitCarry (Q 20) (rightFrameAt 20).lowIn+
      ((Q 20).reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add,←hlowEnd 20,hlast 20] using ht
  have exit19 : L 19 4=0 := by
    rw [hlowEnd]
    exact existingPhaseNineRefinementOddExit (rightFrameAt 19) (Q 19) (Q 20) 5
      (low_in_le 19) (hedge 19) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hcap (i : Nat) (hi : i≤3) : A 11 i=capCell k R 11 (4-i) := by
    have hb : (word 11).length=8 := (existingPhaseElevenPorts 11).1
    have hj : j+i=(word 11).length+((R 0).length-(4-i)) := by
      dsimp [j]
      omega
    change (word 11++periodicRow (304*k) R 11).getD (j+i) 0=
      (periodicRow (304*k) R 11).getD ((R 0).length-(4-i)) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word 11) (periodicRow (304*k) R 11)
      ((R 0).length-(4-i))
  have hc0 : A 11 0=capCell k R 11 4 := hcap 0 (by omega)
  have hc1 : A 11 1=capCell k R 11 3 := hcap 1 (by omega)
  have hc2 : A 11 2=capCell k R 11 2 := hcap 2 (by omega)
  have hc3 : A 11 3=capCell k R 11 1 := hcap 3 (by omega)
  have hlc0 : L 11 0=fourthLastLowAtEleven k R := rfl
  have small (hb6 : A 11 1=6) : A 11 0≤7 := by
    have hh := returning_phase_eleven_six_head_bound k R hk h hw
      (by simpa only [hc1] using hb6) hc hd
    simpa only [hc0] using hh
  have result := phase_eleven_twenty_scalar A L H hA hL hlow hhigh
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) hodd heven
    (by simpa only [hc2] using hc) (by simpa only [hc3] using hd) small
    raw16 crop15last crop15middle term16 term18 exit17 term20 exit19
  simpa only [hc0,hc1,hlc0] using result

/-- A necessary finite relation for the genuine phase-nine fifth-last coefficient
and its entering carry. The seventeen residual pairs are not realization claims. -/
theorem returning_phase_nine_fifth_last_late_twenty_relation
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    (fifthLastLowAtNine k R=0 ∧
      ((capCell k R 9 5≤9 ∧ capCell k R 9 5≠2 ∧
        capCell k R 9 5≠4 ∧ capCell k R 9 5≠7) ∨ capCell k R 9 5=15)) ∨
    (fifthLastLowAtNine k R=1 ∧
      ((capCell k R 9 5≤10 ∧ capCell k R 9 5≠2 ∧
        capCell k R 9 5≠6 ∧ capCell k R 9 5≠8) ∨ capCell k R 9 5=14)) := by
  let Q := fun u => fullRow k R u
  let j := 4+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  let y := cell (Q 9) (j-1)
  let p := cell (Q 10) (j-1)
  let s9 := lowAt (Q 9) (rightFrameAt 9).lowIn (j-1)
  let s10 := lowAt (Q 10) (rightFrameAt 10).lowIn (j-1)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+4 := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr,j] <;> omega
  have hcap (u i : Nat) (hi : i≤3) : A u i=capCell k R u (4-i) := by
    have hb : (word u).length=8 := (existingPhaseElevenPorts u).1
    have hj : j+i=(word u).length+((R 0).length-(4-i)) := by
      dsimp [j]
      omega
    change (word u++periodicRow (304*k) R u).getD (j+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(4-i)) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
      ((R 0).length-(4-i))
  have hycap : y=capCell k R 9 5 := by
    have hb : (word 9).length=8 := (existingPhaseElevenPorts 9).1
    have hj : j-1=(word 9).length+((R 0).length-5) := by
      dsimp [j]
      omega
    change (word 9++periodicRow (304*k) R 9).getD (j-1) 0=
      (periodicRow (304*k) R 9).getD ((R 0).length-5) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word 9) (periodicRow (304*k) R 9)
      ((R 0).length-5)
  have hs9cap : s9=fifthLastLowAtNine k R := by
    have hj : j-1=3+(R 0).length := by dsimp [j]; omega
    change lowAt (Q 9) (rightFrameAt 9).lowIn (j-1)=
      lowAt (Q 9) (rightFrameAt 9).lowIn (3+(R 0).length)
    rw [hj]
  have start : A 9 0=6 ∧ A 9 1=10 ∧ A 9 2=10 ∧ A 9 3=6 := by
    have h0 : A 9 0=capCell k R 9 4 := hcap 9 0 (by omega)
    have h1 : A 9 1=capCell k R 9 3 := hcap 9 1 (by omega)
    have h2 : A 9 2=capCell k R 9 2 := hcap 9 2 (by omega)
    have h3 : A 9 3=capCell k R 9 1 := hcap 9 3 (by omega)
    omega
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hybound : y≤18 :=
    existingPhaseElevenCellBound (Q 9) (hedge 9).1 (j-1)
  have hs9 : s9≤1 :=
    existingPhaseElevenLowBound (Q 9) (hedge 9).1 (rightFrameAt 9).lowIn
      (j-1) (low_in_le 9)
  have hs10 : s10≤1 :=
    existingPhaseElevenLowBound (Q 10) (hedge 10).1 (rightFrameAt 10).lowIn
      (j-1) (low_in_le 10)
  have hlow (u i : Nat) (hi : i≤3) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤3) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 4=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+4)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length] <;> rfl
  have h9 : H 9 4=0 := by rw [hhighEnd] <;> rfl
  have h10 : H 10 4=1 := by rw [hhighEnd] <;> rfl
  have inlet9 : L 9 0=(y+s9)/10 := by
    have hh := existingPhaseElevenLowSucc (Q 9) (rightFrameAt 9).lowIn (j-1)
      (by rw [hlen]; dsimp [j]; omega)
    have hj : j-1+1=j := by dsimp [j]; omega
    simpa only [L,y,s9,hj,Nat.add_zero] using hh
  have inlet10 : L 10 0=(p+s10)/10 := by
    have hh := existingPhaseElevenLowSucc (Q 10) (rightFrameAt 10).lowIn (j-1)
      (by rw [hlen]; dsimp [j]; omega)
    have hj : j-1+1=j := by dsimp [j]; omega
    simpa only [L,p,s10,hj,Nat.add_zero] using hh
  have predecessor9 : p=(y+s9)%10+(y+H 9 0)%10 := by
    have hc : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hp : ¬9%2=0 := by omega
    have hj : j-1+1=j := by dsimp [j]; omega
    have hs := right_cap_interior_step 9 (j-1) (Q 9) (Q 10)
      (hedge 9) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [p,y,s9,H,cell,hc,Nat.sub_zero,hp,ite_false,hj,Nat.add_zero] using hs
  have hodd9 (i : Nat) (hi : i≤3) :
      A 10 i=(A 9 i+L 9 i)%10+(A 9 i+H 9 (i+1))%10 := by
    have hc : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hp : ¬9%2=0 := by omega
    have hs := right_cap_interior_step 9 (j+i) (Q 9) (Q 10)
      (hedge 9) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
  have edge100 : A 11 0=(A 10 0+L 10 0)%10+(p+H 10 0)%10 := by
    have hc : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hp : 10%2=0 := by omega
    have hs := right_cap_interior_step 10 j (Q 10) (Q 11)
      (hedge 10) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,p,cell,hc,Nat.sub_zero,Nat.add_zero,hp,ite_true] using hs
  have heven10 (i : Nat) (hi : 1≤i) (hi3 : i≤3) :
      A 11 i=(A 10 i+L 10 i)%10+(A 10 (i-1)+H 10 i)%10 := by
    have hc : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hp : 10%2=0 := by omega
    have hj : j+i-1=j+(i-1) := by omega
    have hs := right_cap_interior_step 10 (j+i) (Q 10) (Q 11)
      (hedge 10) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_true,hj] using hs
  have l90 := hL 9 0
  have l91 := hL 9 1
  have l92 := hL 9 2
  have l93 := hL 9 3
  have lo90 : L 9 1=(A 9 0+L 9 0)/10 := hlow 9 0 (by omega)
  have lo91 : L 9 2=(A 9 1+L 9 1)/10 := hlow 9 1 (by omega)
  have lo92 : L 9 3=(A 9 2+L 9 2)/10 := hlow 9 2 (by omega)
  have hi90 : H 9 0=(A 9 0+H 9 1)/10 := hhigh 9 0 (by omega)
  have hi91 : H 9 1=(A 9 1+H 9 2)/10 := hhigh 9 1 (by omega)
  have hi92 : H 9 2=(A 9 2+H 9 3)/10 := hhigh 9 2 (by omega)
  have hi93 : H 9 3=(A 9 3+H 9 4)/10 := hhigh 9 3 (by omega)
  have od90 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+H 9 1)%10 := hodd9 0 (by omega)
  have od91 : A 10 1=(A 9 1+L 9 1)%10+(A 9 1+H 9 2)%10 := hodd9 1 (by omega)
  have od92 : A 10 2=(A 9 2+L 9 2)%10+(A 9 2+H 9 3)%10 := hodd9 2 (by omega)
  have od93 : A 10 3=(A 9 3+L 9 3)%10+(A 9 3+H 9 4)%10 := hodd9 3 (by omega)
  have l100 := hL 10 0
  have l101 := hL 10 1
  have l102 := hL 10 2
  have l103 := hL 10 3
  have lo100 : L 10 1=(A 10 0+L 10 0)/10 := hlow 10 0 (by omega)
  have lo101 : L 10 2=(A 10 1+L 10 1)/10 := hlow 10 1 (by omega)
  have lo102 : L 10 3=(A 10 2+L 10 2)/10 := hlow 10 2 (by omega)
  have hi100 : H 10 0=(A 10 0+H 10 1)/10 := hhigh 10 0 (by omega)
  have hi101 : H 10 1=(A 10 1+H 10 2)/10 := hhigh 10 1 (by omega)
  have hi102 : H 10 2=(A 10 2+H 10 3)/10 := hhigh 10 2 (by omega)
  have hi103 : H 10 3=(A 10 3+H 10 4)/10 := hhigh 10 3 (by omega)
  have ev101 : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+H 10 1)%10 := heven10 1 (by omega) (by omega)
  have ev102 : A 11 2=(A 10 2+L 10 2)%10+(A 10 1+H 10 2)%10 := heven10 2 (by omega) (by omega)
  have ev103 : A 11 3=(A 10 3+L 10 3)%10+(A 10 2+H 10 3)%10 := heven10 3 (by omega) (by omega)
  have c0 : A 11 0=capCell k R 11 4 := hcap 11 0 (by omega)
  have c1 : A 11 1=capCell k R 11 3 := hcap 11 1 (by omega)
  have c2 : A 11 2=capCell k R 11 2 := hcap 11 2 (by omega)
  have c3 : A 11 3=capCell k R 11 1 := hcap 11 3 (by omega)
  have reverse9 : H 9 0=0 ∧ H 9 1=1 := by omega
  have row10 : A 10 0=13+L 9 0 ∧ A 10 1=1 ∧ A 10 2=1 ∧ A 10 3=13 := by
    omega
  have row11 : A 11 0=3+L 9 0+L 10 0+(p+1)%10 ∧
      A 11 1=5+L 9 0 ∧ A 11 2=2 ∧ A 11 3=5 := by omega
  have impossible
      (hbad : y=11 ∨ (y=4 ∧ s9=0) ∨ (y=8 ∧ s9=1) ∨ (y=15 ∧ s9=1)) :
      False := by
    have selected :
        (A 11 1=5 ∧ A 11 0=12) ∨
        (A 11 1=6 ∧ (A 11 0=7 ∨ A 11 0=8)) := by
      rcases hbad with he | hf | he | hf <;> omega
    have restricted := returning_phase_eleven_late_twenty_restrictions k R hk h
      (by omega) (by omega) (by omega)
    rcases selected with hf | hs
    · exact (restricted.1 (by omega)) (by omega)
    · have pairs := restricted.2 (by omega)
      rcases pairs with hz | ht | hf | hs <;> omega
  have noEleven : y≠11 := fun hy => impossible (Or.inl hy)
  have fourCarry : y=4 → s9=1 := by
    intro hy
    apply Classical.byContradiction
    intro hn
    exact impossible (Or.inr (Or.inl ⟨hy,by omega⟩))
  have eightCarry : y=8 → s9=0 := by
    intro hy
    apply Classical.byContradiction
    intro hn
    exact impossible (Or.inr (Or.inr (Or.inl ⟨hy,by omega⟩)))
  have fifteenCarry : y=15 → s9=0 := by
    intro hy
    apply Classical.byContradiction
    intro hn
    exact impossible (Or.inr (Or.inr (Or.inr ⟨hy,by omega⟩)))
  have oldCarry := returning_phase_nine_fifth_last_carry_restriction k R hk h hw ha hb hc hd
  have oldValues := returning_phase_nine_fifth_last_value_restriction k R hk h hw ha hb hc hd
  have oldNotTwo := returning_phase_nine_fifth_last_not_two k R hk h hw ha hb hc hd
  have carryFacts :
      (y=6 → s9=0) ∧ (y=7 → s9=1) ∧ (y=10 → s9=1) ∧ (y=11 → s9=0) := by
    simpa only [←hycap,←hs9cap] using oldCarry
  have valueFacts : y≤15 ∧ y≠12 ∧ y≠13 ∧ (y=14 → s9=1) := by
    simpa only [←hycap,←hs9cap] using oldValues
  have notTwo : y≠2 := by simpa only [←hycap] using oldNotTwo
  rw [←hycap,←hs9cap]
  omega

#print axioms returning_phase_eleven_late_twenty_restrictions
#print axioms returning_phase_nine_fifth_last_late_twenty_relation

#print axioms returning_phase_eleven_six_head_bound
#print axioms returning_phase_nine_fifth_last_value_restriction

#print axioms returning_phase_eleven_six_tail_obstruction
#print axioms returning_phase_nine_fifth_last_carry_restriction

end NeutralNineCap.EightBulkPhaseNineCarryRefinement
