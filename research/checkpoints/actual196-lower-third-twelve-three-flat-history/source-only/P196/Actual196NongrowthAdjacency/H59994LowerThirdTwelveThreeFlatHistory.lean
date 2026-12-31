import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection
import P196.Actual196NongrowthAdjacency.H59994LowerOppositeNextRows
import P196.Actual196NongrowthAdjacency.OneFourElevenSevenEarlierHistory

/-! SOURCE_ONLY_UNCOMPILED.
Continue the SAME selected nongrowing [4,18,5,13,10,18] predecessor.
Two accepted saved fifth-prefix rows provide two further nongrowing maps.
Their original carry equations force sixth coefficients18 and8 respectively.
The SAME final [1,4,11,7,17,8] witness receives accepted Native72 history.
No inverse or forward-transducer query is evaluated. -/
namespace P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveThreeFlatHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenEarlierHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "twelveChainLowerPrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns
  let declaration := `P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

macro "twelveChainModePrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection
  let declaration := `P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

private theorem cached_four_eighteen :
    prefixPredecessors [4,18,5,13,10]=[[2,9,2,16,14]] := by
  exact twelveChainLowerPrivate[saved_predecessors]
    [4,18,5,13,10] [[2,9,2,16,14]] (by decide)

private theorem cached_two_nine :
    prefixPredecessors [2,9,2,16,14]=[[1,4,11,7,17]] := by
  have saved := P196.Actual196NongrowthAdjacency.H59994LowerOppositeNextRows.next_opposite_predecessors
    ⟨2,by decide⟩
  change prefixPredecessors [2,9,2,16,14]=[[1,4,11,7,17]] at saved
  exact saved

private theorem selected_previous
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (target source : List Nat) (word : wordPrefix (columnSum d W) 5=target)
    (cached : prefixPredecessors target=[source]) (small : source.headD 0≤8) :
    ∃ e K, PreviousColumnRow t W d e K 0 ∧ K=W ∧
      wordPrefix (columnSum e K) 5=source := by
  obtain ⟨e,K,old,_upper,_sourceRoom,member⟩ :=
    twelveChainLowerPrivate[previous_five] t W d room can
  rw [word,cached] at member
  have selected := List.mem_singleton.mp member
  have head := congrArg (fun xs : List Nat => xs.headD 0) selected
  change columnSum e K 0=source.headD 0 at head
  have ad := canonical_admissible _ _ _ old.1
  have zero := NormalizationBridge.outer_small_no_overflow (columnSum e K) K ad (by omega)
  have width := old.2.1
  change (if DecimalDigits.carry (columnSum e K) K=0 then K else K+1)=W at width
  rw [if_pos zero] at width
  exact ⟨e,K,⟨old.1,old.2.1,old.2.2.1,zero⟩,width,selected⟩

private theorem eight_sixth_scalar (v n : Nat)
    (bounded : v≤18) (bit : n≤1)
    (reverse : (v+n)/10=0)
    (image : (v+1)%10+(v+n)%10=18) : v=8 ∧ n=1 := by
  omega

def TwelveThreeFlatHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  TwelveFlatSourceHistory t W d ∧
  Canonical (orbit 196 t) d W ∧
  wordPrefix (columnSum d W) 6=[9,16,12,7,2,18] ∧ 7≤W ∧
  ∃ a A, PreviousColumnRow t W d a A 0 ∧ A=W ∧
    wordPrefix (columnSum a A) 6=[4,18,5,13,10,18] ∧
    DecimalDigits.carry (columnSum a A) 5=1 ∧
    DecimalDigits.carry (columnSum a A) (A-5)=1 ∧
    DecimalDigits.carry (columnSum a A) (A-6)=1 ∧
  ∃ b B, PreviousColumnRow (t-1) A a b B 0 ∧ B=A ∧
    wordPrefix (columnSum b B) 6=[2,9,2,16,14,18] ∧
    DecimalDigits.carry (columnSum b B) 5=1 ∧
    DecimalDigits.carry (columnSum b B) (B-5)=1 ∧
    DecimalDigits.carry (columnSum b B) (B-6)=1 ∧
  ∃ c C, PreviousColumnRow ((t-1)-1) B b c C 0 ∧ C=B ∧
    wordPrefix (columnSum c C) 6=[1,4,11,7,17,8] ∧
    DecimalDigits.carry (columnSum c C) 5=1 ∧
    DecimalDigits.carry (columnSum c C) (C-5)=0 ∧
    DecimalDigits.carry (columnSum c C) (C-6)=1 ∧
    ActualTwoStepHistory (((t-1)-1)-1) C c 0

theorem twelve_three_flat_forget
    (t W : Nat) (d : Nat → Nat) (history : TwelveThreeFlatHistory t W d) :
    TwelveFlatSourceHistory t W d := by
  exact history.1

#print axioms twelve_three_flat_forget

theorem refine_supplied_twelve_flat_history
    (t W : Nat) (d : Nat → Nat) (history : TwelveFlatSourceHistory t W d) :
    TwelveThreeFlatHistory t W d := by
  have original := history
  obtain ⟨can,word,wide,a,A,stepA,AW,wordA,lowA5,highA5,highA6⟩ := history
  have firstA := congrArg (fun xs : List Nat => xs.take 5) wordA
  change wordPrefix (columnSum a A) 5=[4,18,5,13,10] at firstA
  obtain ⟨b,B,stepB,BA,wordB⟩ := selected_previous (t-1) A a (by omega)
    stepA.1 [4,18,5,13,10] [2,9,2,16,14] firstA cached_four_eighteen (by decide)
  let q := columnSum b B
  have adB : Admissible B q := canonical_admissible _ _ _ stepB.1
  have b0 := congrArg (fun xs : List Nat => xs.getD 0 0) wordB
  have b1 := congrArg (fun xs : List Nat => xs.getD 1 0) wordB
  have b2 := congrArg (fun xs : List Nat => xs.getD 2 0) wordB
  have b3 := congrArg (fun xs : List Nat => xs.getD 3 0) wordB
  have b4 := congrArg (fun xs : List Nat => xs.getD 4 0) wordB
  change q 0=2 at b0
  change q 1=9 at b1
  change q 2=2 at b2
  change q 3=16 at b3
  change q 4=14 at b4
  have lowB4 : DecimalDigits.carry q 4=1 := by
    change (q 3+(q 2+(q 1+(q 0+0)/10)/10)/10)/10=1
    rw [b0,b1,b2,b3]
  have lowB5 : DecimalDigits.carry q 5=1 := by
    change (q 4+DecimalDigits.carry q 4)/10=1
    rw [b4,lowB4]
  have a4 := congrArg (fun xs : List Nat => xs.getD 4 0) wordA
  have a5 := congrArg (fun xs : List Nat => xs.getD 5 0) wordA
  change columnSum a A 4=10 at a4
  change columnSum a A 5=18 at a5
  have imageB4 : nextColumns q B 4=10 := (stepB.2.2.1 4 (by omega)).trans a4
  have imageB5 : nextColumns q B 5=18 := (stepB.2.2.1 5 (by omega)).trans a5
  have indexB4 : B-1-4=B-5 := by omega
  have indexB5 : B-1-5=B-6 := by omega
  have emitB4 := folded_emission_no_overflow q B 4 (by omega)
    adB.2.2.2.1 stepB.2.2.2
  rw [imageB4,indexB4,b4,lowB4] at emitB4
  have boundB5 := DecimalDigits.carry_bounded q B adB.2.2.1 (B-5) (by omega)
  have highB5 : DecimalDigits.carry q (B-5)=1 := by omega
  have reverseB := (folded_carry_transition q B 5 (by omega) adB.2.2.2.1).2
  rw [indexB5,highB5] at reverseB
  have emitB5 := folded_emission_no_overflow q B 5 (by omega)
    adB.2.2.2.1 stepB.2.2.2
  rw [imageB5,indexB5,lowB5] at emitB5
  have boundB6 := DecimalDigits.carry_bounded q B adB.2.2.1 (B-6) (by omega)
  obtain ⟨b5,highB6⟩ := twelveChainModePrivate[eighteen_sixth_scalar]
    (q 5) (DecimalDigits.carry q (B-6)) (adB.2.2.1 5 (by omega))
    boundB6 reverseB.symm emitB5.symm
  have fullB : wordPrefix (columnSum b B) 6=[2,9,2,16,14,18] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=[2,9,2,16,14,18]
    rw [b0,b1,b2,b3,b4,b5]
  obtain ⟨c,C,stepC,CB,wordC⟩ := selected_previous ((t-1)-1) B b (by omega)
    stepB.1 [2,9,2,16,14] [1,4,11,7,17] wordB cached_two_nine (by decide)
  let r := columnSum c C
  have adC : Admissible C r := canonical_admissible _ _ _ stepC.1
  have c0 := congrArg (fun xs : List Nat => xs.getD 0 0) wordC
  have c1 := congrArg (fun xs : List Nat => xs.getD 1 0) wordC
  have c2 := congrArg (fun xs : List Nat => xs.getD 2 0) wordC
  have c3 := congrArg (fun xs : List Nat => xs.getD 3 0) wordC
  have c4 := congrArg (fun xs : List Nat => xs.getD 4 0) wordC
  change r 0=1 at c0
  change r 1=4 at c1
  change r 2=11 at c2
  change r 3=7 at c3
  change r 4=17 at c4
  have lowC4 : DecimalDigits.carry r 4=0 := by
    change (r 3+(r 2+(r 1+(r 0+0)/10)/10)/10)/10=0
    rw [c0,c1,c2,c3]
  have lowC5 : DecimalDigits.carry r 5=1 := by
    change (r 4+DecimalDigits.carry r 4)/10=1
    rw [c4,lowC4]
  have imageC4 : nextColumns r C 4=14 := (stepC.2.2.1 4 (by omega)).trans b4
  have imageC5 : nextColumns r C 5=18 := (stepC.2.2.1 5 (by omega)).trans b5
  have indexC4 : C-1-4=C-5 := by omega
  have indexC5 : C-1-5=C-6 := by omega
  have emitC4 := folded_emission_no_overflow r C 4 (by omega)
    adC.2.2.2.1 stepC.2.2.2
  rw [imageC4,indexC4,c4,lowC4] at emitC4
  have boundC5 := DecimalDigits.carry_bounded r C adC.2.2.1 (C-5) (by omega)
  have highC5 : DecimalDigits.carry r (C-5)=0 := by omega
  have reverseC := (folded_carry_transition r C 5 (by omega) adC.2.2.2.1).2
  rw [indexC5,highC5] at reverseC
  have emitC5 := folded_emission_no_overflow r C 5 (by omega)
    adC.2.2.2.1 stepC.2.2.2
  rw [imageC5,indexC5,lowC5] at emitC5
  have boundC6 := DecimalDigits.carry_bounded r C adC.2.2.1 (C-6) (by omega)
  obtain ⟨c5,highC6⟩ := eight_sixth_scalar (r 5) (DecimalDigits.carry r (C-6))
    (adC.2.2.1 5 (by omega)) boundC6 reverseC.symm emitC5.symm
  have fullC : wordPrefix (columnSum c C) 6=[1,4,11,7,17,8] := by
    change [r 0,r 1,r 2,r 3,r 4,r 5]=[1,4,11,7,17,8]
    rw [c0,c1,c2,c3,c4,c5]
  have finalHistory := actual_one_four_eleven_seven_two_step_history
    (((t-1)-1)-1) C c 0 (by omega) (by decide) stepC.1 wordC
  exact ⟨original,can,word,wide,a,A,stepA,AW,wordA,lowA5,highA5,highA6,
    b,B,stepB,BA,fullB,lowB5,highB5,highB6,
    c,C,stepC,CB,fullC,lowC5,highC5,highC6,finalHistory⟩

#print axioms refine_supplied_twelve_flat_history

def TwelvePhysicalChainHistory
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat) : Prop :=
  TwelveModeHistory t W d e K mode Y ∧
  (columnSum e K 2=12 → columnSum e K 4=2 → columnSum e K 5=18 →
    TwelveThreeFlatHistory (t-1) K e)

theorem twelve_physical_chain_forget
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : TwelvePhysicalChainHistory t W d e K mode Y) :
    TwelveModeHistory t W d e K mode Y := by
  exact history.1

#print axioms twelve_physical_chain_forget

theorem refine_supplied_twelve_physical_chain
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : TwelveModeHistory t W d e K mode Y) :
    TwelvePhysicalChainHistory t W d e K mode Y := by
  refine ⟨history,?_⟩
  intro third fifth sixth
  exact refine_supplied_twelve_flat_history (t-1) K e
    (history.2 third fifth sixth)

#print axioms refine_supplied_twelve_physical_chain
end P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveThreeFlatHistory
