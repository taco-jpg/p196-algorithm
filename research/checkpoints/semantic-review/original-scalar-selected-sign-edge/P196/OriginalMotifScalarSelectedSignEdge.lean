import P196.OriginalMotifCertificate

/-!
An exact complete original scalar edge realizes the first selected-sign
compatibility example. The current normalization overflow is one, while
the displayed next numerical value has the same decimal width.

The finite Transition/emit/PairPath constructor pattern is credited to
qualified OriginalMotifScalarSuffixGrowth1f68. Its input/output literals
are changed explicitly; no donor theorem is claimed to prove this edge.
All-exponent readiness and literal stepWord use motif_edge_sound once.

No full return, all-S cap-cycle obstruction, DFA safety, or actual196
attachment is claimed. Only qualified original imports are used.
SOURCE_ONLY_UNCOMPILED; no compiler, native execution, or grid was used.
-/
namespace P196.OriginalMotifScalarSelectedSignEdge
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalArithmeticGuard (V)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def selectedInput : Frame := ⟨[12,15,6], [6], [], none⟩
private def selectedOutput : Frame := ⟨[3,9,12], [12], [], some 12⟩
private def selectedFirst : State := ⟨1,1,1,3,true⟩
private def selectedAlias : State := ⟨1,1,0,5,true⟩
private def selectedPort : State := ⟨1,0,0,6,true⟩

private def selectedEdge : MotifEdge selectedInput selectedOutput := by
  have h12 : Transition (initial 1) 12 selectedFirst := by decide
  have h15 : Transition selectedFirst 15 selectedAlias := by decide
  have h6 : Transition selectedAlias 6 selectedPort := by decide
  have hloop : Transition selectedPort 6 selectedPort := by decide
  have he12 : emit (initial 1) 12 selectedFirst.high = 3 := by decide
  have he15 : emit selectedFirst 15 selectedAlias.high = 9 := by decide
  have he6 : emit selectedAlias 6 selectedPort.high = 12 := by decide
  have heloop : emit selectedPort 6 selectedPort.high = 12 := by decide
  have hpRaw := PairPath.cons h12
    (PairPath.cons h15 (PairPath.cons h6 (PairPath.nil selectedPort)))
  have hlRaw := PairPath.cons hloop (PairPath.nil selectedPort)
  have hp : PairPath (initial 1) [12,15,6] [3,9,12] selectedPort := by
    simpa only [he12, he15, he6] using hpRaw
  have hl : PairPath selectedPort [6] [12] selectedPort := by
    simpa only [heloop] using hlRaw
  exact {
    overflow := 1
    port := selectedPort
    finish := selectedPort
    outLeft := [3,9,12]
    outMotif := [12]
    outRight := []
    bridge := []
    added := 0
    leftAdded := 0
    rightAdded := 0
    added_split := rfl
    start_valid := by decide
    prefixPath := hp
    loop := hl
    suffix := PairPath.nil selectedPort
    terminal := by decide
    left_layout := rfl
    bridge_layout := rfl
    right_layout := rfl
    center_layout := rfl
  }

theorem selected_sign_original_edge :
    ∃ (a b : Frame) (e : MotifEdge a b),
      a = (⟨[12,15,6], [6], [], none⟩ : Frame) ∧
      b = (⟨[3,9,12], [12], [], some 12⟩ : Frame) ∧
      e.overflow = 1 ∧ e.added = 0 ∧
      e.leftAdded = 0 ∧ e.rightAdded = 0 ∧ e.bridge = [] ∧
      e.outLeft = [3,9,12] ∧ e.outMotif = [12] ∧ e.outRight = [] ∧
      e.port = (⟨1,0,0,6,true⟩ : State) ∧ e.finish = e.port ∧
      ∀ k : Nat, Ready (a.word k) ∧ stepWord (a.word k) = b.word k := by
  refine ⟨selectedInput, selectedOutput, selectedEdge,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro k
  have hs := motif_edge_sound selectedEdge k
  change Ready (selectedInput.word k) ∧
    stepWord (selectedInput.word k) = selectedOutput.word (k+0) at hs
  simpa only [Nat.add_zero] using hs

theorem selected_sign_original_values :
    V ((⟨[12,15,6], [6], [], none⟩ : Frame).word 0) = 135666762 ∧
    V ((⟨[3,9,12], [12], [], some 12⟩ : Frame).word 0) = 403333293 ∧
    Lychrel196.reverse10 135666762 = 267666531 ∧
    Lychrel196.step 135666762 = 403333293 ∧
    135666762 % 10^4 = 6762 ∧ 135666762 / 10^5 = 1356 ∧
    403333293 % 10^4 = 3293 ∧ 403333293 / 10^5 = 4033 ∧
    (9*1356+6)%11 = 0 ∧ (9*6762)%11 = (10^4*6)%11 ∧
    (9*4033+3)%11 = 0 ∧ (9*3293)%11 = (10^4*3)%11 ∧
    (9 : Int)*6762 - 6*10^4 = 858 ∧
    (9 : Int)*6531 - 6*10^4 = -1221 ∧
    (9 : Int)*3293 - 3*10^4 = -363 := by
  decide

end P196.OriginalMotifScalarSelectedSignEdge

#print axioms P196.OriginalMotifScalarSelectedSignEdge.selected_sign_original_edge
#print axioms P196.OriginalMotifScalarSelectedSignEdge.selected_sign_original_values


/-! Second exact edge: current overflow remains one, but the next numeric
value grows by one decimal digit and its signed low packet is positive.
This strengthens only the finite compatibility witness. -/
namespace P196.OriginalMotifScalarSelectedSignEdge
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalArithmeticGuard (V)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def growthInput : Frame := ⟨[18,8,15,6], [6], [], none⟩
private def growthOutput : Frame := ⟨[9,17,14,12], [12], [], some 12⟩
private def growthFirst : State := ⟨1,1,0,8,true⟩
private def growthSecond : State := ⟨1,0,1,9,true⟩

private def growthEdge : MotifEdge growthInput growthOutput := by
  have h18 : Transition (initial 1) 18 growthFirst := by decide
  have h8 : Transition growthFirst 8 growthSecond := by decide
  have h15 : Transition growthSecond 15 selectedAlias := by decide
  have h6 : Transition selectedAlias 6 selectedPort := by decide
  have hloop : Transition selectedPort 6 selectedPort := by decide
  have he18 : emit (initial 1) 18 growthFirst.high = 9 := by decide
  have he8 : emit growthFirst 8 growthSecond.high = 17 := by decide
  have he15 : emit growthSecond 15 selectedAlias.high = 14 := by decide
  have he6 : emit selectedAlias 6 selectedPort.high = 12 := by decide
  have heloop : emit selectedPort 6 selectedPort.high = 12 := by decide
  have hpRaw := PairPath.cons h18
    (PairPath.cons h8 (PairPath.cons h15
      (PairPath.cons h6 (PairPath.nil selectedPort))))
  have hlRaw := PairPath.cons hloop (PairPath.nil selectedPort)
  have hp : PairPath (initial 1) [18,8,15,6] [9,17,14,12] selectedPort := by
    simpa only [he18, he8, he15, he6] using hpRaw
  have hl : PairPath selectedPort [6] [12] selectedPort := by
    simpa only [heloop] using hlRaw
  exact {
    overflow := 1
    port := selectedPort
    finish := selectedPort
    outLeft := [9,17,14,12]
    outMotif := [12]
    outRight := []
    bridge := []
    added := 0
    leftAdded := 0
    rightAdded := 0
    added_split := rfl
    start_valid := by decide
    prefixPath := hp
    loop := hl
    suffix := PairPath.nil selectedPort
    terminal := by decide
    left_layout := rfl
    bridge_layout := rfl
    right_layout := rfl
    center_layout := rfl
  }

theorem selected_sign_original_growth_edge :
    ∃ (a b : Frame) (e : MotifEdge a b),
      a = (⟨[18,8,15,6], [6], [], none⟩ : Frame) ∧
      b = (⟨[9,17,14,12], [12], [], some 12⟩ : Frame) ∧
      e.overflow = 1 ∧ e.added = 0 ∧
      e.leftAdded = 0 ∧ e.rightAdded = 0 ∧ e.bridge = [] ∧
      e.outLeft = [9,17,14,12] ∧ e.outMotif = [12] ∧ e.outRight = [] ∧
      e.port = (⟨1,0,0,6,true⟩ : State) ∧ e.finish = e.port ∧
      ∀ k : Nat, Ready (a.word k) ∧ stepWord (a.word k) = b.word k := by
  refine ⟨growthInput, growthOutput, growthEdge,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro k
  have hs := motif_edge_sound growthEdge k
  change Ready (growthInput.word k) ∧
    stepWord (growthInput.word k) = growthOutput.word (k+0) at hs
  simpa only [Nat.add_zero] using hs

theorem selected_sign_original_growth_values :
    V ((⟨[18,8,15,6], [6], [], none⟩ : Frame).word 0) = 18956667598 ∧
    V ((⟨[9,17,14,12], [12], [], some 12⟩ : Frame).word 0) = 108533333579 ∧
    Lychrel196.reverse10 18956667598 = 89576665981 ∧
    Lychrel196.step 18956667598 = 108533333579 ∧
    18956667598 % 10^5 = 67598 ∧ 18956667598 / 10^6 = 18956 ∧
    108533333579 % 10^5 = 33579 ∧ 108533333579 / 10^7 = 10853 ∧
    (9*18956+6)%11 = 0 ∧ (9*67598)%11 = (10^5*6)%11 ∧
    (9*10853+3)%11 = 0 ∧ (9*33579)%11 = (10^5*3)%11 ∧
    (9 : Int)*67598 - 6*10^5 = 8382 ∧
    (9 : Int)*65981 - 6*10^5 = -6171 ∧
    (9 : Int)*33579 - 3*10^5 = 2211 := by
  decide

end P196.OriginalMotifScalarSelectedSignEdge

#print axioms P196.OriginalMotifScalarSelectedSignEdge.selected_sign_original_growth_edge
#print axioms P196.OriginalMotifScalarSelectedSignEdge.selected_sign_original_growth_values
