import P196.V3LateRefill.OriginalSuffixFrame
import P196.V3LateRefill.EighteenBarrier

/-! The terminal15 family reaches the bounded terminal interval that
blocks canonical phase18 absorption. All carries are computed from the
complete preceding words. The three outside operators correspond to
phases15--17; their original odd LEFT ports are not silently assumed. -/
namespace V3LateRefill.TerminalRoute
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3ComplementBuffer.Transport
open V3SourceConnection.Regroup V3LateRefill.PacketFourteen
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def afterThree (t : Nat) (P : List Nat) : List Nat :=
  leftOdd (t+2) (Recharge.leftPrefix (t+1) (leftOdd t P 1) 8) 1

private theorem low_le (t : Nat) (P : List Nat)
    (hP : ∀ z ∈ P,z≤18) : lowCarry t P≤1 :=
  norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le

private theorem odd_bound (t d : Nat) (P : List Nat) :
    ∀ z ∈ leftOdd t P d,z≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P _ z hz
    omega
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P.reverse d z (List.mem_reverse.mp hz)
    omega

private theorem odd_terminal (t x : Nat) (A : List Nat) :
    leftOdd t (A++[x]) 1=
      leftOdd t A ((x+1)/10)++
        [(x+lowCarry t A)%10+(x+1)%10] := by
  simpa [OriginalSuffix.oddTail,norm_cons,norm_nil] using
    OriginalSuffix.odd_factor t A [x]

private theorem even_terminal (t w x : Nat) (A : List Nat) :
    ∃ M : List Nat,
      Recharge.leftPrefix t (A++[x]) w=
        M++[(w+(x+lowCarry t A)/10)%10+(x+w/10)%10] ∧
      ∀ z ∈ M,z≤18 := by
  obtain ⟨M,hM⟩ := OriginalSuffix.even_factor t w A [x] (by simp)
  have heq : Recharge.leftPrefix t (A++[x]) w=
      M++[(w+(x+lowCarry t A)/10)%10+(x+w/10)%10] := by
    simpa [OriginalSuffix.evenTail,norm_cons,norm_nil] using hM
  refine ⟨M,heq,?_⟩
  intro z hz
  have hb := Recharge.leftPrefix_bounded t (A++[x]) w
  rw [heq] at hb
  exact hb z (List.mem_append_left _ hz)

/-- Exact terminal range15 -> [11,12] -> [10,11] -> [1,4].
The branch values are actual normalization exits of the preceding stems. -/
theorem terminal_fifteen_range (t : Nat) (A : List Nat)
    (hA : ∀ z ∈ A,z≤18) :
    ∃ M : List Nat,∃ x : Nat,1≤x ∧ x≤4 ∧
      afterThree t (A++[15])=M++[x] ∧ ∀ z ∈ M,z≤18 := by
  let X := leftOdd t A 1
  let y := 11+lowCarry t A
  have ha := low_le t A hA
  have hX : ∀ z ∈ X,z≤18 := odd_bound _ _ _
  have hy : 11≤y ∧ y≤12 := by dsimp [y]; omega
  have h1 : leftOdd t (A++[15]) 1=X++[y] := by
    have hm : (15+lowCarry t A)%10+(15+1)%10=11+lowCarry t A := by omega
    simpa only [hm,Nat.reduceAdd,Nat.reduceDiv,X,y] using odd_terminal t 15 A
  obtain ⟨Y,h2,hY⟩ := even_terminal (t+1) 8 y X
  let z := (8+(y+lowCarry (t+1) X)/10)%10+(y+8/10)%10
  change Recharge.leftPrefix (t+1) (X++[y]) 8=Y++[z] at h2
  have hxc := low_le (t+1) X hX
  have hz : 10≤z ∧ z≤11 := by dsimp [z]; omega
  have hyc := low_le (t+2) Y hY
  let x := (z+lowCarry (t+2) Y)%10+(z+1)%10
  have hx : 1≤x ∧ x≤4 := by dsimp [x]; omega
  have hhi : (z+1)/10=1 := by omega
  refine ⟨leftOdd (t+2) Y 1,x,hx.1,hx.2,?_,odd_bound _ _ _⟩
  unfold afterThree
  rw [h1,h2,odd_terminal,hhi]
  rfl

/-- Applies to every previously verified three-symbol source guard,
including its arbitrary earlier bounded prefix. No stronger suffix is needed. -/
theorem guarded_source_range (u r : Nat) (A : List Nat)
    (hA : ∀ z ∈ A,z≤18) (hr0 : 10≤r) (hr1 : r≤18) :
    ∃ M : List Nat,∃ x : Nat,1≤x ∧ x≤4 ∧
      afterThree (u+6) (finalStem u (A++[r,9,9]))=M++[x] ∧
      ∀ z ∈ M,z≤18 := by
  obtain ⟨Q,hQ,hQb⟩ := SuffixSupply.source_final_terminal u r A hA hr0 hr1
  rw [hQ]
  exact terminal_fifteen_range (u+6) Q hQb

/-- The full original phase18 zero-trim equation is incompatible with
canonical correlated absorption throughout the terminal15 source family.
The source is the exact displayed outside operator, not a freely chosen carry. -/
theorem guarded_source_barrier (u r q : Nat) (A Q : List Nat)
    (hu : u%6=3) (hA : ∀ z ∈ A,z≤18) (hr0 : 10≤r) (hr1 : r≤18) :
    mwNextJ 10 (B (u+9)) (U (u+9))
      (correlated (afterThree (u+6) (finalStem u (A++[r,9,9])))
        (q+1) EighteenBarrier.sourceCap) (V (u+9)) (C (u+9)) ≠
      U (u+10)++correlated Q q
        (capNext (u+9) EighteenBarrier.sourceCap++
          capPort (u+9) EighteenBarrier.sourceCap) := by
  obtain ⟨M,x,hx0,hx1,hP,hM⟩ := guarded_source_range u r A hA hr0 hr1
  rw [hP]
  simpa only [Nat.add_assoc,Nat.reduceAdd] using
    EighteenBarrier.no_original_zero_trim_equation (u+9) q x M Q
      (by omega) hM hx0 hx1

#print axioms terminal_fifteen_range
#print axioms guarded_source_range
#print axioms guarded_source_barrier
end V3LateRefill.TerminalRoute
