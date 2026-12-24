import P196.V3LateRefill.SourceTerminalData

/-! Complete-prefix semantics for the guarded source suffix certificate.
Each inlet is the normalization exit of the displayed earlier word. -/
namespace V3LateRefill.SourceTerminalSemantics
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
open V3ComplementBuffer.Buffer V3ComplementBuffer.Boundary
open V3LateRefill.OriginalSuffix (oddTail evenTail)
open V3LateRefill.SourceTerminalData
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def Tracks (i : Nat) (W : List Nat) : Prop :=
  ∃ S : List Nat,S∈table i ∧ ∃ A : List Nat,W=A++S

private theorem earlier_bound (W A S : List Nat)
    (hW : ∀ z ∈ W,z≤18) (hword : W=A++S) : ∀ z ∈ A,z≤18 := by
  intro z hz
  apply hW z
  rw [hword]
  exact List.mem_append_left _ hz

theorem odd_step (i t : Nat) (W : List Nat)
    (hi : i<16) (hW : ∀ z ∈ W,z≤18) (htrack : Tracks i W)
    (hop : ∀ S : List Nat,∀ c : Nat,operation i S c=oddTail S c)
    (hguard : ∀ S ∈ table i,∀ A : List Nat,W=A++S → Guard i S (lowCarry t A)) :
    Tracks (i+1) (leftOdd t W 1) := by
  obtain ⟨S,hS,A,hword⟩ := htrack
  have hA := earlier_bound W A S hW hword
  have hc : lowCarry t A≤1 :=
    norm_carry_le_one 10 (by decide) A _ hA (background_hyp t A hA).cU_le
  have hm := step_mem i (lowCarry t A) S hi hS hc (hguard S hS A hword)
  rw [hop] at hm
  refine ⟨oddTail S (lowCarry t A),hm,
    leftOdd t A (norm 10 S.reverse 1).2,?_⟩
  rw [hword,V3LateRefill.OriginalSuffix.odd_factor]

theorem even_step (i t w : Nat) (W E : List Nat)
    (hi : i<16) (hW : ∀ z ∈ W,z≤18) (htrack : Tracks i W)
    (hop : ∀ S : List Nat,∀ c : Nat,operation i S c=evenTail S w c++E)
    (hguard : ∀ S ∈ table i,∀ A : List Nat,W=A++S → Guard i S (lowCarry t A)) :
    Tracks (i+1) (Recharge.leftPrefix t W w++E) := by
  obtain ⟨S,hS,A,hword⟩ := htrack
  have hA := earlier_bound W A S hW hword
  have hc : lowCarry t A≤1 :=
    norm_carry_le_one 10 (by decide) A _ hA (background_hyp t A hA).cU_le
  have hm := step_mem i (lowCarry t A) S hi hS hc (hguard S hS A hword)
  rw [hop] at hm
  obtain ⟨M,hM⟩ := V3LateRefill.OriginalSuffix.even_factor t w A S
    (nonempty i S (by omega) hS)
  refine ⟨evenTail S w (lowCarry t A)++E,hm,M,?_⟩
  rw [hword,hM,List.append_assoc]

theorem prefix_step (i t w : Nat) (W : List Nat)
    (hi : i<16) (hW : ∀ z ∈ W,z≤18) (htrack : Tracks i W)
    (hop : ∀ S : List Nat,∀ c : Nat,operation i S c=evenTail S w c)
    (hguard : ∀ S ∈ table i,∀ A : List Nat,W=A++S → Guard i S (lowCarry t A)) :
    Tracks (i+1) (Recharge.leftPrefix t W w) := by
  have h := even_step i t w W [] hi hW htrack (by
    intro S c
    simpa only [List.append_nil] using hop S c) hguard
  simpa only [List.append_nil] using h

theorem middle_step (i t w : Nat) (W : List Nat)
    (hi : i<16) (hw : (buffer t).headD 0=w)
    (hW : ∀ z ∈ W,z≤18) (htrack : Tracks i W)
    (hop : ∀ S : List Nat,∀ c : Nat,operation i S c=evenTail S w c)
    (hguard : ∀ S ∈ table i,∀ A : List Nat,W=A++S → Guard i S (lowCarry t A)) :
    Tracks (i+1) (middle t W) := by
  simpa only [middle,hw] using prefix_step i t w W hi hW htrack hop hguard

private theorem reverse_take_three (A S : List Nat) (hlen : 3≤S.length) :
    (A++S).reverse.take 3=S.reverse.take 3 := by
  rw [List.reverse_append,
    List.take_append_of_le_length (by simpa only [List.length_reverse] using hlen)]

/-- The guard at stage5 follows from the actual carriedBit-one output,
not from an independently selected suffix history. -/
theorem source_guard (t : Nat) (W : List Nat)
    (houtput : (leftOdd t W 1).reverse.take 3=[8,8,14]) :
    ∀ S ∈ table 5,∀ A : List Nat,W=A++S → Guard 5 S (lowCarry t A) := by
  intro S hS A hword
  have hlen := word_length 5 S (by decide) hS
  have ht : 3≤(oddTail S (lowCarry t A)).length := by
    simp only [V3LateRefill.OriginalSuffix.oddTail,List.length_zipWith,norm_length,List.length_reverse,Nat.min_self,
      hlen,width]
    decide
  rw [hword,V3LateRefill.OriginalSuffix.odd_factor,
    reverse_take_three _ _ ht] at houtput
  exact houtput

/-- A low-carry guard is the exit of the entire actual word. -/
theorem low_guard (i t e : Nat) (W : List Nat)
    (hform : ∀ S : List Nat,∀ c : Nat,Guard i S c ↔ (norm 10 S c).2=e)
    (hlow : lowCarry t W=e) :
    ∀ S ∈ table i,∀ A : List Nat,W=A++S → Guard i S (lowCarry t A) := by
  intro S hS A hword
  apply (hform S (lowCarry t A)).mpr
  simpa only [hword,lowCarry,norm_append] using hlow

/-- Removing the already proved partial packet leaves the same actual
source remainder. One more known coefficient is moved into its prefix. -/
theorem cut_to_remainder (W K : List Nat) (htrack : Tracks 9 W)
    (hword : W=K++[12,13,16]) : Tracks 10 K := by
  obtain ⟨S,hS,A,hA⟩ := htrack
  have hm := step_mem 9 0 S (by decide) hS (by decide) (by trivial)
  have hs := source_cut S hS
  have he : K++[12,13,16]=(A++S.take 1++(S.drop 1).take 3)++[12,13,16] := by
    calc
      K++[12,13,16]=W := hword.symm
      _=A++S := hA
      _=A++((S.take 1++(S.drop 1).take 3)++[12,13,16]) :=
        congrArg (fun T : List Nat => A++T) hs
      _=(A++S.take 1++(S.drop 1).take 3)++[12,13,16] := by
        simp only [List.append_assoc]
  refine ⟨(S.drop 1).take 3,hm,A++S.take 1,?_⟩
  exact List.append_cancel_right he

theorem final_word_terminal (W : List Nat) (htrack : Tracks 16 W) :
    ∃ A : List Nat,W=A++[15] := by
  obtain ⟨S,hS,A,hA⟩ := htrack
  have hs := final_suffix S hS
  refine ⟨A++S.take 2,?_⟩
  calc
    W=A++S := hA
    _=A++(S.take 2++[15]) := congrArg (fun T : List Nat => A++T) hs
    _=(A++S.take 2)++[15] := by rw [List.append_assoc]

/-- The original prefix supplies its actual last two bounded symbols.
The earlier word, including its entire U reserve, stays in the prefix. -/
theorem initial_tracks (P : List Nat) (hP : ∀ z ∈ P,z≤18) (hlen : 2≤P.length) :
    Tracks 0 (P++[14,14]) := by
  have hrlen : 2≤P.reverse.length := by simpa only [List.length_reverse] using hlen
  cases hr : P.reverse with
  | nil =>
    rw [hr] at hrlen
    simp only [List.length_nil] at hrlen
    omega
  | cons y T =>
    cases T with
    | nil =>
      rw [hr] at hrlen
      simp only [List.length_cons,List.length_nil] at hrlen
      omega
    | cons x A =>
      have hshape : P=A.reverse++[x,y] := by
        have h := congrArg List.reverse hr
        simpa [List.reverse_cons,List.append_assoc] using h
      have hx : x≤18 := hP x (by rw [hshape]; simp)
      have hy : y≤18 := hP y (by rw [hshape]; simp)
      have hm : [x,y,14,14]∈table 0 := by
        simp only [table]
        apply List.mem_flatMap.mpr
        refine ⟨x,List.mem_range.mpr (by omega),?_⟩
        apply List.mem_map.mpr
        exact ⟨y,List.mem_range.mpr (by omega),rfl⟩
      refine ⟨[x,y,14,14],hm,A.reverse,?_⟩
      rw [hshape]
      simp only [List.append_assoc,List.cons_append,List.nil_append]

#print axioms odd_step
#print axioms even_step
#print axioms source_guard
#print axioms low_guard
#print axioms cut_to_remainder
#print axioms final_word_terminal
#print axioms initial_tracks
end V3LateRefill.SourceTerminalSemantics
