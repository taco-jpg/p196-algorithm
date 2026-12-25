import P196.NeutralNineCap.EightBulkOuterTail
import P196.N228RootSuffixObstruction.Bridge

/-! A physical right-tail constraint after the actual first moving crop.
The alphabet[1,5,10,14] also occurs in the earlier LEFT scalar-six certificate;
that five-edge left theorem is not used as a substitute for these three
RIGHT edges. This composition reuses the existing suffix-window splits
and TerminalRightEnd. All carries belong to the same actual source row.
No finite tail table or cap census is introduced.
-/
namespace NeutralNineCap.EightBulkAfterCropTail

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

macro "existingEightAfterCropWindow8" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkOuterTail
    `NeutralNineCap.EightBulkOuterTail.after8_window))

private def frame9 (l : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[5],[],[5],true,true,[6],[],[5],true,true,[],[10]⟩

private theorem window9 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 9) X Z) :
    window X (lowInAt r 9) 0 [5+exitCarry X (lowInAt r 9)] [] [5]=Z++[10] := by
  change Accept (frame9 (lowInAt r 9)) X Z at h
  have hb := exit_bound X (lowInAt r 9) (lowInAt_le r 9) h.1
  have he : exitCarry X (lowInAt r 9)=0 ∨ exitCarry X (lowInAt r 9)=1 := by omega
  rcases he with he|he
  all_goals simpa [frameWindow,frame9,he] using h.2.2.1

private theorem fields10 (r : Nat) :
    TerminalRightEnd.Fields (rightFrameAtCut r 10)
      (highAAt r 10) (highAAt r 10) := by
  exact ⟨lowInAt_le r 10,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Symbolic two-cell evaluation, with the actual prefix carry kept
as an argument. This is an arithmetic identity, not a finite table. -/
private theorem even_pair (x c : Nat) (hx : x≤18) (hc : c≤1) :
    evenTail [x,10] c 0 4=[(x+c)/10+(x+1)%10,5] := by
  have hq : (x+c)/10≤1 := by omega
  have hm : (10+(x+c)/10)%10=(x+c)/10 := by omega
  have hd : (10+(x+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem odd_single (b d : Nat) :
    oddTail [b] d 5=[(b+d)%10+b%10,10+(b+d)/10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry]

/-- Three complete actual right-frame edges constrain the penultimate
phase8 coefficient at arbitrary width and every spatial cut. The target
rows remain independent, and no carry is guessed or shared across rows. -/
theorem phase8_penultimate (r : Nat) (P : List Nat) (x : Nat)
    (X9 X10 X11 : List Nat)
    (h8 : Accept (rightFrameAtCut r 8) (P++[x,10]) X9)
    (h9 : Accept (rightFrameAtCut r 9) X9 X10)
    (h10 : Accept (rightFrameAtCut r 10) X10 X11) :
    x∈[1,5,10,14] := by
  have hx : x≤18 := h8.1 x (by simp)
  let c := exitCarry P (lowInAt r 8)
  have hc : c≤1 := exit_bound P (lowInAt r 8) (lowInAt_le r 8)
    (fun a ha => h8.1 a (List.mem_append_left [x,10] ha))
  let b := (x+c)/10+(x+1)%10
  have hw8 := existingEightAfterCropWindow8 r (P++[x,10]) X9 h8
  obtain ⟨W,hW⟩ := even_window_split P [10] x (lowInAt r 8) 0 4 (highAAt r 8)
  have he8 : W++[b,5]=X9++[5] := by
    have hh := hW.symm.trans hw8
    change W++evenTail [x,10] c 0 4=X9++[5] at hh
    rw [even_pair x c hx hc] at hh
    exact hh
  have hX9 : X9=W++[b] := by
    have hh : (W++[b])++[5]=X9++[5] := by
      simpa only [List.append_assoc,List.singleton_append] using he8
    exact (List.append_cancel_right hh).symm
  let d := exitCarry W (lowInAt r 9)
  have hd : d≤1 := exit_bound W (lowInAt r 9) (lowInAt_le r 9) (by
    intro a ha
    apply h9.1 a
    rw [hX9]
    exact List.mem_append_left [b] ha)
  have hw9 := window9 r X9 X10 h9
  rw [hX9] at hw9
  obtain ⟨V,hV⟩ := odd_window_split W [b] (lowInAt r 9) 5
  have he9 : V++[(b+d)%10+b%10,10+(b+d)/10]=X10++[10] := by
    have hh := hV.symm.trans hw9
    change V++oddTail [b] d 5=X10++[10] at hh
    rw [odd_single b d] at hh
    exact hh
  have he : 10+(b+d)/10=10 := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) he9
    simpa using hh
  have hbd : b+d<10 := by omega
  have hb : b<10 := by omega
  have hz : (b+d)%10+b%10=2*b+d := by
    rw [Nat.mod_eq_of_lt hbd,Nat.mod_eq_of_lt hb]
    omega
  have hX10 : X10=V++[2*b+d] := by
    rw [hz,he] at he9
    have hh : (V++[2*b+d])++[10]=X10++[10] := by
      simpa only [List.append_assoc,List.singleton_append] using he9
    exact (List.append_cancel_right hh).symm
  have ht := TerminalRightEnd.last_coefficient (rightFrameAtCut r 10)
    (highAAt r 10) (highAAt r 10) (fields10 r) V X11 (2*b+d) (by
      rw [←hX10]
      exact h10)
  have hb26 : b=2 ∨ b=6 := by rcases ht with ht|ht <;> omega
  have hq : (x+c)/10≤1 := by omega
  have hqc : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  have hxs : x=1 ∨ x=5 ∨ x=10 ∨ x=14 := by
    rcases hb26 with hb2|hb6
    · change (x+c)/10+(x+1)%10=2 at hb2
      rcases hqc with hq0|hq1 <;> omega
    · change (x+c)/10+(x+1)%10=6 at hb6
      rcases hqc with hq0|hq1 <;> omega
  simpa only [List.mem_cons,List.mem_nil_iff,or_false] using hxs

/-- The free-cap form retains all three complete bulk-plus-cap rows. -/
theorem phase8_cap_penultimate (r : Nat) (R8 R9 R10 R11 P : List Nat) (x : Nat)
    (hroot : R8=P++[x,10])
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9))
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11)) :
    x∈[1,5,10,14] := by
  apply phase8_penultimate r (wordAt r 8++P) x
    (wordAt r 9++R9) (wordAt r 10++R10) (wordAt r 11++R11) _ h9 h10
  simpa only [hroot,List.append_assoc] using h8

/-- The actual moving crop supplies tail10; the following three right
edges then restrict the preceding full-row coefficient. At very small
width that coefficient may lie in the bulk, so it is not silently claimed
to belong to the free cap. -/
theorem first_crop_full_tail (r : Nat) (R7 R8 R9 R10 R11 : List Nat)
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9))
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11)) :
    ∃ P x, wordAt r 8++R8=P++[x,10] ∧ x∈[1,5,10,14] := by
  obtain ⟨_,_,⟨Q,hQ⟩,_⟩ := EightBulkOuterTail.first_crop_outer_tail r R7 R8 R9 h7 h8
  have hn : wordAt r 8++Q≠[] := by
    intro hh
    have hl := congrArg List.length hh
    simp only [List.length_append,wordAt_length,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat (wordAt r 8++Q) with hz|⟨P,x,hP⟩
  · exact False.elim (hn hz)
  · rw [List.concat_eq_append] at hP
    have hx : wordAt r 8++R8=P++[x,10] := by
      rw [hQ,←List.append_assoc,hP]
      simp only [List.append_assoc,List.singleton_append]
    refine ⟨P,x,hx,?_⟩
    apply phase8_penultimate r P x (wordAt r 9++R9) (wordAt r 10++R10)
      (wordAt r 11++R11) _ h9 h10
    rw [←hx]
    exact h8

#print axioms phase8_penultimate
#print axioms phase8_cap_penultimate
#print axioms first_crop_full_tail
end NeutralNineCap.EightBulkAfterCropTail
