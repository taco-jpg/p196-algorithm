import P196.Boundaries.V3Junctions.JunctionTail.EvenSplice

/-! One explicit all-width predecessor family for the surviving neutral suffix.
The entering carry and high-U digit are actual normalization outputs. -/
namespace V3BackwardCompatibility
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def nineBirthPrefix (t : Nat) (A : List Nat) : List Nat :=
  List.zipWith (·+·)
    ((norm 10 A (mwcU 10 (B t) (U t))).1 ++
      [1+(norm 10 A (mwcU 10 (B t) (U t))).2])
    ((norm 10 (U t).reverse
      (mweJb 10 (B t) (U t) (A++[1,8,3,1,4]) (V t) (C t))).1.headD 0 ::
      (norm 10 A.reverse 0).1.reverse)

/-- This is a complete accepted raw splice, with an explicit computed prefix.
It supplies a predecessor, not a returned junction or a multi-step chain. -/
theorem phase0_nine_birth (t : Nat) (A : List Nat)
    (ht : t%6=0) (hA : ∀ v ∈ A, v≤18) :
    mwNextJ 10 (B t) (U t) (A++[1,8,3,1,4]) (V t) (C t) =
      U (t+1) ++ ((nineBirthPrefix t A++[9,11,4,5]) ++ V (t+1)) := by
  have hJ : ∀ v ∈ A++[1,8,3,1,4], v≤18 := by
    intro v hv
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with hv | rfl | rfl | rfl | rfl | rfl
    · exact hA v hv
    all_goals decide
  have hb : ∀ v ∈ (A++[1,8,3,1])++[4], v≤18 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hJ
  have hc := norm_carry_le_one 10 (by decide) A _ hA
    (background_hyp t (A++[1,8,3,1,4]) hJ).cU_le
  have hcdiv : (1+(norm 10 A (mwcU 10 (B t) (U t))).2)/10=0 := by omega
  have hcmod : (1+(norm 10 A (mwcU 10 (B t) (U t))).2)%10=
      1+(norm 10 A (mwcU 10 (B t) (U t))).2 := by omega
  have hr : rightCarry t=1 := by simp [rightCarry,ht]
  let z := (norm 10 (U t).reverse
    (mweJb 10 (B t) (U t) ((A++[1,8,3,1])++[4]) (V t) (C t))).1.headD 0
  have hs := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁ := (norm 10 A (mwcU 10 (B t) (U t))).1 ++
      [1+(norm 10 A (mwcU 10 (B t) (U t))).2])
    (l₂ := z :: (norm 10 A.reverse 0).1.reverse)
    (l₁' := [8,3,1,4]) (l₂' := [1,8,3,1]) (by simp [norm_length])
  have hm : evenMiddle t (A++[1,8,3,1]) 4=nineBirthPrefix t A++[9,11,4,5] := by
    simpa [evenMiddle,nineBirthPrefix,norm_append,norm_cons,hr,hcdiv,hcmod,z,
      List.append_assoc] using hs
  have hfull := (even_splice_iff t (A++[1,8,3,1])
    (nineBirthPrefix t A++[9,11,4,5]) 4 (by omega) hb).mpr
      ⟨by simp [tailAllowed,ht],hm⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using hfull

#print axioms phase0_nine_birth
end V3BackwardCompatibility
