import P196.Boundaries.Seam76.AdjustableEntry.PhaseSixAdjustable

namespace N76FlexibleCaps.AdjustableEntry
open Agent120.Neutral MovingWall N76CycleLift N76Construction
open N76FlexibleCaps.PhaseFiveEntry
set_option Elab.async false

def entryPrefix (U : List Nat) : List Nat := resetTarget (10 :: U)
def entryMiddle (U : List Nat) : List Nat := bridgeMiddle (entryPrefix U)

private theorem bridge_one_small (D : List Nat) (z : Nat)
    (hD : ∀ x ∈ D, x ≤ 18) (hz : z ≤ 2) :
    ∃ B, (∀ x ∈ B, x ≤ 18) ∧
      bridgeMiddle (1 :: (D ++ [z]))=10 :: (B ++ [z]) := by
  let c := (norm 10 D 0).2
  let e := (norm 10 D.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) D 0 hD (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) D.reverse 0
    (fun x hx => hD x (List.mem_reverse.mp hx)) (by decide)
  have hz0 : z/10=0 := by omega
  have hzm : z%10=z := by omega
  have hzc0 : (z+c)/10=0 := by omega
  have hzcm : (z+c)%10=z+c := by omega
  have he0 : (1+e)/10=0 := by omega
  have hem : (1+e)%10=1+e := by omega
  have hlow : norm 10 (1 :: (D ++ [z])) 1=
      (2 :: ((norm 10 D 0).1 ++ [z+c]),0) := by
    simp [norm,norm_append,show (norm 10 D 0).2=c from rfl,hzc0,hzcm]
  have hhigh : norm 10 (1 :: (D ++ [z])).reverse 0=
      (z :: ((norm 10 D.reverse 0).1 ++ [1+e]),0) := by
    simp [List.reverse_cons,List.reverse_append,norm_append,norm,hz0,hzm,
      show (norm 10 D.reverse 0).2=e from rfl,he0,hem]
  let X := (norm 10 D 0).1 ++ [z+c]
  let Y := (1+e) :: (norm 10 D.reverse 0).1.reverse
  let B := List.zipWith (· + ·) X Y
  have hlen : X.length=Y.length := by simp [X,Y,norm_length]
  have hform : bridgeMiddle (1 :: (D ++ [z]))=10 :: (B ++ [z]) := by
    unfold bridgeMiddle
    rw [hlow,hhigh]
    have hz' := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [0]) (l₂' := [z]) hlen
    simpa [X,Y,B,List.reverse_append,List.append_assoc] using hz'
  have hP : ∀ x ∈ 1 :: (D ++ [z]), x≤18 := by
    intro x hx
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | hx | rfl
    · decide
    · exact hD x hx
    · omega
  refine ⟨B,?_,hform⟩
  intro x hx
  apply (bridge_middle_bounds _ hP).2 x
  rw [hform]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)

/-- Prefixing the free word by10 fixes the resulting actual bridge head
at10; the opposite reset keeps its final coefficient in1..2. -/
theorem reset_bridge_shape (U : List Nat) (hU : ∀ x ∈ U, x≤18) :
    ∃ B z, 1≤z ∧ z≤2 ∧ (∀ x ∈ B, x≤18) ∧
      entryMiddle U=10 :: (B ++ [z]) := by
  let T := 10 :: U
  have hT : ∀ x ∈ T, x≤18 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · exact hU x hx
  have hcu := norm_carry_le_one 10 (by decide) U.reverse 0
    (fun x hx => hU x (List.mem_reverse.mp hx)) (by decide)
  have heT : (norm 10 T.reverse 0).2=1 := by
    change (norm 10 (10 :: U).reverse 0).2=1
    rw [List.reverse_cons,norm_append]
    change (10+(norm 10 U.reverse 0).2)/10=1
    omega
  have hcT := norm_carry_le_one 10 (by decide) T 0 hT (by decide)
  obtain ⟨_,_,_,_,hP,_⟩ := reset_middle_summary T hT
  have hD : ∀ x ∈ pairMiddle T, x≤18 := by
    intro x hx
    apply hP x
    simp [resetTarget,hx]
  obtain ⟨B,hB,hform⟩ := bridge_one_small (pairMiddle T) (1+(norm 10 T 0).2) hD (by omega)
  refine ⟨B,1+(norm 10 T 0).2,by omega,by omega,hB,?_⟩
  change bridgeMiddle (resetTarget T)=_
  rw [resetTarget,heT]
  exact hform

/-- The two ports needed by the terminal7 continuation are actual full
normalization exits of the same constructed middle. -/
theorem reset_bridge_ports (U : List Nat) (hU : ∀ x ∈ U, x≤18) :
    (entryMiddle U).length=U.length+4 ∧ (∀ x ∈ entryMiddle U, x≤18) ∧
      (norm 10 (entryMiddle U) 1).2=0 ∧
      (norm 10 (entryMiddle U ++ [3]).reverse 0).2=1 := by
  have hT : ∀ x ∈ 10 :: U, x≤18 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · exact hU x hx
  obtain ⟨_,_,_,_,hP,hPlen⟩ := reset_middle_summary (10 :: U) hT
  obtain ⟨hAlen,hA⟩ := bridge_middle_bounds _ hP
  obtain ⟨B,z,hz0,hz,hB,hform⟩ := reset_bridge_shape U hU
  have hpre : ∀ x ∈ 10 :: B, x≤18 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · exact hB x hx
  have hlc := norm_carry_le_one 10 (by decide) (10 :: B) 1 hpre (by decide)
  have hR : ∀ x ∈ B ++ [z,3], x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hB x hx
    · omega
    · decide
  have hhc := norm_carry_le_one 10 (by decide) (B ++ [z,3]).reverse 0
    (fun x hx => hR x (List.mem_reverse.mp hx)) (by decide)
  refine ⟨?_,hA,?_,?_⟩
  · change (bridgeMiddle (resetTarget (10 :: U))).length=_
    rw [hAlen,hPlen]
    simp
  · rw [hform]
    change (norm 10 ((10 :: B) ++ [z]) 1).2=0
    rw [norm_append]
    change (z+(norm 10 (10 :: B) 1).2)/10=0
    omega
  · have hrev : (entryMiddle U ++ [3]).reverse=(B ++ [z,3]).reverse ++ [10] := by
      rw [hform]
      simp [List.reverse_append,List.append_assoc]
    rw [hrev,norm_append]
    change (10+(norm 10 (B ++ [z,3]).reverse 0).2)/10=1
    omega

/-- Both original transitions share exactly the phase6 word supplied by
the backward connector and the same phase7 middle carrying the proved ports. -/
theorem two_original_entries (U : List Nat) (hU : ∀ x ∈ U, x≤18) :
    mwedgeOK 10 (localEdge 5 (predecessor 1 (resetMiddle (10 :: U)))
      (word 7 1 8 3 4 (entryPrefix U ++ [0])))=true ∧
    mwedgeOK 10 (localEdge 6 (word 7 1 8 3 4 (entryPrefix U ++ [0]))
      (incomingTail 16 7 (entryMiddle U ++ [3])))=true := by
  have hT : ∀ x ∈ 10 :: U, x≤18 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · exact hU x hx
  obtain ⟨_,_,_,_,hP,_⟩ := reset_middle_summary (10 :: U) hT
  exact ⟨phase5_reset_entry 1 (10 :: U) (by decide) hT,
    phase6_adjustable_entry 3 (entryPrefix U) (by decide) hP⟩

theorem two_entries_width18 (U : List Nat) (hU : ∀ x ∈ U, x≤18)
    (hlen : U.length=10) :
    (predecessor 1 (resetMiddle (10 :: U))).length=18 ∧
    (word 7 1 8 3 4 (entryPrefix U ++ [0])).length=18 ∧
    (incomingTail 16 7 (entryMiddle U ++ [3])).length=18 := by
  obtain ⟨h5,h6⟩ := two_original_entries U hU
  have w5 : (predecessor 1 (resetMiddle (10 :: U))).length=18 := by
    simp [predecessor,resetMiddle,hlen]
  have w6 := (accepted_width_eq 5 (by decide) _ _ h5).trans w5
  exact ⟨w5,w6,(accepted_width_eq 6 (by decide) _ _ h6).trans w6⟩

#print axioms reset_bridge_shape
#print axioms reset_bridge_ports
#print axioms two_original_entries
#print axioms two_entries_width18
end N76FlexibleCaps.AdjustableEntry
