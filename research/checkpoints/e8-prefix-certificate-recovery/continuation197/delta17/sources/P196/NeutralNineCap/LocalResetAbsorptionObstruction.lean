import P196.NeutralNineCap.LocalResetAbsorptionFamily

/-! No uniform local growing-absorption bound follows from canonical
bounded caps, their actual head values, and three alternating clocks.
The parameterized original family is reused without any new census.
No indefinitely alternating orbit or actual196 reachability is asserted. -/
namespace NeutralNineCap.LocalResetAbsorptionObstruction
open P196.Agent3
open NeutralNineCap.LocalResetAbsorptionFamily
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- Every cap is already trimmed in its own stock phase. -/
def Local010 (B : List Nat) : Prop :=
  let M := (Charge.step 6 B).2
  let F := (Charge.step 12 M).2
  (∀ x,x∈B→x≤18) ∧ (∀ x,x∈M→x≤18) ∧ (∀ x,x∈F→x≤18) ∧
  Charge.trim 6 B=B ∧ Charge.trim 12 M=M ∧ Charge.trim 6 F=F ∧
  B.headD 0=8 ∧ M.headD 0=17 ∧ F.headD 0=8 ∧
  (Charge.normalize B.reverse 0).2=0 ∧
  (Charge.normalize M.reverse 1).2=1 ∧
  (Charge.normalize F.reverse 0).2=0

/-- Raw-to-trim loss on the growing half of the original flat/growing
pair. Local010 supplies the actual growing-branch clock. -/
def growingAbsorption (B : List Nat) : Nat :=
  let M := (Charge.step 6 B).2
  (Charge.rawOne 12 1 M).length-(Charge.step 12 M).2.length

private theorem trim_last (c d : Nat) (xs : List Nat) (hne : d≠c) :
    Charge.trim c (xs ++ [d])=xs ++ [d] := by
  simp [Charge.trim,List.reverse_append,List.dropWhile_cons,hne]

private theorem family_trimmed (n : Nat) :
    Charge.trim 6 (sourceCap n)=sourceCap n ∧
    Charge.trim 12 (middleCap n)=middleCap n ∧
    Charge.trim 6 finalCap=finalCap := by
  have hs : sourceCap n=
      (([8,12,9,0] ++ repeatWord [11,11,1,1] n) ++ [11,11]) ++ [1] := by
    simp [sourceCap,List.append_assoc]
  have hr : List.replicate ((4*n+2)+1) 3=
      List.replicate (4*n+2) 3 ++ List.replicate 1 3 :=
    List.replicate_append_replicate.symm
  have hm : middleCap n=
      ([17,4,9,2] ++ List.replicate (4*n+2) 3) ++ [3] := by
    simpa [middleCap,List.append_assoc,Nat.add_assoc] using
      congrArg (fun xs : List Nat=>[17,4,9,2] ++ xs) hr
  refine ⟨?_,?_,?_⟩
  · rw [hs]
    exact trim_last 6 1 _ (by omega)
  · rw [hm]
    exact trim_last 12 3 _ (by omega)
  · exact trim_last 6 5 [8,12,13,11] (by omega)

private theorem rawOne_length (c k : Nat) (B : List Nat) :
    (Charge.rawOne c k B).length=B.length+1 := by
  simp [Charge.rawOne,Charge.normalize_length,Nat.add_comm]

/-- Parameter-uniform witnesses are canonical in all three phases.
The growing absorption is exactly4*n+3, not merely a lower bound. -/
theorem canonical_family_absorption (n : Nat) :
    Local010 (sourceCap n) ∧ growingAbsorption (sourceCap n)=4*n+3 := by
  rcases arbitrary_growing_absorption n with
    ⟨hs,hm,hc0,hc1,hc2,_,hM,hF⟩
  rcases family_bounds n with ⟨hbB,hbM,hbF,hhB,hhM,hhF⟩
  rcases family_trimmed n with ⟨htB,htM,htF⟩
  constructor
  · dsimp only [Local010]
    rw [hs,hm]
    exact ⟨hbB,hbM,hbF,htB,htM,htF,hhB,hhM,hhF,hc0,hc1,hc2⟩
  · simpa only [growingAbsorption,hs,hm,rawOne_length,hM,hF] using
      (show 4*n+7+1-5=4*n+3 by omega)

/-- Any proposed constant is exceeded by one bounded canonical cap
with the original three clocks010. -/
theorem arbitrarily_large_canonical_growing_absorption (K : Nat) :
    ∃ B,Local010 B ∧ K<growingAbsorption B := by
  have h:=canonical_family_absorption K
  refine ⟨sourceCap K,h.1,?_⟩
  rw [h.2]
  omega

/-- A bounded-loss argument must use a stronger history hypothesis
than the local canonical cap, head, bound, and clock010 conditions. -/
theorem no_uniform_local_growing_absorption_bound :
    ¬∃ K : Nat,∀ B : List Nat,Local010 B→growingAbsorption B≤K := by
  rintro ⟨K,hK⟩
  rcases arbitrarily_large_canonical_growing_absorption K with ⟨B,hB,hlarge⟩
  have hsmall:=hK B hB
  omega

#print axioms canonical_family_absorption
#print axioms arbitrarily_large_canonical_growing_absorption
#print axioms no_uniform_local_growing_absorption_bound
end NeutralNineCap.LocalResetAbsorptionObstruction
