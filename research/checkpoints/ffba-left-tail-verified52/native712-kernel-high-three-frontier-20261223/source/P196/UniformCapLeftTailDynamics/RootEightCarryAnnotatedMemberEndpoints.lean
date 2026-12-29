import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedPrefixInverse

/-! Exact endpoint semantics for a member of the accepted annotated inverse.
These statements concern the complete emitted row, with both recorded
endpoint inlets retained. They do not assert a physical extension.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open CarryAnnotatedPrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace CarryAnnotatedMemberEndpoints

theorem prefix_member_length_and_reverse_exits
    (ys seed : List Nat) (l i r s p : Nat) (row : EndpointRow)
    (hrow : row∈prefixPreimagesWithPorts ys seed l i r s p) :
    row.1.length=ys.length ∧
      exitCarry row.1.reverse row.2.1=r ∧
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned row.1 l row.2.1).reverse
        row.2.2=s := by
  induction ys generalizing seed l i r s p row with
  | nil =>
    change row∈[([],r,s)] at hrow
    rcases List.mem_cons.mp hrow with heq | hempty
    · subst row
      exact ⟨rfl,rfl,rfl⟩
    · cases hempty
  | cons y ys ih =>
    simp only [prefixPreimagesWithPorts] at hrow
    rcases List.mem_flatMap.mp hrow with ⟨a,ha,hrow⟩
    rcases List.mem_flatMap.mp hrow with ⟨b,hb,hrow⟩
    rcases List.mem_flatMap.mp hrow with ⟨c,hc,hrow⟩
    let g := (a+l)%10+(a+b)%10
    change row∈(if (a+b)/10=r ∧ (g+c)/10=s ∧ (g+i)%10+p=y then
      (prefixPreimagesWithPorts ys seed.tail ((a+l)/10) ((g+i)/10)
        b c ((g+c)%10)).map (prependEndpoint a)
      else []) at hrow
    by_cases hguard : (a+b)/10=r ∧ (g+c)/10=s ∧ (g+i)%10+p=y
    · rw [if_pos hguard] at hrow
      rcases List.mem_map.mp hrow with ⟨tail,htail,heq⟩
      have htailState :=
        ih (seed := seed.tail) (l := (a+l)/10) (i := (g+i)/10)
          (r := b) (s := c) (p := (g+c)%10) (row := tail) htail
      have hAligned :
          N152CarrySeparation.NeutralRunInverse.aligned (a::tail.1) l tail.2.1 =
            g::N152CarrySeparation.NeutralRunInverse.aligned
              tail.1 ((a+l)/10) tail.2.1 := by
        simpa only [htailState.2.1] using
          (N152CarrySeparation.NeutralRunInverse.aligned_cons a tail.1 l tail.2.1)
      have hCurrent :
          (prependEndpoint a tail).1.length=(y::ys).length ∧
          exitCarry (prependEndpoint a tail).1.reverse
            (prependEndpoint a tail).2.1=r ∧
          exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned
              (prependEndpoint a tail).1 l (prependEndpoint a tail).2.1).reverse
            (prependEndpoint a tail).2.2=s := by
        refine ⟨?_,?_,?_⟩
        · change (a::tail.1).length=(y::ys).length
          simpa only [List.length_cons] using congrArg Nat.succ htailState.1
        · change exitCarry (a::tail.1).reverse tail.2.1=r
          calc
            exitCarry (a::tail.1).reverse tail.2.1 =
                (a+exitCarry tail.1.reverse tail.2.1)/10 :=
              annotated_exit_reverse_cons a tail.1 tail.2.1
            _ = (a+b)/10 := by rw [htailState.2.1]
            _ = r := hguard.1
        · change exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned
              (a::tail.1) l tail.2.1).reverse tail.2.2=s
          calc
            exitCarry
                (N152CarrySeparation.NeutralRunInverse.aligned
                  (a::tail.1) l tail.2.1).reverse tail.2.2 =
                exitCarry
                  (g::N152CarrySeparation.NeutralRunInverse.aligned
                    tail.1 ((a+l)/10) tail.2.1).reverse tail.2.2 :=
              congrArg (fun X : List Nat => exitCarry X.reverse tail.2.2) hAligned
            _ = (g+exitCarry
                (N152CarrySeparation.NeutralRunInverse.aligned
                  tail.1 ((a+l)/10) tail.2.1).reverse tail.2.2)/10 :=
              annotated_exit_reverse_cons g
                (N152CarrySeparation.NeutralRunInverse.aligned
                  tail.1 ((a+l)/10) tail.2.1) tail.2.2
            _ = (g+c)/10 := by rw [htailState.2.2]
            _ = s := hguard.2.1
      exact Eq.mp (congrArg (fun e : EndpointRow =>
        e.1.length=(y::ys).length ∧
          exitCarry e.1.reverse e.2.1=r ∧
          exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned e.1 l e.2.1).reverse
            e.2.2=s) heq) hCurrent
    · rw [if_neg hguard] at hrow
      cases hrow

theorem inv_member_length_and_reverse_exits
    (ys seed : List Nat) (l r p : Nat) (row : EndpointRow)
    (hrow : row∈invWithPorts ys seed l r p) :
    row.1.length=ys.length ∧
      exitCarry row.1.reverse row.2.1=r ∧
      (exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned row.1 l row.2.1).reverse
          row.2.2=0 ∨
        exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned row.1 l row.2.1).reverse
          row.2.2=1) := by
  change row∈prefixPreimagesWithPorts ys seed l 0 r 0 p ++
    prefixPreimagesWithPorts ys seed l 0 r 1 (p+1) at hrow
  rcases List.mem_append.mp hrow with hzero | hone
  · have h := prefix_member_length_and_reverse_exits ys seed l 0 r 0 p row hzero
    exact ⟨h.1,h.2.1,Or.inl h.2.2⟩
  · have h := prefix_member_length_and_reverse_exits ys seed l 0 r 1 (p+1) row hone
    exact ⟨h.1,h.2.1,Or.inr h.2.2⟩

end CarryAnnotatedMemberEndpoints
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.CarryAnnotatedMemberEndpoints.prefix_member_length_and_reverse_exits
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedMemberEndpoints.inv_member_length_and_reverse_exits
