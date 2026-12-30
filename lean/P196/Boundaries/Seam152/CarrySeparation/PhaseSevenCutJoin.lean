import P196.Boundaries.Seam152.CarrySeparation.SevenFrameLiteralBridge

/-! Exact moving cut at the first nonzero displacement, followed by the
phase8 right border. These are literal public frame checks, not a finite
survival experiment or a claim of closure in the original checker. -/
namespace N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
set_option Elab.async false

theorem phase7_exact_cut (Q Z : List Nat) : Accept f7 Q Z ↔
    ∃ A : List Nat, Q=8::A ∧ bounded A ∧ exitCarry A.reverse 0=1 ∧
      Z=NeutralRunInverse.aligned A 0 0++[10+exitCarry A 0] := by
  rw [accept7]
  constructor
  · rintro ⟨b,h,w⟩
    cases Q with
    | nil => simp [odd_window,NeutralRunInverse.aligned,digits,exitCarry] at w
    | cons x A =>
      have bx := b x (by simp)
      have ba : bounded A := fun z hz => b z (by simp [hz])
      have g := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using ba)
      rw [high_cons] at h
      rw [odd_window,aligned_cons] at w
      simp only [List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,List.cons.injEq] at w
      have hx : x=8 := by omega
      have hg : exitCarry A.reverse 0=1 := by omega
      subst x
      refine ⟨A,rfl,ba,hg,?_⟩
      simpa [exitCarry,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using w.2.symm
  · rintro ⟨A,rfl,b,g,rfl⟩
    refine ⟨?_,?_,?_⟩
    · intro x hx; simp only [List.mem_cons] at hx
      rcases hx with rfl|hx
      · decide
      · exact b x hx
    · rw [high_cons,g]
    · rw [odd_window,aligned_cons,g]
      simp [exitCarry,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

-- At phase8 the final actual coefficient is 10+c. Both carries
-- are computed from the complete word; the right border is 5+c.
theorem phase8_tail_window (M : List Nat) (c : Nat) (hc : c≤1)
    (b : bounded M) :
    window (M++[10+c]) 1 0 [4+exitCarry (M++[10+c]) 1]
      [7+exitCarry (M++[10+c]).reverse 0] [] =
    List.zipWith (·+·) (digits M 1 ++ [(10+c+exitCarry M 1)%10])
      ([7+exitCarry M.reverse 1]++(digits M.reverse 1).reverse) ++ [5+c] := by
  have e := exit_bound M 1 (by decide) b
  have d : (10+c+exitCarry M 1)/10=1 := by omega
  have dc : (10+c)/10=1 := by omega
  have mc : (10+c)%10=c := by omega
  unfold window
  simp only [digits_append,exit_append,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,digits,exitCarry,d,dc,mc,Nat.add_zero,List.append_nil,List.cons_append]
  have hz := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [5]) (l₂' := [c])
    (show (digits M 1 ++ [(10+c+exitCarry M 1)%10]).length =
      ([7+exitCarry M.reverse 1]++(digits M.reverse 1).reverse).length by simp [digits_length,Nat.add_comm])
  simpa [List.append_assoc,Nat.add_comm] using hz

theorem phase8_exists_tail (M : List Nat) (c : Nat) (hc : c≤1) (b : bounded M) :
    (∃ Z, Accept f8 (M++[10+c]) Z) ↔ c=0 := by
  have bw : bounded (M++[10+c]) := by
    intro x hx
    simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with hx|rfl
    · exact b x hx
    · omega
  have h := phase8_tail_window M c hc b
  constructor
  · rintro ⟨Z,hz⟩
    have hw := (accept8 _ _).mp hz
    rw [h] at hw
    have he := congrArg (fun L : List Nat => L.getLastD 0) hw.2
    simp at he
    omega
  · intro h0
    subst c
    refine ⟨List.zipWith (·+·) (digits M 1 ++ [(10+0+exitCarry M 1)%10])
      ([7+exitCarry M.reverse 1]++(digits M.reverse 1).reverse), (accept8 _ _).mpr ⟨bw,?_⟩⟩
    simpa using h

theorem aligned_bounded (A : List Nat) (l h : Nat) : bounded (NeutralRunInverse.aligned A l h) := by
  induction A generalizing l with
  | nil => simp [bounded,NeutralRunInverse.aligned,digits]
  | cons x A ih =>
    rw [aligned_cons]
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl|hz
    · omega
    · exact ih _ z hz

/-- Exact characterization of the phase7 moving cut that can also pass
phase8. The terminal 10 is forced, not chosen as a sufficient ansatz. -/
theorem phase7_8_join_iff (Q Z : List Nat) :
    (Accept f7 Q Z ∧ ∃ W, Accept f8 Z W) ↔
    ∃ A : List Nat, Q=8::A ∧ bounded A ∧ exitCarry A.reverse 0=1 ∧
      exitCarry A 0=0 ∧ Z=NeutralRunInverse.aligned A 0 0++[10] := by
  constructor
  · rintro ⟨h7,h8⟩
    obtain ⟨A,rfl,b,g,rfl⟩ := (phase7_exact_cut _ _).mp h7
    have hc := exit_bound A 0 (by decide) b
    have h0 := (phase8_exists_tail (NeutralRunInverse.aligned A 0 0) (exitCarry A 0) hc (aligned_bounded _ _ _)).mp h8
    exact ⟨A,rfl,b,g,h0,by simp [h0]⟩
  · rintro ⟨A,rfl,b,g,h0,rfl⟩
    constructor
    · apply (phase7_exact_cut _ _).mpr
      exact ⟨A,rfl,b,g,by simp [h0]⟩
    · exact (phase8_exists_tail (NeutralRunInverse.aligned A 0 0) 0 (by decide) (aligned_bounded _ _ _)).mpr rfl

-- A constructive local alternative to the leading11 ansatz. This gives
-- both complete literal frame equations for an arbitrary bounded interior.
theorem phase7_8_free_middle (M : List Nat) (b : bounded M) :
    let A := [10]++M++[0]
    Accept f7 (8::A) (NeutralRunInverse.aligned A 0 0++[10]) ∧
      ∃ W, Accept f8 (NeutralRunInverse.aligned A 0 0++[10]) W := by
  let A := [10]++M++[0]
  have ba : bounded A := by
    intro x hx
    simp only [A,List.mem_append,List.mem_singleton] at hx
    rcases hx with (rfl|hx)|rfl
    · decide
    · exact b x hx
    · decide
  have h := exit_bound M 1 (by decide) b
  have hr := exit_bound M.reverse 0 (by decide) (by simpa [bounded] using b)
  have h0 : exitCarry A 0=0 := by
    simp only [A,exit_append,exitCarry]
    change (0+exitCarry M 1)/10=0
    omega
  have g : exitCarry A.reverse 0=1 := by
    simp only [A,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,exit_append,exitCarry]
    change (10+exitCarry M.reverse 0)/10=1
    omega
  exact (phase7_8_join_iff _ _).mpr ⟨A,rfl,ba,g,h0,rfl⟩

#print axioms phase7_exact_cut
#print axioms phase8_tail_window
#print axioms phase8_exists_tail
#print axioms aligned_bounded
#print axioms phase7_8_join_iff
#print axioms phase7_8_free_middle
end N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
