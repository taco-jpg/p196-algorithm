import P196.BoundaryProfiles.TwoEndedBoundary.States

/-! REPORT219 sections2--3: the exact two boundary carry branches and the
recursively selected infinite trajectory. These are endpoint-stream states;
no claim of one finite integer realizing an entire trajectory is made. -/
namespace PaperTwoEndedBoundary
open DecimalDigits

theorem highCarry_tail (q : Nat→Nat) (tau J : Nat)
    (htail : ∀j,J≤j→q j=9) (i : Nat) (hi : J≤i) : highCarry q tau i=tau := by
  classical
  have hn : ¬HasReset q i := by
    rintro ⟨j,hj,hq⟩
    exact hq (htail j (by omega))
  simp only [highCarry,dif_neg hn]

theorem high_unique_regular (s : State) (hS : Regular s) (r u : Nat→Nat)
    (hr : High (columns s) r) (hu : High (columns s) u) : r=u := by
  funext i
  obtain ⟨J,hJ,hn⟩:=hS i
  exact reset_forces_prefix (columns s) (columns s) r u J (columns_bounded s) hr hu
    (fun _ _=>rfl) hn i hJ

theorem high_solution_tail (q r : Nat→Nat) (J : Nat) (htail : ∀j,J≤j→q j=9)
    (hr : High q r) (i : Nat) (hi : J≤i) : r i=r J := by
  have hs (j : Nat) (hj : J≤j) : r j=r (j+1) := by
    rw [hr.2 j,htail j hj,carry_nine _ (hr.1 (j+1))]
  have hall (n : Nat) : r (J+n)=r J := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show J+(n+1)=(J+n)+1 by omega,←hs (J+n) (by omega),ih]
  have hh:=hall (i-J)
  simpa only [show J+(i-J)=i by omega] using hh

theorem high_boundary_parameter (s : State) (J : Nat)
    (htail : ∀j,J≤j→columns s j=9) (r : Nat→Nat) (hr : High (columns s) r) :
    r=highCarry (columns s) (r J) := by
  have hu:=highCarry_valid (columns s) (r J) (columns_bounded s) (hr.1 J)
  have he : r J=highCarry (columns s) (r J) J :=
    (highCarry_tail _ _ J htail J (by omega)).symm
  funext i
  by_cases hi : i≤J
  · exact backward_agree _ _ _ _ J hr hu (fun _ _=>rfl) he i hi
  · rw [high_solution_tail _ _ J htail hr i (by omega),highCarry_tail _ _ J htail i (by omega)]

theorem high_boundary_exhaustive (s : State) (hS : Boundary s) (r : Nat→Nat)
    (hr : High (columns s) r) :
    r=highCarry (columns s) 0 ∨ r=highCarry (columns s) 1 := by
  obtain ⟨J,hJ⟩:=hS
  have hp:=high_boundary_parameter s J hJ r hr
  have hb:=hr.1 J
  by_cases hz : r J=0
  · exact Or.inl (by simpa only [hz] using hp)
  · have ho : r J=1 := by omega
    exact Or.inr (by simpa only [ho] using hp)

theorem forward_carry_tail (q : Nat→Nat) (J : Nat)
    (hq : ∀i,q i≤18) (htail : ∀i,J≤i→q i=9) (i : Nat) (hi : J≤i) :
    carry q i=carry q J := by
  have hb:=carry_bounded q J (fun j _=>hq j) J (by omega)
  have hall (n : Nat) : carry q (J+n)=carry q J := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show J+(n+1)=(J+n)+1 by omega,carry,htail (J+n) (by omega),ih,carry_nine _ hb]
  have hh:=hall (i-J)
  simpa only [show J+(i-J)=i by omega] using hh

theorem highOutput_tail (q r : Nat→Nat) (tau J : Nat) (ht : tau≤1)
    (hq : ∀j,J≤j→q j=9) (hr : ∀j,J≤j→r j=tau) (i : Nat) (hi : J+1≤i) :
    highOutput q r i=9*(1-tau) := by
  unfold highOutput
  by_cases hz : r 0=0
  · rw [if_pos hz,hq i (by omega),hr (i+1) (by omega)]
    omega
  · rw [if_neg hz,if_neg (by omega : i≠0),hq (i-1) (by omega),hr i (by omega)]
    omega

/-- Both eventual output tails, with explicit cutoffs and the actual low carry. -/
theorem branch_tails (s : State) (J : Nat) (htail : ∀j,J≤j→columns s j=9)
    (tau : Nat) (ht : tau≤1) :
    (∀i,J≤i→(branch s tau ht).low i=9*(1-carry (columns s) J)) ∧
    (∀i,J+1≤i→(branch s tau ht).high i=9*(1-tau)) := by
  constructor
  · intro i hi
    change output (columns s) i=_
    rw [output,htail i hi,forward_carry_tail (columns s) J (columns_bounded s) htail i hi]
    have hb:=carry_bounded (columns s) J (fun j _=>columns_bounded s j) J (by omega)
    omega
  · intro i hi
    exact highOutput_tail _ _ tau J ht htail
      (fun j hj=>highCarry_tail _ tau J htail j hj) i hi

theorem branches_distinct (s : State) (hS : Boundary s) :
    branch s 0 (by decide)≠branch s 1 (by decide) := by
  obtain ⟨J,hJ⟩:=hS
  have h0:=(branch_tails s J hJ 0 (by decide)).2 (J+1) (by omega)
  have h1:=(branch_tails s J hJ 1 (by decide)).2 (J+1) (by omega)
  intro he
  have hh:=congrArg (fun t : State=>t.high (J+1)) he
  dsimp only at hh
  omega

/-- Exactly the complementary unresolved-center bit keeps the output on S. -/
theorem boundary_branch_iff (s : State) (J : Nat) (htail : ∀j,J≤j→columns s j=9)
    (tau : Nat) (ht : tau≤1) :
    Boundary (branch s tau ht) ↔ tau=1-carry (columns s) J := by
  have hb:=carry_bounded (columns s) J (fun j _=>columns_bounded s j) J (by omega)
  obtain ⟨hl,hh⟩:=branch_tails s J htail tau ht
  constructor
  · rintro ⟨I,hI⟩
    let i:=max I (J+1)
    have hi0 : I≤i := Nat.le_max_left _ _
    have hi1 : J+1≤i := Nat.le_max_right _ _
    have hq:=hI i hi0
    have hlow:=hl i (by omega)
    have hhigh:=hh i hi1
    unfold columns at hq
    omega
  · intro he
    refine ⟨J+1,?_⟩
    intro i hi
    unfold columns
    rw [hl i (by omega),hh i hi]
    omega

theorem boundary_not_diagonal (s : State) (hS : Boundary s) : s.low≠s.high := by
  obtain ⟨J,hJ⟩:=hS
  have hq:=hJ J (by omega)
  intro he
  have hh:=congrArg (fun f : Nat→Nat=>f J) he
  dsimp only at hh
  unfold columns at hq
  omega

theorem boundary_not_embedded (s : State) (hS : Boundary s) (n : Nat) : ¬Embedded n s := by
  intro he
  exact (regular_iff s).mp (embedded_regular n s he) hS

noncomputable def boundaryIndex (s : State) (hS : Boundary s) : Nat := Classical.choose hS
theorem boundaryIndex_spec (s : State) (hS : Boundary s) :
    ∀i,boundaryIndex s hS≤i→columns s i=9 := Classical.choose_spec hS

noncomputable def selectedTau (s : State) (hS : Boundary s) : Nat :=
  1-carry (columns s) (boundaryIndex s hS)
theorem selectedTau_bit (s : State) (hS : Boundary s) : selectedTau s hS≤1 := by
  unfold selectedTau
  omega

noncomputable def selectedBranch (s : State) (hS : Boundary s) : State :=
  branch s (selectedTau s hS) (selectedTau_bit s hS)

theorem selected_boundary (s : State) (hS : Boundary s) : Boundary (selectedBranch s hS) := by
  exact (boundary_branch_iff s (boundaryIndex s hS) (boundaryIndex_spec s hS)
    (selectedTau s hS) (selectedTau_bit s hS)).mpr rfl

theorem selected_is_branch (s : State) (hS : Boundary s) :
    selectedBranch s hS=branch s 0 (by decide) ∨ selectedBranch s hS=branch s 1 (by decide) := by
  have hb:=selectedTau_bit s hS
  by_cases hz : selectedTau s hS=0
  · left
    simp only [selectedBranch,hz]
  · have ho : selectedTau s hS=1 := by omega
    right
    simp only [selectedBranch,ho]

noncomputable def boundaryOrbit (s : {s : State // Boundary s}) : Nat→{s : State // Boundary s}
  | 0 => s
  | t+1 => let u:=boundaryOrbit s t; ⟨selectedBranch u.val u.property,selected_boundary u.val u.property⟩

/-- The infinite stream trajectory is explicitly recursive in the unique
boundary-preserving branch. Its graph-closure adapter is supplied separately. -/
theorem boundary_trajectory (s : State) (hS : Boundary s) :
    ∃z : Nat→State,z 0=s ∧ ∀t,Boundary (z t) ∧ (z t).low≠(z t).high ∧
      (∀n,¬Embedded n (z t)) ∧
      (z (t+1)=branch (z t) 0 (by decide) ∨ z (t+1)=branch (z t) 1 (by decide)) := by
  let z:=fun t=>(boundaryOrbit ⟨s,hS⟩ t).val
  refine ⟨z,rfl,?_⟩
  intro t
  have hb : Boundary (z t) := (boundaryOrbit ⟨s,hS⟩ t).property
  refine ⟨hb,boundary_not_diagonal (z t) hb,boundary_not_embedded (z t) hb,?_⟩
  exact selected_is_branch (z t) hb

def boundarySeed : State where
  low:=fun _=>0
  high:=fun _=>9
  low_digit:=fun _=>by omega
  high_digit:=fun _=>by omega
  leading:=by decide

theorem boundarySeed_boundary : Boundary boundarySeed := ⟨0,fun _ _=>rfl⟩

theorem automatic_boundary_trajectory :
    ∃z : Nat→State,z 0=boundarySeed ∧ ∀t,Boundary (z t) ∧ (z t).low≠(z t).high ∧
      (∀n,¬Embedded n (z t)) ∧
      (z (t+1)=branch (z t) 0 (by decide) ∨ z (t+1)=branch (z t) 1 (by decide)) :=
  boundary_trajectory boundarySeed boundarySeed_boundary

end PaperTwoEndedBoundary
