import P196.CarryPreimageTransducers.ParametricTwoColumns.Second

/-! Complete rooted two-edge paths in both the source position graph and
the original TStep semantics. Four distinct paths are exhibited, without
claiming that these exhaust every possible two-column extension. -/

namespace P196.PaperParametricTwoColumns

open PaperRepeated101100 PaperRepeated101100Exterior

def firstState (r : Nat) (m : Bool) : PositionState (period r) :=
  fun t => firstPort r m t.val

def secondState (r : Nat) (m f : Bool) : PositionState (period r) :=
  fun t => secondPort r m f t.val

def firstColumn (r : Nat) (m : Bool) (hr : 1≤r) :
    PositionColumn (base r) (period r) (clock r)
      (canonicalState (period r) (clock r)) (firstState r m) where
  coefficient := firstCoefficient r m
  carry := firstCarry r m
  bounded := first_bounded r m hr
  closed := first_closed r m hr
  steps := fun t ht => first_source_step r m hr t ht
  source_valid := fun t => canonical_valid (base r) (by have := base_ge_four r hr; omega) (clock r t.val)
  target_valid := by
    intro t
    have hb := base_ge_four r hr
    exact output_valid (by omega) (canonical_valid (base r) (by omega) (clock r t.val))
      (first_source_step r m hr t.val t.isLt)
  positive_root := by
    intro _
    rw [first_initial]
    have hb := base_ge_four r hr
    omega

def secondColumn (r : Nat) (m f : Bool) (hr : 1≤r) :
    PositionColumn (base r) (period r) (clock r) (firstState r m) (secondState r m f) where
  coefficient := secondCoefficient r m
  carry := secondCarry r m f
  bounded := fun t ht => second_bounded r t m hr ht
  closed := second_closed r m
  steps := fun t ht => second_source_step r m f hr t ht
  source_valid := (firstColumn r m hr).target_valid
  target_valid := by
    intro t
    have hb := base_ge_four r hr
    exact output_valid (by omega) ((firstColumn r m hr).target_valid t)
      (second_source_step r m f hr t.val t.isLt)
  positive_root := by
    intro _
    rw [second_initial]
    have hb := base_ge_four r hr
    cases m <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem two_position_edges (r : Nat) (m f : Bool) (hr : 1≤r) :
    PositionEdge (base r) (period r) (clock r)
      (canonicalState (period r) (clock r)) (firstState r m) ∧
    PositionEdge (base r) (period r) (clock r) (firstState r m) (secondState r m f) :=
  ⟨⟨firstColumn r m hr⟩,⟨secondColumn r m f hr⟩⟩

def sourcePrefix (r : Nat) (m f : Bool) (hr : 1≤r) :
    SourcePrefix (base r) (period r) 2 (clock r) where
  coefficient := fun i t => if i=0 then firstCoefficient r m t else secondCoefficient r m t
  port := fun i t => if i=0 then canonicalPort (clock r t)
    else if i=1 then firstPort r m t else secondPort r m f t
  carry := fun i t => if i=0 then firstCarry r m t else secondCarry r m f t
  bounded := by
    intro i hi t ht
    rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
    · exact first_bounded r m hr t ht
    · exact second_bounded r t m hr ht
  closed := by
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
    · exact first_closed r m hr
    · exact second_closed r m
  steps := by
    intro i hi t ht
    rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
    · exact first_source_step r m hr t ht
    · exact second_source_step r m f hr t ht
  canonical := fun _ _ => rfl
  positive_first := by
    intro _
    change 0<firstCoefficient r m 0
    rw [first_initial]
    have hb := base_ge_four r hr
    omega

def actualPrefix (r : Nat) (m f : Bool) (hr : 1≤r) :
    ActualPrefix (base r) (period r) 2 (clock r) := (sourcePrefix r m f hr).toActual

theorem actual_first_coefficients (r : Nat) (m f : Bool) (hr : 1≤r) (t : Nat) :
    (actualPrefix r m f hr).coefficient 0 t=firstCoefficient r m t := rfl

theorem actual_second_coefficients (r : Nat) (m f : Bool) (hr : 1≤r) (t : Nat) :
    (actualPrefix r m f hr).coefficient 1 t=secondCoefficient r m t := rfl

theorem actual_first_carries (r : Nat) (m f : Bool) (hr : 1≤r) (t : Nat) (ht : t<period r) :
    ((actualPrefix r m f hr).state 1 t).h=bit (firstCarry r m t) :=
  (sourcePrefix r m f hr).actual_carry 0 t (by decide) ht

theorem actual_second_carries (r : Nat) (m f : Bool) (hr : 1≤r) (t : Nat) (ht : t<period r) :
    ((actualPrefix r m f hr).state 2 t).h=bit (secondCarry r m f t) :=
  (sourcePrefix r m f hr).actual_carry 1 t (by decide) ht

theorem bit_injective (a b : Bool) (h : bit a=bit b) : a=b := by
  cases a <;> cases b <;> simp_all [bit]

theorem actualPrefix_injective (r : Nat) (hr : 1≤r) (m f m' f' : Bool)
    (h : actualPrefix r m f hr=actualPrefix r m' f' hr) : m=m' ∧ f=f' := by
  have ht : 0<period r := by unfold period; omega
  have h1 := congrArg (fun P : ActualPrefix (base r) (period r) 2 (clock r) => (P.state 1 0).h) h
  have h2 := congrArg (fun P : ActualPrefix (base r) (period r) 2 (clock r) => (P.state 2 0).h) h
  dsimp only at h1 h2
  rw [actual_first_carries r m f hr 0 ht,actual_first_carries r m' f' hr 0 ht,
    carry_initial,carry_initial] at h1
  rw [actual_second_carries r m f hr 0 ht,actual_second_carries r m' f' hr 0 ht,
    second_carry_initial,second_carry_initial] at h2
  exact ⟨bit_injective m m' h1,bit_injective f f' h2⟩

def fourPaths (r : Nat) (hr : 1≤r) : List (ActualPrefix (base r) (period r) 2 (clock r)) :=
  PaperParametricRoot.choices.map (fun p => actualPrefix r p.1 p.2 hr)

theorem fourPaths_nodup (r : Nat) (hr : 1≤r) : (fourPaths r hr).Nodup := by
  apply List.Pairwise.map (fun p => actualPrefix r p.1 p.2 hr) _ PaperParametricRoot.choices_nodup
  intro p q hn he
  have hh := actualPrefix_injective r hr p.1 p.2 q.1 q.2 he
  exact hn (Prod.ext hh.1 hh.2)

theorem fourPaths_length (r : Nat) (hr : 1≤r) : (fourPaths r hr).length=4 := by
  simp [fourPaths,PaperParametricRoot.choices]

theorem fourPaths_choices (r : Nat) (hr : 1≤r) (m f : Bool) : actualPrefix r m f hr∈fourPaths r hr :=
  List.mem_map.mpr ⟨(m,f),PaperParametricRoot.choices_complete _,rfl⟩

/-- Four complete actual rooted two-column paths for every positive run
parameter. The two free choices are visible in different spatial high ports. -/
theorem four_distinct_two_column_paths (r : Nat) (hr : 1≤r) :
    ∃ ps : List (ActualPrefix (2^(r+1)) (2*r+4) 2 (clock r)),
      ps.Nodup ∧ ps.length=4 ∧
      ∀ m f : Bool, ∃ P, P∈ps ∧ (P.state 1 0).h=bit m ∧ (P.state 2 0).h=bit f := by
  refine ⟨fourPaths r hr,fourPaths_nodup r hr,fourPaths_length r hr,?_⟩
  intro m f
  have ht : 0<period r := by unfold period; omega
  exact ⟨actualPrefix r m f hr,fourPaths_choices r hr m f,
    actual_first_carries r m f hr 0 ht,actual_second_carries r m f hr 0 ht⟩

end P196.PaperParametricTwoColumns
