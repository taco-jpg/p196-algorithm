import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! An exact actual196 occurrence of the mixed010/outer11-second9 branch
followed by1000. Time222 is not palindromic. This certificate does not
assert any longer palindrome-free range or settle P196. -/
namespace P196.Actual196NongrowthAdjacency.Actual196MixedNineOccurrence
open DecimalDigits FoldedDecimal Lychrel196 DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def values : List Nat := [
    41923163893612234156263670712935362930812254852635746320803025354030608726256133221738936123013,
    72955327877324467321526451315980714961614619606261591542606951707952316362521276443378772255927,
    145910555664658934534052812641951430922239139122522283184223893416903631825033652885756644611854,
    604027002322247190864580948951565829244720521347744215116452927576049850075469092742223199631395,
    1197163993644494481829151007892241558499332033795487340143895856141209699160937184484446400351801,
    2278694040089339299219770976913658144482742471641460642483844407564196700680219029428910393969712,
    4458387970287588508340631053828315188966584932282922384956688826127393491459348958768710798938434,
    8806786940466267106780172997765531477833179764575744779813387641265676992819787017626531596776978]

def state (t : Nat) : Nat := values.getD t 0

def row : Nat → List Nat
  | 0 => [3,1,0,3,2,1,6,3,9,8,3,7,1,2,2,3,3,1,6,5,2,6,2,7,8,0,6,0,3,0,4,5,3,5,2,0,3,0,8,0,2,3,6,4,7,5,3,6,2,5,8,4,5,2,2,1,8,0,3,9,2,6,3,5,3,9,2,1,7,0,7,6,3,6,2,6,5,1,4,3,2,2,1,6,3,9,8,3,6,1,3,2,9,1,4]
  | 1 => [7,2,9,5,5,2,2,7,7,8,7,3,3,4,4,6,7,2,1,2,5,2,6,3,6,1,3,2,5,9,7,0,7,1,5,9,6,0,6,2,4,5,1,9,5,1,6,2,6,0,6,9,1,6,4,1,6,1,6,9,4,1,7,0,8,9,5,1,3,1,5,4,6,2,5,1,2,3,7,6,4,4,2,3,7,7,8,7,2,3,5,5,9,2,7]
  | 2 => [4,5,8,1,1,6,4,4,6,6,5,7,5,8,8,2,5,6,3,3,0,5,2,8,1,3,6,3,0,9,6,1,4,3,9,8,3,2,2,4,8,1,3,8,2,2,2,5,2,2,1,9,3,1,9,3,2,2,2,9,0,3,4,1,5,9,1,4,6,2,1,8,2,5,0,4,3,5,4,3,9,8,5,6,4,6,6,5,5,5,0,1,9,5,4,1]
  | 3 => [5,9,3,1,3,6,9,9,1,3,2,2,2,4,7,2,9,0,9,6,4,5,7,0,0,5,8,9,4,0,6,7,5,7,2,9,2,5,4,6,1,1,5,1,2,4,4,7,7,4,3,1,2,5,0,2,7,4,4,2,9,2,8,5,6,5,1,5,9,8,4,9,0,8,5,4,6,8,0,9,1,7,4,2,2,2,3,2,0,0,7,2,0,4,0,6]
  | 4 => [1,0,8,1,5,3,0,0,4,6,4,4,4,8,4,4,8,1,7,3,9,0,6,1,9,9,6,9,0,2,1,4,1,6,5,8,5,9,8,3,4,1,0,4,3,7,8,4,5,9,7,3,3,0,2,3,3,9,9,4,8,5,5,1,4,2,2,9,8,7,0,0,1,5,1,9,2,8,1,8,4,4,9,4,4,4,6,3,9,9,3,6,1,7,9,1,1]
  | 5 => [2,1,7,9,6,9,3,9,3,0,1,9,8,2,4,9,2,0,9,1,2,0,8,6,0,0,7,6,9,1,4,6,5,7,0,4,4,4,8,3,8,4,2,4,6,0,6,4,1,4,6,1,7,4,2,4,7,2,8,4,4,4,1,8,5,6,3,1,9,6,7,9,0,7,7,9,1,2,9,9,2,9,3,3,9,8,0,0,4,0,4,9,6,8,7,2,2]
  | 6 => [4,3,4,8,3,9,8,9,7,0,1,7,8,6,7,8,5,9,8,4,3,9,5,4,1,9,4,3,9,3,7,2,1,6,2,8,8,8,6,6,5,9,4,8,3,2,2,9,2,8,2,2,3,9,4,8,5,6,6,9,8,8,1,5,1,3,8,2,8,3,5,0,1,3,6,0,4,3,8,0,5,8,8,5,7,8,2,0,7,9,7,8,3,8,5,4,4]
  | 7 => [8,7,9,6,7,7,6,9,5,1,3,5,6,2,6,7,1,0,7,8,7,9,1,8,2,9,9,6,7,6,5,6,2,1,4,6,7,8,3,3,1,8,9,7,7,4,4,7,5,7,5,4,6,7,9,7,1,3,3,8,7,7,4,1,3,5,5,6,7,7,9,9,2,7,1,0,8,7,6,0,1,7,6,2,6,6,4,0,4,9,6,8,7,6,0,8,8]
  | _ => []

def digits (t i : Nat) : Nat := (row t).getD i 0
def width (t : Nat) : Nat := (row t).length

/-- One direct kernel-reduction anchor connects all subsequent local data
to the original196 orbit. -/
theorem initial_orbit_anchor :
    orbit 196 215 =
      41923163893612234156263670712935362930812254852635746320803025354030608726256133221738936123013 := by
  decide +kernel

private theorem anchor_as_state : orbit 196 215 = state 0 := by
  have hs : state 0 =
      41923163893612234156263670712935362930812254852635746320803025354030608726256133221738936123013 := rfl
  exact initial_orbit_anchor.trans hs.symm

private theorem local_transitions :
    ∀ t : Fin 7, step (state t.val) = state (t.val + 1) := by
  decide +kernel

private theorem local_orbit :
    ∀ t : Nat, t < 8 → orbit (state 0) t = state t := by
  intro t
  induction t with
  | zero =>
      intro _
      rfl
  | succ t ih =>
      intro ht
      change step (orbit (state 0) t) = state (t + 1)
      rw [ih (by omega)]
      exact local_transitions ⟨t, by omega⟩

private theorem literal_trajectory (t : Nat) (ht : t < 8) :
    orbit 196 (215 + t) = state t := by
  have h := LychrelCertificates.orbit_add 196 215 t
  rw [anchor_as_state] at h
  exact h.trans (local_orbit t ht)

private theorem finite_heads :
    ∀ t : Fin 8,
      0 < width t.val ∧ width t.val ≤ 97 ∧
      0 < digits t.val (width t.val - 1) ∧
      value (digits t.val) (width t.val) = state t.val := by
  decide +kernel

private theorem finite_digits :
    ∀ t : Fin 8, ∀ i : Fin 97, digits t.val i.val ≤ 9 := by
  decide +kernel

/-- Every canonical row is attached to the SAME actual196 trajectory;
the anchor is consumed as a theorem, not recomputed for each row. -/
theorem canonical_history (t : Nat) (ht : t < 8) :
    Canonical (orbit 196 (215 + t)) (digits t) (width t) := by
  let tt : Fin 8 := ⟨t, ht⟩
  have hh := finite_heads tt
  refine ⟨hh.1, ?_, hh.2.2.1, ?_⟩
  · intro i hi
    exact finite_digits tt ⟨i, Nat.lt_of_lt_of_le hi hh.2.1⟩
  · exact hh.2.2.2.trans (literal_trajectory t ht).symm

private theorem actual_clocks :
    ∀ t : Fin 7,
      carry (columnSum (digits t.val) (width t.val)) (width t.val) =
        (if t.val = 1 ∨ t.val = 3 then 1 else 0) := by
  decide +kernel

private theorem finite_prefixes :
    (4 ≤ width 0 ∧
      columnSum (digits 0) (width 0) 0 = 7 ∧
      columnSum (digits 0) (width 0) 1 = 2 ∧
      columnSum (digits 0) (width 0) 2 = 9 ∧
      columnSum (digits 0) (width 0) 3 = 5) ∧
    (4 ≤ width 3 ∧
      columnSum (digits 3) (width 3) 0 = 11 ∧
      columnSum (digits 3) (width 3) 1 = 9 ∧
      columnSum (digits 3) (width 3) 2 = 7 ∧
      columnSum (digits 3) (width 3) 3 = 1) := by
  decide +kernel

private theorem last_nonpalindrome : ¬ Palindrome (orbit 196 222) := by
  have he : orbit 196 222 = state 7 := literal_trajectory 7 (by decide)
  rw [he]
  decide +kernel

/-- The actual196 orbit realizes the stated local prefix/clock branch.
Its final state is not a palindrome, so this is no P196 counterexample. -/
theorem actual196_mixed119_control :
    ∃ (d : Nat → Nat → Nat) (W : Nat → Nat),
      (∀ t : Nat, t < 8 → Canonical (orbit 196 (215 + t)) (d t) (W t)) ∧
      (∀ t : Fin 7,
        carry (columnSum (d t.val) (W t.val)) (W t.val) =
          (if t.val = 1 ∨ t.val = 3 then 1 else 0)) ∧
      (4 ≤ W 0 ∧
        columnSum (d 0) (W 0) 0 = 7 ∧
        columnSum (d 0) (W 0) 1 = 2 ∧
        columnSum (d 0) (W 0) 2 = 9 ∧
        columnSum (d 0) (W 0) 3 = 5) ∧
      (4 ≤ W 3 ∧
        columnSum (d 3) (W 3) 0 = 11 ∧
        columnSum (d 3) (W 3) 1 = 9 ∧
        columnSum (d 3) (W 3) 2 = 7 ∧
        columnSum (d 3) (W 3) 3 = 1) ∧
      ¬ Palindrome (orbit 196 222) := by
  exact ⟨digits, width, canonical_history, actual_clocks,
    finite_prefixes.1, finite_prefixes.2, last_nonpalindrome⟩

#print axioms initial_orbit_anchor
#print axioms canonical_history
#print axioms actual196_mixed119_control
end P196.Actual196NongrowthAdjacency.Actual196MixedNineOccurrence
