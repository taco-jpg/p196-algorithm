import Init.Data.List.FinRange
import P196.UniformSixRelaxationProbe.Query22ShiftedTenthBoundary

/-!
Finite converse for the exact same-36 depth-eleven constraint system.
The assignment order is source row, depth, field A/L/H, followed by eleven
terminal A cells. The Record type and records list preserve all 2709
constraints, including the eleven naturality records. The observations are
the 213 unique shallow coordinates of the two overlapping old24 windows.
Nat assignments reflect the explicit nonnegative Int domains of the SMT
predicate. This source does not trust a solver verdict or assert physical
realizability. Every coordinate outside the finite assignment is zero.
-/
namespace UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

abbrev Assignment := Fin 1376 → Nat

inductive Field where
  | coefficient | low | high
  deriving DecidableEq

private def raw (x : Assignment) (n : Nat) : Nat :=
  if hn : n < 1376 then x ⟨n, hn⟩ else 0

def A (x : Assignment) (i d : Nat) : Nat :=
  if i < 35 ∧ d < 13 then raw x (3 * (13 * i + d))
  else if i = 35 ∧ 1 ≤ d ∧ d ≤ 11 then raw x (1364 + d)
  else 0

def L (x : Assignment) (i d : Nat) : Nat :=
  if i < 35 ∧ d < 13 then raw x (3 * (13 * i + d) + 1) else 0

def H (x : Assignment) (i d : Nat) : Nat :=
  if i < 35 ∧ d < 13 then raw x (3 * (13 * i + d) + 2) else 0

theorem source_assignment_coordinates (x : Assignment) (i d : Nat)
    (hi : i < 35) (hd : d < 13) :
    A x i d = x ⟨3 * (13*i+d), by omega⟩ ∧
    L x i d = x ⟨3 * (13*i+d)+1, by omega⟩ ∧
    H x i d = x ⟨3 * (13*i+d)+2, by omega⟩ := by
  have hc : i < 35 ∧ d < 13 := ⟨hi, hd⟩
  have h0 : 3 * (13*i+d) < 1376 := by omega
  have h1 : 3 * (13*i+d)+1 < 1376 := by omega
  have h2 : 3 * (13*i+d)+2 < 1376 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [A, if_pos hc, raw, dif_pos h0]
  · simp only [L, if_pos hc, raw, dif_pos h1]
  · simp only [H, if_pos hc, raw, dif_pos h2]

theorem terminal_assignment_coordinates (x : Assignment) (d : Nat)
    (hd : 1 ≤ d) (hu : d ≤ 11) :
    A x 35 d = x ⟨1364+d, by omega⟩ ∧ L x 35 d = 0 ∧ H x 35 d = 0 := by
  have hc : ¬(35 < 35 ∧ d < 13) := by omega
  have ht : 35 = 35 ∧ 1 ≤ d ∧ d ≤ 11 := ⟨rfl, hd, hu⟩
  have hi : 1364+d < 1376 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [A, if_neg hc, if_pos ht]
    exact dif_pos hi
  · simp only [L, if_neg hc]
  · simp only [H, if_neg hc]

private def fieldValue (x : Assignment) (f : Field) (i d : Nat) : Nat :=
  match f with
  | .coefficient => A x i d
  | .low => L x i d
  | .high => H x i d

private def fieldBound (f : Field) : Nat :=
  match f with
  | .coefficient => 18
  | .low | .high => 1

private def aObservations : List (List Nat) :=
  [[5, 9, 17],
   [15, 7, 8],
   [11, 15, 17],
   [8, 14, 8],
   [17, 8, 17],
   [16, 16, 12],
   [14, 14, 5],
   [10, 10, 9],
   [2, 2, 0],
   [4, 2, 0],
   [8, 4, 0],
   [12, 4, 8],
   [5, 9, 17],
   [15, 7, 8],
   [11, 15, 17],
   [8, 14, 8],
   [17, 8, 17],
   [16, 16, 12],
   [14, 14, 5],
   [10, 10, 9],
   [2, 2, 0],
   [4, 2, 0],
   [8, 4, 0],
   [12, 4, 8],
   [5, 9, 17],
   [15, 7, 8],
   [11, 15, 17],
   [8, 14, 8],
   [17, 8, 17],
   [16, 16, 12],
   [14, 14, 5],
   [10, 10, 9],
   [2, 2, 0],
   [4, 2, 0],
   [8, 4, 0],
   [12, 4, 8]]

private def lObservations : List (List Nat) :=
  [[1, 1, 0],
   [0, 0, 1],
   [1, 1, 0],
   [1, 0, 0],
   [0, 1, 1],
   [1, 1, 0],
   [1, 0, 1],
   [1, 1, 1],
   [0, 0, 0],
   [0, 0, 0],
   [0, 0, 0],
   [0, 0, 1],
   [1, 1, 0],
   [0, 0, 1],
   [1, 1, 0],
   [1, 0, 0],
   [0, 1, 1],
   [1, 1, 0],
   [1, 0, 1],
   [1, 1, 1],
   [0, 0, 0],
   [0, 0, 0],
   [0, 0, 0],
   [0, 0, 1],
   [1, 1, 0],
   [0, 0, 1],
   [1, 1, 0],
   [1, 0, 0],
   [0, 1, 1],
   [1, 1, 0],
   [1, 0, 1],
   [1, 1, 1],
   [0, 0, 0],
   [0, 0, 0],
   [0, 0, 0]]

/-- Constructor indices are zero-based; law depths are their value plus one. -/
inductive Record where
  | bound (f : Field) (i : Fin 35) (d : Fin 13)
  | natural (d : Fin 11)
  | low (i : Fin 35) (d : Fin 10)
  | high (i : Fin 35) (d : Fin 11)
  | update (i : Fin 35) (d : Fin 11)
  | value (i : Fin 36) (d : Fin 3)
  | inlet (i : Fin 35) (d : Fin 3)
  deriving DecidableEq

def Record.Holds (x : Assignment) (c : Record) : Prop :=
  match c with
  | .bound f i d => fieldValue x f i.val d.val ≤ fieldBound f
  | .natural d => 0 ≤ A x 35 (d.val + 1)
  | .low i d =>
      L x i.val (d.val + 1) =
        (A x i.val (d.val + 1 + 1) + L x i.val (d.val + 1 + 1)) / 10
  | .high i d =>
      H x i.val (d.val + 1) =
        (A x i.val (d.val + 1) + H x i.val (d.val + 1 - 1)) / 10
  | .update i d =>
      if i.val % 2 = 0 then
        A x (i.val + 1) (d.val + 1) =
          (A x i.val (d.val + 1) + L x i.val (d.val + 1)) % 10 +
          (A x i.val (d.val + 1 + 1) + H x i.val (d.val + 1)) % 10
      else
        A x (i.val + 1) (d.val + 1) =
          (A x i.val (d.val + 1) + L x i.val (d.val + 1)) % 10 +
          (A x i.val (d.val + 1) + H x i.val (d.val + 1 - 1)) % 10
  | .value i d =>
      A x i.val (d.val + 1) = (aObservations.getD i.val []).getD d.val 0
  | .inlet i d =>
      L x i.val (d.val + 1) = (lObservations.getD i.val []).getD d.val 0

instance (x : Assignment) (c : Record) : Decidable (Record.Holds x c) := by
  cases c <;> unfold Record.Holds <;> infer_instance

/-- This order is the exact SYSTEM.json record order, not just a multiset. -/
def records : List Record :=
  ((List.finRange 35).flatMap fun i =>
    (List.finRange 13).flatMap fun d =>
      [.bound .coefficient i d, .bound .low i d, .bound .high i d]) ++
  ((List.finRange 11).map Record.natural) ++
  ((List.finRange 35).flatMap fun i =>
    ((List.finRange 10).map fun d => Record.low i d) ++
    ((List.finRange 11).flatMap fun d => [.high i d, .update i d])) ++
  ((List.finRange 36).flatMap fun i =>
    (List.finRange 3).map fun d => Record.value i d) ++
  ((List.finRange 35).flatMap fun i =>
    (List.finRange 3).map fun d => Record.inlet i d)

def Satisfies (x : Assignment) : Prop := ∀ c : Record, Record.Holds x c

/-- A concrete finite witness can discharge this closed Boolean proposition. -/
def Checks (x : Assignment) : Prop :=
  records.all (fun c => decide (Record.Holds x c)) = true

theorem record_count : records.length = 2709 := by
  decide +kernel

private theorem record_complete (c : Record) : c ∈ records := by
  have fin_mem {n : Nat} (j : Fin n) : j ∈ List.finRange n := by
    exact List.mem_ofFn.mpr ⟨j, rfl⟩
  cases c with
  | bound f i d => cases f <;> simp [records, fin_mem]
  | natural d => simp [records, fin_mem]
  | low i d => simp [records, fin_mem]
  | high i d => simp [records, fin_mem]
  | update i d => simp [records, fin_mem]
  | value i d => simp [records, fin_mem]
  | inlet i d => simp [records, fin_mem]

theorem checks_iff_satisfies (x : Assignment) : Checks x ↔ Satisfies x := by
  constructor
  · intro hc c
    have h := (List.all_eq_true.mp hc) c (record_complete c)
    simpa only [decide_eq_true_eq] using h
  · intro hs
    apply List.all_eq_true.mpr
    intro c _hc
    simpa only [decide_eq_true_eq] using hs c

/-- A general, all-depth bounded interface with only the stated local laws. -/
structure Pointwise (a l h : Nat → Nat → Nat) (last depth : Nat) : Prop where
  bounds : ∀ i, i ≤ last → ∀ d, a i d ≤ 18 ∧ l i d ≤ 1 ∧ h i d ≤ 1
  low : ∀ i, i ≤ last → ∀ d, 1 ≤ d → d < depth →
    l i d = (a i (d+1) + l i (d+1)) / 10
  high : ∀ i, i ≤ last → ∀ d, 1 ≤ d → d ≤ depth →
    h i d = (a i d + h i (d-1)) / 10
  even : ∀ i, i ≤ last → i % 2 = 0 → ∀ d, 1 ≤ d → d ≤ depth →
    a (i+1) d = (a i d + l i d) % 10 + (a i (d+1) + h i d) % 10
  odd : ∀ i, i < last → i % 2 = 1 → ∀ d, 1 ≤ d → d ≤ depth →
    a (i+1) d = (a i d + l i d) % 10 + (a i d + h i (d-1)) % 10

private theorem pointwise_window {a l h : Nat → Nat → Nat}
    {last depth : Nat} (r : Pointwise a l h last depth)
    (t s rows width : Nat) (hr : t + rows ≤ last)
    (hd : s + width ≤ depth) (ht : t % 2 = 0) :
    Pointwise (fun i d => a (i+t) (d+s))
      (fun i d => l (i+t) (d+s)) (fun i d => h (i+t) (d+s)) rows width := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi d
    exact r.bounds (i+t) (by omega) (d+s)
  · intro i hi d hp hu
    have he := r.low (i+t) (by omega) (d+s) (by omega) (by omega)
    have hn : (d+s)+1 = (d+1)+s := by omega
    simpa only [hn] using he
  · intro i hi d hp hu
    have he := r.high (i+t) (by omega) (d+s) (by omega) (by omega)
    have hp' : (d+s)-1 = (d-1)+s := by omega
    simpa only [hp'] using he
  · intro i hi heven d hp hu
    have he' : (i+t)%2=0 := by omega
    have he := r.even (i+t) (by omega) he' (d+s) (by omega) (by omega)
    have hn : (d+s)+1 = (d+1)+s := by omega
    have hn' : (i+t)+1 = (i+1)+t := by omega
    simpa only [hn, hn'] using he
  · intro i hi hodd d hp hu
    have ho' : (i+t)%2=1 := by omega
    have he := r.odd (i+t) (by omega) ho' (d+s) (by omega) (by omega)
    have hp' : (d+s)-1 = (d-1)+s := by omega
    have hn' : (i+t)+1 = (i+1)+t := by omega
    simpa only [hp', hn'] using he

private theorem leaf_of_pointwise {a l h : Nat → Nat → Nat}
    (r : Pointwise a l h 10 6) :
    EvenSeventeenTwelveLowOneTurn.Rules a l h := by
  refine ⟨r.bounds, ?_, r.high, r.even, ?_⟩
  · intro i hi d hp hu
    exact r.low i hi d hp (by omega)
  · intro i hi ho d hp hu
    exact r.odd i (by omega) ho d hp hu

private theorem coupled_of_pointwise {a l h : Nat → Nat → Nat}
    (r : Pointwise a l h 10 8) : Query22CoupledTwelveRules.Rules a l h := by
  exact ⟨leaf_of_pointwise (pointwise_window r 0 0 10 6 (by decide) (by decide) (by decide)),
    leaf_of_pointwise (pointwise_window r 0 2 10 6 (by decide) (by decide) (by decide))⟩

private theorem old24_of_pointwise {a l h : Nat → Nat → Nat}
    (r : Pointwise a l h 22 8) : Query22TwoLapTwentyFourRules.Rules a l h := by
  exact ⟨coupled_of_pointwise (pointwise_window r 0 0 10 8 (by decide) (by decide) (by decide)),
    coupled_of_pointwise (pointwise_window r 10 0 10 8 (by decide) (by decide) (by decide)),
    coupled_of_pointwise (pointwise_window r 12 0 10 8 (by decide) (by decide) (by decide))⟩

private theorem ninth_of_pointwise {a l h : Nat → Nat → Nat}
    (r : Pointwise a l h 22 9) : Query22NinthDepthRules.Rules a l h := by
  exact ⟨old24_of_pointwise (pointwise_window r 0 0 22 8 (by decide) (by decide) (by decide)),
    old24_of_pointwise (pointwise_window r 0 1 22 8 (by decide) (by decide) (by decide))⟩

private theorem third_of_pointwise {a l h : Nat → Nat → Nat}
    (r : Pointwise a l h 34 9) : Query22ThirdObservedLapNinthRules.Rules a l h := by
  exact ⟨ninth_of_pointwise (pointwise_window r 0 0 22 9 (by decide) (by decide) (by decide)),
    ninth_of_pointwise (pointwise_window r 12 0 22 9 (by decide) (by decide) (by decide))⟩

theorem pointwise_tenth_rules {a l h : Nat → Nat → Nat}
    (r : Pointwise a l h 34 10) :
    Query22ThirdObservedLapTenthRules.Rules a l h := by
  exact ⟨third_of_pointwise (pointwise_window r 0 0 34 9 (by decide) (by decide) (by decide)),
    third_of_pointwise (pointwise_window r 0 1 34 9 (by decide) (by decide) (by decide))⟩

theorem pointwise_eleventh_boundary {a l h : Nat → Nat → Nat}
    (r : Pointwise a l h 34 11) :
    Query22ShiftedTenthBoundary.Boundary a l h := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    exact r.low i hi 10 (by decide) (by decide)
  · intro i hi
    exact r.high i hi 11 (by decide) (by decide)
  · intro i hi he
    exact r.even i hi he 11 (by decide) (by decide)
  · intro i hi ho
    exact r.odd i (by omega) ho 11 (by decide) (by decide)

theorem finite_pointwise {x : Assignment} (hs : Satisfies x) :
    Pointwise (A x) (L x) (H x) 34 11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi d
    have hi' : i < 35 := by omega
    by_cases hd : d < 13
    · exact ⟨hs (.bound .coefficient ⟨i, hi'⟩ ⟨d, hd⟩),
        hs (.bound .low ⟨i, hi'⟩ ⟨d, hd⟩),
        hs (.bound .high ⟨i, hi'⟩ ⟨d, hd⟩)⟩
    · have hn : ¬(i < 35 ∧ d < 13) := by omega
      have ht : ¬(i = 35 ∧ 1 ≤ d ∧ d ≤ 11) := by omega
      simp only [A, L, H, if_neg hn, if_neg ht]
      exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · intro i hi d hp hu
    have he := hs (.low ⟨i, by omega⟩ ⟨d-1, by omega⟩)
    have hd : d-1+1=d := by omega
    simpa only [Record.Holds, hd] using he
  · intro i hi d hp hu
    have he := hs (.high ⟨i, by omega⟩ ⟨d-1, by omega⟩)
    have hd : d-1+1=d := by omega
    simpa only [Record.Holds, hd] using he
  · intro i hi heven d hp hu
    have he := hs (.update ⟨i, by omega⟩ ⟨d-1, by omega⟩)
    have hd : d-1+1=d := by omega
    simpa only [Record.Holds, if_pos heven, hd] using he
  · intro i hi hodd d hp hu
    have he := hs (.update ⟨i, by omega⟩ ⟨d-1, by omega⟩)
    have hn : i%2≠0 := by omega
    have hd : d-1+1=d := by omega
    simpa only [Record.Holds, if_neg hn, hd] using he

private theorem finite_values {x : Assignment} (hs : Satisfies x) :
    Query22ThirdObservedLapTenthRules.Values (A x) := by
  change Query22TwoLapFiniteModel.Values (A x) ∧
    Query22TwoLapFiniteModel.Values (fun i d => A x (i+12) d)
  exact ⟨⟨hs (.value ⟨0, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨0, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨0, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨1, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨1, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨1, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨2, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨2, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨2, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨3, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨3, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨3, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨4, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨4, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨4, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨5, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨5, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨5, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨6, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨6, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨6, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨7, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨7, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨7, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨8, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨8, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨8, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨9, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨9, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨9, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨10, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨10, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨10, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨11, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨11, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨11, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨12, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨12, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨12, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨13, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨13, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨13, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨14, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨14, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨14, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨15, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨15, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨15, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨16, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨16, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨16, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨17, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨17, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨17, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨18, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨18, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨18, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨19, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨19, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨19, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨20, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨20, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨20, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨21, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨21, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨21, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨22, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨22, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨22, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨23, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨23, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨23, by decide⟩ ⟨2, by decide⟩)⟩,
    ⟨hs (.value ⟨12, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨12, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨12, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨13, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨13, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨13, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨14, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨14, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨14, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨15, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨15, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨15, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨16, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨16, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨16, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨17, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨17, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨17, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨18, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨18, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨18, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨19, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨19, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨19, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨20, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨20, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨20, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨21, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨21, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨21, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨22, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨22, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨22, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨23, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨23, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨23, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨24, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨24, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨24, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨25, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨25, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨25, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨26, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨26, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨26, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨27, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨27, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨27, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨28, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨28, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨28, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨29, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨29, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨29, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨30, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨30, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨30, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨31, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨31, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨31, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨32, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨32, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨32, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨33, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨33, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨33, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨34, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨34, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨34, by decide⟩ ⟨2, by decide⟩),
      hs (.value ⟨35, by decide⟩ ⟨0, by decide⟩),
      hs (.value ⟨35, by decide⟩ ⟨1, by decide⟩),
      hs (.value ⟨35, by decide⟩ ⟨2, by decide⟩)⟩⟩

private theorem finite_inlets {x : Assignment} (hs : Satisfies x) :
    Query22ThirdObservedLapTenthRules.Inlets (L x) := by
  change Query22TwoLapFiniteModel.Inlets (L x) ∧
    Query22TwoLapFiniteModel.Inlets (fun i d => L x (i+12) d)
  exact ⟨⟨hs (.inlet ⟨0, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨0, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨0, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨1, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨1, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨1, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨2, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨2, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨2, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨3, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨3, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨3, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨4, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨4, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨4, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨5, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨5, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨5, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨6, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨6, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨6, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨7, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨7, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨7, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨8, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨8, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨8, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨9, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨9, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨9, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨10, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨10, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨10, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨11, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨11, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨11, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨12, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨12, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨12, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨13, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨13, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨13, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨14, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨14, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨14, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨15, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨15, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨15, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨16, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨16, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨16, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨17, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨17, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨17, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨18, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨18, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨18, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨19, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨19, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨19, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨20, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨20, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨20, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨21, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨21, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨21, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨22, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨22, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨22, by decide⟩ ⟨2, by decide⟩)⟩,
    ⟨hs (.inlet ⟨12, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨12, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨12, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨13, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨13, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨13, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨14, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨14, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨14, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨15, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨15, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨15, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨16, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨16, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨16, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨17, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨17, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨17, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨18, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨18, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨18, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨19, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨19, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨19, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨20, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨20, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨20, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨21, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨21, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨21, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨22, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨22, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨22, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨23, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨23, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨23, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨24, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨24, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨24, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨25, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨25, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨25, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨26, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨26, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨26, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨27, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨27, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨27, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨28, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨28, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨28, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨29, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨29, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨29, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨30, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨30, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨30, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨31, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨31, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨31, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨32, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨32, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨32, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨33, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨33, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨33, by decide⟩ ⟨2, by decide⟩),
      hs (.inlet ⟨34, by decide⟩ ⟨0, by decide⟩),
      hs (.inlet ⟨34, by decide⟩ ⟨1, by decide⟩),
      hs (.inlet ⟨34, by decide⟩ ⟨2, by decide⟩)⟩⟩

theorem finite_observations {x : Assignment} (hs : Satisfies x) :
    Query22ThirdObservedLapTenthRules.Values (A x) ∧
    Query22ThirdObservedLapTenthRules.Inlets (L x) :=
  ⟨finite_values hs, finite_inlets hs⟩

theorem finite_predicate_to_observed_rules {x : Assignment} (hs : Satisfies x) :
    Query22ThirdObservedLapTenthRules.Rules (A x) (L x) (H x) ∧
    Query22ShiftedTenthBoundary.Boundary (A x) (L x) (H x) ∧
    Query22ThirdObservedLapTenthRules.Values (A x) ∧
    Query22ThirdObservedLapTenthRules.Inlets (L x) := by
  have hp := finite_pointwise hs
  exact ⟨pointwise_tenth_rules
      (pointwise_window hp 0 0 34 10 (by decide) (by decide) (by decide)),
    pointwise_eleventh_boundary hp, finite_values hs, finite_inlets hs⟩

theorem checked_records_to_observed_rules {x : Assignment} (hc : Checks x) :
    Query22ThirdObservedLapTenthRules.Rules (A x) (L x) (H x) ∧
    Query22ShiftedTenthBoundary.Boundary (A x) (L x) (H x) ∧
    Query22ThirdObservedLapTenthRules.Values (A x) ∧
    Query22ThirdObservedLapTenthRules.Inlets (L x) :=
  finite_predicate_to_observed_rules ((checks_iff_satisfies x).mp hc)

theorem finite_exclusion_of_observed_rules_exclusion
    (excluded : ∀ a l h : Nat → Nat → Nat,
      Query22ThirdObservedLapTenthRules.Rules a l h →
      Query22ShiftedTenthBoundary.Boundary a l h →
      Query22ThirdObservedLapTenthRules.Values a →
      Query22ThirdObservedLapTenthRules.Inlets l → False) :
    ∀ x : Assignment, ¬ Checks x := by
  intro x hc
  rcases checked_records_to_observed_rules hc with ⟨hr, hb, hv, hl⟩
  exact excluded (A x) (L x) (H x) hr hb hv hl

end UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge

#print axioms UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge.source_assignment_coordinates
#print axioms UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge.terminal_assignment_coordinates
#print axioms UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge.record_count
#print axioms UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge.checks_iff_satisfies
#print axioms UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge.pointwise_tenth_rules
#print axioms UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge.pointwise_eleventh_boundary
#print axioms UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge.finite_pointwise
#print axioms UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge.finite_observations
#print axioms UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge.finite_predicate_to_observed_rules
#print axioms UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge.checked_records_to_observed_rules
#print axioms UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge.finite_exclusion_of_observed_rules_exclusion
