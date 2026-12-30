import P196.Boundaries.V3Junctions.FiniteReturnBridge.CentralFrame

/-! Composition of the exact central protection step.  All row data and
canonical overflow premises remain explicit; this file supplies no return. -/
namespace V3FiniteReturnBridge
open Agent120.Neutral LatticeBand P8UniversalPump P8SharpShield

theorem wordIter_bounded (P : List Nat) (hP : ∀ v ∈ P, v ≤ 18) (n : Nat) :
    ∀ v ∈ wordIter n P, v ≤ 18 := by
  cases n with
  | zero => exact hP
  | succ n => exact wordStep_bounded (wordIter n P)

theorem frame_outer_bound (A R : List Nat)
    (h : ∀ v ∈ frame A R, v ≤ 18) : ∀ v ∈ A, v ≤ 18 := by
  intro v hv
  exact h v (by simp [frame, hv])

/-- A protected outer word determines the complete canonical overflow even
when the bounded central word and its actual outgoing carry are unknown. -/
theorem canonical_of_frame (p C : List Nat) (g : Nat)
    (hp : ∀ v ∈ p, v ≤ 18) (hC : ∀ v ∈ C, v ≤ 18) (hne : p ≠ [])
    (hlast : ∀ h : Fin 2,
      gamma p h.val = 0 → (highDigits p h.val).getLast? ≠ some 0)
    (hgamma : ∀ h : Fin 2, gamma p h.val = g) :
    digits 10 (val 10 (frame p C)) =
      if g = 0 then (norm 10 (frame p C) 0).1
      else (norm 10 (frame p C) 0).1 ++ [1] := by
  let X := (norm 10 p 0).1
  let c := (norm 10 p 0).2
  let D := (norm 10 C c).1
  let u := (norm 10 C c).2
  let H := highDigits p u
  have hc : c ≤ 1 := norm_carry_le_one 10 (by decide) p 0 hp (by decide)
  have hu : u ≤ 1 := norm_carry_le_one 10 (by decide) C c hC hc
  let h : Fin 2 := ⟨u, by omega⟩
  have hgamma' : gamma p u = g := hgamma h
  have hg : g ≤ 1 := by
    rw [← hgamma']
    exact norm_carry_le_one 10 (by decide) p.reverse u
      (fun v hv => hp v (List.mem_reverse.mp hv)) hu
  have hn : norm 10 (frame p C) 0 = (X ++ D ++ H, g) := by
    simp only [frame, norm_append, X, D, H, highDigits, c, u]
    change (_, gamma p (norm 10 C (norm 10 p 0).2).2) = (_, g)
    rw [show gamma p (norm 10 C (norm 10 p 0).2).2 = g from hgamma']
  have hHne : H ≠ [] := by
    intro he
    have hh : H.length = p.length := by
      simp only [H, highDigits, norm_length, List.length_reverse]
    have : p.length = 0 := by simpa [he] using hh.symm
    exact hne (List.length_eq_zero_iff.mp this)
  have hcanonical : g = 0 → (X ++ D ++ H).getLast? ≠ some 0 := by
    intro hg0
    have hh := hlast h (hgamma'.trans hg0)
    change H.getLast? ≠ some 0 at hh
    cases he : H.getLast? with
    | none => exact False.elim (hHne (List.getLast?_eq_none_iff.mp he))
    | some a => simpa only [List.getLast?_append, he, Option.some_or] using hh
  have hd := digits_of_norm 10 (by decide) (frame p C) (X ++ D ++ H) g hn hg hcanonical
  simpa only [hn] using hd

/-- Literal complete central frames compose through an arbitrary finite
trace.  The exterior grows by one on each side at each ordinary step. -/
theorem core_frames (P A₀ : List Nat) (Q : Nat → List Nat) (g : Nat → Nat)
    (T : Nat) (hP : ∀ v ∈ P, v ≤ 18) (hzero : P = frame A₀ (Q 0))
    (hlen : ∀ n, n < T → 2 ≤ (Q n).length)
    (htails : ∀ n, n < T →
      (norm 10 (Q n) 0).1.tail = (norm 10 (Q n) 1).1.tail)
    (hstep : ∀ n, n < T → coreStep (g n) (Q n) = Q (n + 1))
    (hcanon : ∀ n, n < T → digits 10 (val 10 (wordIter n P)) =
      if g n = 0 then (norm 10 (wordIter n P) 0).1
      else (norm 10 (wordIter n P) 0).1 ++ [1]) :
    ∀ n, n ≤ T → ∃ A, A.length = A₀.length + n ∧
      wordIter n P = frame A (Q n) := by
  intro n
  induction n with
  | zero =>
      intro _
      exact ⟨A₀, by omega, hzero⟩
  | succ n ih =>
      intro hn
      obtain ⟨A, hAlen, he⟩ := ih (by omega)
      have hA : ∀ v ∈ A, v ≤ 18 := frame_outer_bound A (Q n)
        (by rw [← he]; exact wordIter_bounded P hP n)
      have hc := hcanon n (by omega)
      rw [he] at hc
      obtain ⟨A', hAlen', hs⟩ := central_frame_step A (Q n) (g n) hA
        (hlen n (by omega)) (htails n (by omega)) hc
      refine ⟨A', by omega, ?_⟩
      rw [wordIter, he, hs, hstep n (by omega)]

/-- Two complete frames of different exterior lengths combine by prefix
cancellation.  No equality of numeric values is treated as list equality. -/
theorem combine_frames (p D A R : List Nat)
    (he : frame p D = frame A R) (hlen : p.length ≤ A.length) :
    ∃ J, A = p ++ J ∧ J.length = A.length - p.length ∧
      frame p D = frame p (frame J R) := by
  have hp : p.IsPrefix (frame p D) := by
    exact ⟨D ++ p.reverse, by simp only [frame, List.append_assoc]⟩
  have hA : A.IsPrefix (frame p D) := by
    rw [he]
    exact ⟨R ++ A.reverse, by simp only [frame, List.append_assoc]⟩
  obtain ⟨J, hJ⟩ := List.prefix_of_prefix_length_le hp hA hlen
  refine ⟨J, hJ.symm, ?_, ?_⟩
  · have := congrArg List.length hJ
    simp only [List.length_append] at this
    omega
  · rw [he, ← hJ]
    simp only [frame, List.reverse_append, List.append_assoc]

#print axioms wordIter_bounded
#print axioms canonical_of_frame
#print axioms core_frames
#print axioms combine_frames
end V3FiniteReturnBridge
