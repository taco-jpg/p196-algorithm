import P196.Automata.FoldedTransducer.ArithmeticGuard.CollaredNine
import P196.Automata.FoldedTransducer.ExactGraph.ListSemantics

/-!
Uniform original growing predecessors of odd collared-nine words.
This file constructs actual original transducer paths for every repetition
count. It makes no orbit-arrival, Closed/Safe, or universal-P196 assertion.
Source-only until the original owner compiles the exact source.
-/
namespace P196.OriginalArithmeticGuard.GrowingCollarFamily

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.CollaredNine
open P196.OriginalForwardImage

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The literal alternating pair block, with no merged histories. -/
def alternating (x a : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => x :: a :: alternating x a k

def sourceWord (a h k : Nat) : Word :=
  ⟨(a + 9) :: (alternating (9 - a) a k ++ [9 - a, h]), none⟩

theorem alternating_length (x a k : Nat) :
    (alternating x a k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [alternating, List.length_cons, ih]
      omega

private def steady (p : Nat) : State :=
  ⟨1, 0, 0, Int.ofNat p, true⟩

private def headState (a : Nat) : State :=
  ⟨1, 1, 0, Int.ofNat (a - 1), true⟩

private theorem path_cons_eq {s t u : State} {q y : Nat}
    {xs ys : List Nat}
    (he : Transition s q t) (hy : emit s q t.high = y)
    (ht : PairPath t xs ys u) :
    PairPath s (q :: xs) (y :: ys) u := by
  rw [← hy]
  exact PairPath.cons he ht

private theorem head_edge (a : Nat) (ha0 : 1 ≤ a) (ha9 : a ≤ 9) :
    Transition (initial 1) (a + 9) (headState a) ∧
      emit (initial 1) (a + 9) 0 = a := by
  have hd : (a + 9) / 10 = 1 := by omega
  have hm : (a + 9) % 10 = a - 1 := by omega
  constructor
  · refine ⟨by omega, ?_, Nat.zero_le 1, ?_, ?_⟩
    · intro _
      omega
    · simpa only [initial, headState, Nat.add_zero] using hd
    · simp [initial, headState, nextState, hd, hm]
  · change (a + 9) % 10 + 1 = a
    omega

private theorem first_low_edge (a : Nat) (ha0 : 1 ≤ a) (ha9 : a ≤ 9) :
    Transition (headState a) (9 - a) (steady (9 - a)) ∧
      emit (headState a) (9 - a) 0 = 9 := by
  have hd0 : (9 - a) / 10 = 0 := by omega
  have hd1 : (9 - a + 1) / 10 = 0 := by omega
  have hm0 : (9 - a) % 10 = 9 - a := by omega
  constructor
  · refine ⟨by omega, ?_, Nat.zero_le 1, ?_, ?_⟩
    · simp [headState]
    · simpa only [headState, steady, Nat.add_zero] using hd0
    · simp [headState, steady, nextState, hd0, hd1, hm0]
  · change (9 - a + 1) % 10 + (a - 1) = 9
    omega

private theorem steady_edge (p q : Nat) (hq : q ≤ 9) :
    Transition (steady p) q (steady q) ∧
      emit (steady p) q 0 = q + p := by
  have hd : q / 10 = 0 := by omega
  have hm : q % 10 = q := by omega
  constructor
  · refine ⟨by omega, ?_, Nat.zero_le 1, ?_, ?_⟩
    · simp [steady]
    · simpa only [steady, Nat.add_zero] using hd
    · simp [steady, nextState, hd, hm]
  · change (q + 0) % 10 + p = q + p
    simpa only [Nat.add_zero, hm]

private theorem steady_tail (a h k : Nat)
    (ha0 : 1 ≤ a) (ha9 : a ≤ 9) (hh : h ≤ 9) :
    PairPath (steady a)
      (alternating (9 - a) a k ++ [9 - a, h])
      (List.replicate (2 * k + 1) 9 ++ [9 - a + h])
      (steady h) := by
  have hx : 9 - a ≤ 9 := by omega
  have hs : (9 - a) + a = 9 := by omega
  have e0 := steady_edge a (9 - a) hx
  have e1 := steady_edge (9 - a) a ha9
  have eh := steady_edge (9 - a) h hh
  induction k with
  | zero =>
      change PairPath (steady a) [9 - a, h] [9, 9 - a + h] (steady h)
      exact path_cons_eq e0.1
        (show emit (steady a) (9 - a) 0 = 9 from e0.2.trans hs)
        (path_cons_eq eh.1
          (show emit (steady (9 - a)) h 0 = 9 - a + h from
            eh.2.trans (Nat.add_comm h (9 - a))) (PairPath.nil _))
  | succ k ih =>
      have hp := path_cons_eq e0.1 (show emit (steady a) (9 - a) 0 = 9 by omega)
        (path_cons_eq e1.1 (show emit (steady (9 - a)) a 0 = 9 by omega) ih)
      have hn : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      simpa only [alternating, List.cons_append, hn, List.replicate_succ] using hp

private theorem first_tail (a h k : Nat)
    (ha0 : 1 ≤ a) (ha9 : a ≤ 9) (hh : h ≤ 9) :
    PairPath (headState a)
      (alternating (9 - a) a k ++ [9 - a, h])
      (List.replicate (2 * k + 1) 9 ++ [9 - a + h])
      (steady h) := by
  have hs : (9 - a) + a = 9 := by omega
  have e0 := first_low_edge a ha0 ha9
  have e1 := steady_edge (9 - a) a ha9
  have eh := steady_edge (9 - a) h hh
  cases k with
  | zero =>
      change PairPath (headState a) [9 - a, h] [9, 9 - a + h] (steady h)
      exact path_cons_eq e0.1 e0.2
        (path_cons_eq eh.1
          (show emit (steady (9 - a)) h 0 = 9 - a + h from
            eh.2.trans (Nat.add_comm h (9 - a))) (PairPath.nil _))
  | succ k =>
      have hp := path_cons_eq e0.1 e0.2
        (path_cons_eq e1.1 (show emit (steady (9 - a)) a 0 = 9 by omega)
          (steady_tail a h k ha0 ha9 hh))
      have hn : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      simpa only [alternating, List.cons_append, hn, List.replicate_succ] using hp

/-- Exact original Ready and stepWord, for every repetition count. -/
theorem source_ready_step (a h k : Nat)
    (ha0 : 1 ≤ a) (ha9 : a ≤ 9) (hh : h ≤ 9) :
    Ready (sourceWord a h k) ∧
      stepWord (sourceWord a h k) =
        collarWord a (9 - a + h) (2 * h) (2 * k + 1) := by
  have e := head_edge a ha0 ha9
  have hp := path_cons_eq e.1 e.2 (first_tail a h k ha0 ha9 hh)
  have ht : Terminal (steady h) none := by
    simp [Terminal, steady]
  have hs := pairPath_semantics 1 (by decide)
    ((a + 9) :: (alternating (9 - a) a k ++ [9 - a, h]))
    (a :: (List.replicate (2 * k + 1) 9 ++ [9 - a + h]))
    (steady h) none hp ht
  simpa [sourceWord, collarWord, terminalExtra, terminalCenter, steady] using hs


/-- The source width grows uniformly with the repetition count. -/
theorem source_width (a h k : Nat) :
    width (sourceWord a h k) = 4 * k + 6 := by
  simp only [width, fullCoefficients, sourceWord, Option.toList_none,
    List.length_append, List.length_reverse, List.length_cons,
    List.length_nil, alternating_length]
  omega

theorem source_head (a h k : Nat) :
    columns (sourceWord a h k) 0 = a + 9 := by
  rfl

theorem source_first_carry (a h k : Nat)
    (ha0 : 1 ≤ a) (ha9 : a ≤ 9) :
    carry (columns (sourceWord a h k)) 1 = 1 := by
  change (columns (sourceWord a h k) 0 + 0) / 10 = 1
  rw [source_head]
  omega

/-- Growth is the actual final carry of this same original source. -/
theorem source_last_carry (a h k : Nat)
    (ha0 : 1 ≤ a) (ha9 : a ≤ 9) (hh : h ≤ 9) :
    carry (columns (sourceWord a h k)) (width (sourceWord a h k)) = 1 := by
  have hr := (source_ready_step a h k ha0 ha9 hh).1
  have ha := ready_admissible hr
  have hpos := ha.1
  have he := column_equation (columns (sourceWord a h k))
    (width (sourceWord a h k) - 1)
  have hIndex : width (sourceWord a h k) - 1 + 1 =
      width (sourceWord a h k) := by omega
  rw [hIndex] at he
  have ho := output_bounded (columns (sourceWord a h k))
    (width (sourceWord a h k) - 1)
  have hb := carry_bounded (columns (sourceWord a h k))
    (width (sourceWord a h k)) ha.2.2.1
    (width (sourceWord a h k)) (by omega)
  have hsym := ha.2.2.2.1 0 ha.1
  simp only [Nat.sub_zero, source_head] at hsym
  omega

/-- The original arithmetic guard follows from the already-proved numerical
semantics and modular step theorem, not a new finite certificate. -/
theorem source_guarded (a h k : Nat)
    (ha0 : 1 ≤ a) (ha9 : a ≤ 9) (hh : h ≤ 9)
    (hh3 : h % 3 ≠ 0) :
    G (sourceWord a h k) := by
  have hs := source_ready_step a h k ha0 ha9 hh
  have hv := value_mod33_equals_foldedResidue33
    (collarWord a (9 - a + h) (2 * h) (2 * k + 1))
  have hc := collar_residue a (9 - a + h) (2 * h) (2 * k + 1)
    (by omega)
  have hn : (2 * k + 1) % 2 ≠ 0 := by omega
  rw [if_neg hn] at hc
  rw [hc] at hv
  have hlinear :
      2 * a + 2 * (9 - a + h) + 15 + 10 * (2 * h) =
        33 + 22 * h := by omega
  rw [hlinear] at hv
  have ht3 := Nat.mod_mod_of_dvd
    (V (collarWord a (9 - a + h) (2 * h) (2 * k + 1)))
    (by decide : 3 ∣ 33)
  have hr3 := Nat.mod_mod_of_dvd (33 + 22 * h)
    (by decide : 3 ∣ 33)
  have hlin3 : (33 + 22 * h) % 3 = h % 3 := by omega
  rw [hv, hr3, hlin3] at ht3
  have hTarget : V (collarWord a (9 - a + h) (2 * h) (2 * k + 1)) % 3 ≠ 0 :=
    by omega
  have h11 : 11 ∣ V (sourceWord a h k) := by
    have hNone := value_mod33_equals_foldedResidue33 (sourceWord a h k)
    change V (sourceWord a h k) % 33 =
      (11 * pairMod33 (sourceWord a h k).pairs) % 33 at hNone
    have hv11 := Nat.mod_mod_of_dvd (V (sourceWord a h k))
      (by decide : 11 ∣ 33)
    have hr11 := Nat.mod_mod_of_dvd
      (11 * pairMod33 (sourceWord a h k).pairs) (by decide : 11 ∣ 33)
    rw [hNone, hr11] at hv11
    have hz : (11 * pairMod33 (sourceWord a h k).pairs) % 11 = 0 := by omega
    rw [hz] at hv11
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  apply Or.inr
  apply Or.inr
  apply (residue33_iff_dvd11_not_mod3 _).mpr
  refine ⟨h11, ?_⟩
  intro hZero
  have hSem := value_stepWord (sourceWord a h k) hs.1
  rw [hs.2] at hSem
  have hStep3 := congrArg (fun n : Nat => n % 3)
    (Lychrel196.step_mod9 (V (sourceWord a h k)))
  simp only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at hStep3
  omega

/-- Every upper-cap parameter, for every k, has an original guarded growing
predecessor. This is local realizability, with no accepted-DFA or orbit claim. -/
theorem upper_collar_realized (a h k : Nat)
    (hh : h = 5 ∨ h = 7 ∨ h = 8)
    (ha : h + 1 ≤ a) (ha9 : a ≤ 9) :
    Ready (sourceWord a h k) ∧
    G (sourceWord a h k) ∧
    carry (columns (sourceWord a h k)) (width (sourceWord a h k)) = 1 ∧
    stepWord (sourceWord a h k) =
      collarWord a (9 - a + h) (2 * h) (2 * k + 1) ∧
    9 - a + h ≤ 8 ∧
    ((a + (9 - a + h) = 14 ∧ 2 * h = 10) ∨
     (a + (9 - a + h) = 16 ∧ 2 * h = 14) ∨
     (a + (9 - a + h) = 17 ∧ 2 * h = 16)) := by
  have ha0 : 1 ≤ a := by omega
  have hh9 : h ≤ 9 := by omega
  have hh3 : h % 3 ≠ 0 := by omega
  have hs := source_ready_step a h k ha0 ha9 hh9
  exact ⟨hs.1, source_guarded a h k ha0 ha9 hh9 hh3,
    source_last_carry a h k ha0 ha9 hh9, hs.2, by omega, by omega⟩

#print axioms alternating_length
#print axioms source_ready_step
#print axioms source_width
#print axioms source_head
#print axioms source_first_carry
#print axioms source_last_carry
#print axioms source_guarded
#print axioms upper_collar_realized

end P196.OriginalArithmeticGuard.GrowingCollarFamily
