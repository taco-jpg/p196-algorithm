import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

namespace P196.OriginalArithmeticGuard
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

def packState {N K : Nat} (a : Fin N) (b : Fin K) : Fin (N * K) :=
  ⟨a.val * K + b.val, by
    have hn := Nat.mul_le_mul_right K (Nat.succ_le_of_lt a.isLt)
    have hb := b.isLt
    rw [Nat.succ_mul] at hn
    omega⟩

def leftState {N K : Nat} (hk : 0 < K) (s : Fin (N * K)) : Fin N :=
  ⟨s.val / K, (Nat.div_lt_iff_lt_mul hk).2 s.isLt⟩

def rightState {N K : Nat} (hk : 0 < K) (s : Fin (N * K)) : Fin K :=
  ⟨s.val % K, Nat.mod_lt _ hk⟩

@[simp] theorem leftState_pack {N K : Nat} (hk : 0 < K)
    (a : Fin N) (b : Fin K) :
    leftState hk (packState a b) = a := by
  apply Fin.ext
  change (a.val * K + b.val) / K = a.val
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left b.isLt (a.val * K)

@[simp] theorem rightState_pack {N K : Nat} (hk : 0 < K)
    (a : Fin N) (b : Fin K) :
    rightState hk (packState a b) = b := by
  apply Fin.ext
  change (a.val * K + b.val) % K = b.val
  simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt b.isLt]

def combine {N K : Nat} (A : DFA N) (B : DFA K)
    (op : Bool → Bool → Bool) : DFA (N * K) where
  positive := Nat.mul_pos A.positive B.positive
  step s q := packState (A.step (leftState B.positive s) q)
    (B.step (rightState B.positive s) q)
  final s c := op (A.final (leftState B.positive s) c)
    (B.final (rightState B.positive s) c)

theorem combine_start {N K : Nat} (A : DFA N) (B : DFA K)
    (op : Bool → Bool → Bool) :
    (combine A B op).start = packState A.start B.start := by
  apply Fin.ext
  simp [DFA.start, packState]

theorem combine_run {N K : Nat} (A : DFA N) (B : DFA K)
    (op : Bool → Bool → Bool) (a : Fin N) (b : Fin K) (xs : List Nat) :
    (combine A B op).run (packState a b) xs =
      packState (A.run a xs) (B.run b xs) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons q qs ih =>
      simpa only [DFA.run_cons, combine, leftState_pack, rightState_pack]
        using ih (A.step a q) (B.step b q)

theorem combine_final {N K : Nat} (A : DFA N) (B : DFA K)
    (op : Bool → Bool → Bool) (w : Word) :
    (combine A B op).final ((combine A B op).run (combine A B op).start w.pairs) w.center =
      op (A.final (A.run A.start w.pairs) w.center)
        (B.final (B.run B.start w.pairs) w.center) := by
  rw [combine_start, combine_run]
  simp only [combine, leftState_pack, rightState_pack]

def intersection {N K : Nat} (A : DFA N) (B : DFA K) : DFA (N * K) :=
  combine A B (fun x y => x && y)

def union {N K : Nat} (A : DFA N) (B : DFA K) : DFA (N * K) :=
  combine A B (fun x y => x || y)

theorem intersection_accepts {N K : Nat} (A : DFA N) (B : DFA K) (w : Word) :
    (intersection A B).accepts w ↔ A.accepts w ∧ B.accepts w := by
  unfold intersection DFA.accepts
  rw [combine_final, Bool.and_eq_true]

theorem union_accepts {N K : Nat} (A : DFA N) (B : DFA K) (w : Word) :
    (union A B).accepts w ↔ A.accepts w ∨ B.accepts w := by
  unfold union DFA.accepts
  rw [combine_final, Bool.or_eq_true]

theorem intersection_closed {N K : Nat} (A : DFA N) (B : DFA K)
    (ha : Closed A) (hb : Closed B) : Closed (intersection A B) := by
  intro L q hq hw
  obtain ⟨a, b⟩ := (intersection_accepts A B _).mp hw
  exact (intersection_accepts A B _).mpr ⟨ha L q hq a, hb L q hq b⟩

theorem intersection_safe {N K : Nat} (A : DFA N) (B : DFA K)
    (ha : Safe A) : Safe (intersection A B) := by
  intro L q hq hw
  exact ha L q hq ((intersection_accepts A B _).mp hw).1

#print axioms leftState_pack
#print axioms rightState_pack
#print axioms combine_start
#print axioms combine_run
#print axioms combine_final
#print axioms intersection_accepts
#print axioms union_accepts
#print axioms intersection_closed
#print axioms intersection_safe
end P196.OriginalArithmeticGuard
