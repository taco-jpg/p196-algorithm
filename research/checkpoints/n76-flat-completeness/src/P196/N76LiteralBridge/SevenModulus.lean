import P196.N76LiteralBridge.TraceRealization

/-! Seven consecutive matched steps starting at an odd absolute phase.
The two streams and the two time offsets may be different. -/
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def row (Q : Nat → List Nat) (s : Nat) := Q (s%228)
def literal (s : Nat) := tableFrame (s%76)
def Joint (f : LiteralFrame) (A B : List Nat) :=
  Low f A = Low f B ∧ High f A = High f B

def Seven (Q Z : Nat → List Nat) (s t : Nat) : Prop :=
  ∀ i, i < 7 → Joint (literal (s+i)) (row Q (s+i)) (row Z (t+i))

theorem actual_row (Q : Nat → List Nat) (h : First228 Q) (s : Nat) :
    Accept (literal s) (row Q s) (row Q (s+1)) := by
  have a := (literal_first228_iff_original Q).mpr h (s%228) (Nat.mod_lt _ (by decide))
  have h1 : (s%228)%76 = s%76 := by omega
  have h2 : (s%228+1)%228 = (s+1)%228 := by omega
  simpa only [literal, row, Nat.mod_mod, h1, h2] using a

theorem row_width (Q : Nat → List Nat) (h : First228 Q) (s : Nat) :
    (row Q (s+1)).length = (row Q s).length := by
  have h76 : s%76 < 76 := Nat.mod_lt _ (by decide)
  exact N76Construction.accepted_width_eq (s%76) (by omega) _ _
    ((table_accept_iff_original _ h76 _ _).mp (actual_row Q h s))

private def selected (f : LiteralFrame) (A : List Nat) : N152CarrySeparation.Frame :=
  ⟨f.lowIn, f.highIn, f.targetLeft.length,
    if exitCarry A f.lowIn = 0 then f.lowHead0 else f.lowHead1,
    if exitCarry A.reverse f.highIn = 0 then f.highLeft0 else f.highLeft1,
    if exitCarry A f.lowIn = 0 then f.highRight0 else f.highRight1⟩

private theorem odd_selected (s : Nat) (ho : s%2 = 1) (A : List Nat) :
    N152CarrySeparation.aligned (selected (literal s) A) := by
  have hall : ∀ i : Fin 38,
      let f := tableFrame (2*i.val+1)
      f.highLeft0=[] ∧ f.highLeft1=[] ∧ f.lowHead0.length=f.highRight0.length ∧
        f.lowHead1.length=f.highRight1.length := by decide
  let i : Fin 38 := ⟨(s%76)/2, by omega⟩
  have hi : 2*i.val+1=s%76 := by dsimp [i]; omega
  have h := hall i
  dsimp only at h
  rw [hi] at h
  unfold N152CarrySeparation.aligned selected literal
  simp only [h.1, h.2.1, ite_self, true_and]
  split <;> first | exact h.2.2.1 | exact h.2.2.2

private theorem crop_eq (f : LiteralFrame) (A X : List Nat)
    (h : Accept f A X) (hw : X.length=A.length) :
    X = N152CarrySeparation.next (selected f A) A := by
  change X = ((frameWindow f A).drop f.targetLeft.length).take A.length
  rw [h.2.2.1, List.append_assoc, List.drop_left, ← hw, List.take_left]

private theorem paired_step (Q Z : Nat → List Nat) (hq : First228 Q) (hz : First228 Z)
    (s t : Nat) (hst : s%76=t%76) (hm : Joint (literal s) (row Q s) (row Z t)) :
    Paired (selected (literal s) (row Q s)) (row Q s) (row Z t)
      (row Q (s+1)) (row Z (t+1)) := by
  have eq : literal t = literal s := by unfold literal; rw [hst]
  have z := actual_row Z hz t
  rw [eq] at z
  have len := congrArg List.length hm.1
  simp only [Low,trace_length] at len
  have lo := congrArg traceExit hm.1
  have hi := congrArg traceExit hm.2
  simp only [Low, High, traceExit_eq] at lo hi
  have hs : selected (literal s) (row Q s) = selected (literal s) (row Z t) := by
    simp only [selected, lo, hi]
  refine ⟨by omega, hm.1, hm.2, crop_eq _ _ _ (actual_row Q hq s) (row_width Q hq s), ?_⟩
  rw [hs]
  exact crop_eq _ _ _ z (row_width Z hz t)

theorem seven_modulus (Q Z : Nat → List Nat) (hq : First228 Q) (hz : First228 Z)
    (s t : Nat) (hst : s%76=t%76) (ho : s%2=1) (hm : Seven Q Z s t) :
    (row Q (s+7)).length = (row Z (t+7)).length ∧
    divisible 16 (delta (row Q (s+7)) (row Z (t+7))) := by
  let A := fun i => row Q (s+i)
  let B := fun i => row Z (t+i)
  let F := fun i => selected (literal (s+i)) (A i)
  have p : ∀ i, i < 7 → Paired (F i) (A i) (B i) (A (i+1)) (B (i+1)) := by
    intro i hi
    simpa only [F,A,B,Nat.add_assoc] using
      paired_step Q Z hq hz (s+i) (t+i) (by omega) (hm i hi)
  have e : ∀ i : Nat, i%2=0 → N152CarrySeparation.aligned (F i) :=
    fun i hi => odd_selected (s+i) (by omega) _
  have h1 : divisible 2 (delta (A 1) (B 1)) :=
    paired_doubles _ _ _ _ _ 1 (p 0 (by decide)) (e 0 rfl) (fun d _ => ⟨d, by simp⟩)
  have h3 : divisible 4 (delta (A 3) (B 3)) :=
    two_steps_double _ _ _ _ _ _ _ _ 2 (p 1 (by decide)) (p 2 (by decide)) (Or.inr (e 2 rfl)) h1
  have h5 : divisible 8 (delta (A 5) (B 5)) :=
    two_steps_double _ _ _ _ _ _ _ _ 4 (p 3 (by decide)) (p 4 (by decide)) (Or.inr (e 4 rfl)) h3
  have h7 : divisible 16 (delta (A 7) (B 7)) :=
    two_steps_double _ _ _ _ _ _ _ _ 8 (p 5 (by decide)) (p 6 (by decide)) (Or.inr (e 6 rfl)) h5
  exact ⟨(row_width Q hq (s+6)).trans ((p 6 (by decide)).1.trans
    (row_width Z hz (t+6)).symm), h7⟩

#print axioms actual_row
#print axioms row_width
#print axioms seven_modulus
end N76LiteralBridge.FlatComplete
