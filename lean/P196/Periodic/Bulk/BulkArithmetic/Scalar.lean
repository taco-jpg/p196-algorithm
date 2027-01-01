import P196.DigitCarry.Centres.PureProfiles.Actual

/-! REPORT_202 §4 / REPORT_212 §3: the complete constant-run scalar rule.
The neutral value is a relation with three possible outputs; it is not
silently treated as a deterministic noncritical symbol. -/

namespace PaperBulkArithmetic

def modulus (b : Nat) : Nat := 2*(b-1)
def phase (b s : Nat) : Nat := if s < b-1 then 2*s else 2*(s-(b-1))
def Interior (b s : Nat) : Prop := 0<s ∧ s<modulus b ∧ s≠b-1
def Closed (b s : Nat) : Prop := s=0 ∨ s=b-1 ∨ s=modulus b
def BulkStep (b s t : Nat) : Prop :=
  s≤modulus b ∧ if s=b-1 then Closed b t else t=phase b s

theorem low_column (b s α : Nat) (hb : 2≤b) (hs : s<b-1) (hα : α≤1) :
    (s+α)/b=0 ∧ (s+α)%b=s+α := by
  exact ⟨Nat.div_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩

theorem high_column (b s α : Nat) (hb : 2≤b)
    (hs : b-1<s) (hsb : s≤modulus b) (hα : α≤1) :
    (s+α)/b=1 ∧ (s+α)%b=s+α-b := by
  have hbound : b≤s+α ∧ s+α<2*b := by unfold modulus at hsb; omega
  have hd : (s+α)/b=1 := (Nat.div_eq_iff (by omega)).2 (by omega)
  have hm := Nat.mod_add_div (s+α) b
  rw [hd,Nat.mul_one] at hm
  exact ⟨hd,by omega⟩

theorem neutral_column (b α : Nat) (hb : 2≤b) (hα : α≤1) :
    (b-1+α)/b=α ∧ (b-1+α)%b=(if α=0 then b-1 else 0) := by
  have h : α=0 ∨ α=1 := by omega
  rcases h with rfl|rfl
  · simp [Nat.div_eq_of_lt (show b-1<b by omega),Nat.mod_eq_of_lt (show b-1<b by omega)]
  · simp [show b-1+1=b by omega,Nat.div_self (show 0<b by omega)]

theorem steady_low (b s : Nat) (hb : 2≤b) (hs : s<b-1) :
    (s+0)%b=s := by simpa using (low_column b s 0 hb hs (by omega)).2

theorem steady_high (b s : Nat) (hb : 2≤b)
    (hs : b-1<s) (hsb : s≤modulus b) : (s+1)%b=s-(b-1) := by
  have h := (high_column b s 1 hb hs hsb (by omega)).2
  omega

theorem phase_mod (b s : Nat) (hb : 2≤b) (hs : s<modulus b) :
    phase b s=(2*s)%modulus b := by
  have _ := hb
  unfold phase
  split
  · exact (Nat.mod_eq_of_lt (by unfold modulus; omega)).symm
  · have he : 2*s=modulus b+2*(s-(b-1)) := by unfold modulus at *; omega
    rw [he,Nat.add_mod_left,Nat.mod_eq_of_lt (by unfold modulus at *; omega)]

theorem phase_complement (b s : Nat) (hb : 2≤b) (hs : Interior b s) :
    phase b (modulus b-s)=modulus b-phase b s := by
  unfold Interior modulus at hs
  unfold phase modulus
  split <;> split <;> omega

theorem complement_interior (b s : Nat) (hs : Interior b s) :
    Interior b (modulus b-s) := by unfold Interior modulus at *; omega

theorem step_bound (b s t : Nat) (hb : 2≤b) (h : BulkStep b s t) : t≤modulus b := by
  have _ := hb
  unfold BulkStep at h
  split at h
  · unfold Closed at h
    unfold modulus at *
    omega
  · rcases h with ⟨hs,rfl⟩
    unfold phase modulus at *
    split <;> omega

theorem closed_invariant (b s t : Nat) (hb : 2≤b)
    (hs : Closed b s) (h : BulkStep b s t) : Closed b t := by
  rcases hs with rfl|rfl|rfl
  · have he : (0:Nat)≠b-1 := by omega
    apply Or.inl
    simpa [he,phase,show (0:Nat)<b-1 by omega] using h.2
  · simpa [BulkStep] using h.2
  · have he : modulus b≠b-1 := by unfold modulus; omega
    have hv : phase b (modulus b)=modulus b := by
      unfold phase modulus
      split <;> omega
    have ht : t=modulus b := by simpa [he,hv] using h.2
    exact Or.inr (Or.inr ht)

theorem not_closed_iff_interior (b s : Nat) (hs : s≤modulus b) :
    ¬Closed b s ↔ Interior b s := by unfold Closed Interior; omega

end PaperBulkArithmetic

#print axioms PaperBulkArithmetic.low_column
#print axioms PaperBulkArithmetic.high_column
#print axioms PaperBulkArithmetic.neutral_column
#print axioms PaperBulkArithmetic.phase_mod
#print axioms PaperBulkArithmetic.phase_complement
#print axioms PaperBulkArithmetic.closed_invariant
