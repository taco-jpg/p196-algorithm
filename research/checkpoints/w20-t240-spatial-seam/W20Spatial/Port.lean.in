import P196.W20ScalarT240.GaugeLists
import P196.W20ScalarT240.Tail

/-!
A vertical cut of the W20/scalar frame. On a moving edge the high digit
and target coefficient are both delayed. Only their difference is needed.
On a stationary even edge only the high digit is delayed. An odd edge is
aligned and stores zero. All three cases use the original physical clock.
-/
namespace W20Spatial
open W20ScalarT240
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

structure Port where
  lo : Nat
  hi : Nat
  delay : Nat
  deriving DecidableEq

def Legal (t b : Nat) : Prop := b ≤ 9 ∧ (clock t = 0 → b = 0)

def Valid (t : Nat) (p : Port) : Prop := p.lo ≤ 1 ∧ p.hi ≤ 1 ∧ Legal t p.delay

def Bind (t h d b : Nat) : Prop :=
  if advance t = 1 then h + b = d else if clock t = 0 then b = 0 else b = h

def Raw (t h d : Nat) (U V Y : List Nat) : Prop :=
  List.zipWith (· + ·) (U ++ [scalarDigit t])
      (if clock t = 0 then V ++ [scalarDigit t] else h :: V) =
    if advance t = 1 then d :: Y else Y ++ [scalar ((t+1)%240)]

def Aligned (t b : Nat) (U V Y : List Nat) : Prop :=
  Raw t (if advance t = 1 then 0 else b) b U V Y

private theorem moving (t : Nat) (ha : advance t = 1) : clock t ≠ 0 := by
  unfold clock advance at *
  split at ha <;> split <;> omega

private theorem delay_moving (t h d : Nat) (U V Y : List Nat)
    (ha : advance t = 1) (hu : ∀ a ∈ U, a ≤ 9) :
    Raw t h d U V Y ↔ ∃ b, Legal t b ∧ Bind t h d b ∧ Aligned t b U V Y := by
  have hg := moving t ha
  have hz : scalarDigit t ≤ 9 := by unfold scalarDigit; omega
  cases U with
  | nil =>
    simp only [Raw, Aligned, Legal, Bind, ha, hg, ↓reduceIte, List.nil_append,
      List.zipWith_cons_cons, List.cons.injEq, Nat.add_zero, false_implies, and_true]
    constructor
    · rintro ⟨he,hy⟩
      exact ⟨scalarDigit t, hz, by omega, rfl, hy⟩
    · rintro ⟨b,_,he,hb,hy⟩
      exact ⟨by omega,hy⟩
  | cons a U =>
    have h := hu a (by simp)
    simp only [Raw, Aligned, Legal, Bind, ha, hg, ↓reduceIte, List.cons_append,
      List.zipWith_cons_cons, List.cons.injEq, Nat.add_zero, false_implies, and_true]
    constructor
    · rintro ⟨he,hy⟩
      exact ⟨a,h,by omega,rfl,hy⟩
    · rintro ⟨b,_,he,hb,hy⟩
      exact ⟨by omega,hy⟩

/-- This eliminates the two delayed boundary values without truncating
a negative difference or losing either boundary check. -/
theorem bind_iff (t h d : Nat) (U V Y : List Nat)
    (hu : ∀ a ∈ U, a ≤ 9) (hh : h ≤ 9) :
    Raw t h d U V Y ↔ ∃ b, Legal t b ∧ Bind t h d b ∧ Aligned t b U V Y := by
  by_cases ha : advance t = 1
  · exact delay_moving t h d U V Y ha hu
  by_cases hg : clock t = 0
  · simp [Raw,Aligned,Legal,Bind,ha,hg]
    exact ⟨fun he => ⟨0,⟨by decide,rfl⟩,rfl,he⟩, fun ⟨_,_,_,he⟩ => he⟩
  · simp [Raw,Aligned,Legal,Bind,ha,hg,hh]
    exact ⟨fun he => ⟨h,hh,rfl,he⟩, fun ⟨_,_,he,hout⟩ => he ▸ hout⟩

def Emit (t b u v y : Nat) : Prop :=
  u + (if clock t = 0 then v else if advance t = 1 then 0 else b) =
    if advance t = 1 then b else y

theorem aligned_cons (t b u v y : Nat) (U V Y : List Nat)
    (hu : ∀ a ∈ U, a ≤ 9) (hv : v ≤ 9) :
    Aligned t b (u::U) (v::V) (y::Y) ↔
      Emit t b u v y ∧ ∃ c, Legal t c ∧ Bind t v y c ∧ Aligned t c U V Y := by
  rw [← bind_iff t v y U V Y hu hv]
  by_cases ha : advance t = 1
  · simp [Aligned, Raw, Emit, ha, moving t ha]
  by_cases hg : clock t = 0 <;> simp [Aligned, Raw, Emit, ha, hg]

end W20Spatial
