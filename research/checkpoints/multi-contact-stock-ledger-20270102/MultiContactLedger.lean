import Std

/-! Local arithmetic for simultaneous symmetric packet contacts.
The indexed physical packet/reflection adapter is in README.md.
No all-time closure claim. -/
namespace MultiContactStockLedger
set_option autoImplicit false

def bit (a : Int) : Prop := 0≤a ∧ a≤1

theorem strictExit (q a b : Int)
    (hq : (0≤q ∧ q≤8) ∨ (10≤q ∧ q≤18))
    (ha : bit a) (hb : bit b) :
    (q+a)/10=(q+b)/10 := by
  unfold bit at ha hb
  omega

theorem leadingRunCorrection (q : Int) (hq : 0≤q ∧ q≤18) :
    (q=9 → (q+1)%10=q%10-9 ∧ (q+1)/10=q/10+1) ∧
    (q≠9 → (q+1)%10=q%10+1 ∧ (q+1)/10=q/10) := by
  omega

/-- The two G boundary coefficients of a separated nonempty gap are
positive; deleting the gap before contact corrections merges them
to the baseline seam x%10+y%10. -/
theorem growthGapBaseline (x y a b : Int)
    (hx : 1≤x ∧ x≤18) (hy : 1≤y ∧ y≤18)
    (ha : bit a) (hb : bit b) :
    0<(x+a)/10+x%10 ∧
    0<y%10+(y+b)/10 ∧
    ((x%10+y%10=0) ↔ (x=10 ∧ y=10)) := by
  unfold bit at ha hb
  omega

/-- A strict site hit by both contacts is a single lost old zero. -/
theorem distinctResetHit (a b : Int) (ha : bit a) (hb : bit b) :
    (if a+b>0 then 1 else 0)=a+b-a*b := by
  unfold bit at ha hb
  have ha' : a=0 ∨ a=1 := by omega
  have hb' : b=0 ∨ b=1 := by omega
  rcases ha' with h|h <;> rcases hb' with k|k <;> simp [h,k]

/-- Exact zero-indicator contact expansion, before any summation over
the new physical reflection. -/
theorem zeroProductDelta (z w e f : Int) :
    (z+e)*(w+f)=z*w + z*f + w*e + e*f := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm e w]
  ac_rfl

def encSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, x => x 0+encSum n (fun i => x (i+1))

/-- Indexed sum of exact site corrections, counting raw physical
columns (a genuine center is one site, not two). -/
theorem addLedger (n : Nat) : ∀ a b : Nat → Int,
    encSum n (fun i => a i+b i)=encSum n a+encSum n b := by
  induction n with
  | zero =>
    intro a b
    simp [encSum]
  | succ n ih =>
    intro a b
    simp only [encSum]
    rw [ih (fun i => a (i+1)) (fun i => b (i+1))]
    omega

theorem foldedZeroLedger (n : Nat) (z e : Nat → Int) :
    encSum n (fun i => (z i+e i)*(z (n-1-i)+e (n-1-i))) =
    encSum n (fun i => z i*z (n-1-i)) +
      encSum n (fun i => z i*e (n-1-i)+z (n-1-i)*e i+e i*e (n-1-i)) := by
  have hs : (fun i => (z i+e i)*(z (n-1-i)+e (n-1-i))) =
      (fun i => z i*z (n-1-i)+
        (z i*e (n-1-i)+z (n-1-i)*e i+e i*e (n-1-i))) := by
    funext i
    rw [zeroProductDelta]
    ac_rfl
  rw [hs, addLedger]

#print axioms strictExit
#print axioms leadingRunCorrection
#print axioms growthGapBaseline
#print axioms distinctResetHit
#print axioms zeroProductDelta
#print axioms addLedger
#print axioms foldedZeroLedger
end MultiContactStockLedger
