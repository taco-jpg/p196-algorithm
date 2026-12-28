import P196.Foundations.LychrelDigitSums
namespace P196.Research.ForwardNextScalarIsolated
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

def ElevenTwelveNextRows (u v w q a b c : Nat) : Prop :=
  (u = 7 ∧ v = 15 ∧ w = 10 ∧ q = 1 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
  (u = 7 ∧ v = 15 ∧ w = 11 ∧ q = 2 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
  (u = 7 ∧ v = 15 ∧ w = 11 ∧ q = 3 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
  (u = 7 ∧ v = 16 ∧ w = 13 ∧ q = 6 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
  (u = 7 ∧ v = 16 ∧ w = 13 ∧ q = 7 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
  (u = 8 ∧ v = 17 ∧ w = 14 ∧ q = 8 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
  (u = 8 ∧ v = 17 ∧ w = 15 ∧ q = 10 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
  (u = 8 ∧ v = 17 ∧ w = 15 ∧ q = 11 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
  (u = 8 ∧ v = 18 ∧ w = 16 ∧ q = 12 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (u = 8 ∧ v = 18 ∧ w = 17 ∧ q = 15 ∧ a = 1 ∧ b = 1 ∧ c = 1)

theorem forward_next_scalar
    (x v w q a b c : Nat)
    (hxlo : 2 ≤ x) (hxhi : x ≤ 11)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hu : 0 = (x + a) / 10)
    (ht : 1 = (v + b) / 10)
    (hr : 1 = (w + c) / 10)
    (hv : v = (x + 1) % 10 + (x + a) % 10)
    (hw : w = v % 10 + (v + b) % 10)
    (hq : q = w % 10 + (w + c) % 10)
    (hFuture : q ≠ 0 ∧ q ≠ 4 ∧ q ≠ 5 ∧
      q ≠ 9 ∧ q ≠ 13 ∧ q ≠ 14) :
    (x = 7 ∨ x = 8) ∧ ElevenTwelveNextRows x v w q a b c := by
  have hx : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by
    clear hb hc ht hr hv hw hq hFuture
    omega
  have hA : a = 0 ∨ a = 1 := by
    clear hxlo hxhi hb hc hu ht hr hv hw hq hFuture hx
    omega
  have hB : b = 0 ∨ b = 1 := by
    clear hxlo hxhi ha hc hu ht hr hv hw hq hFuture hx hA
    omega
  have hC : c = 0 ∨ c = 1 := by
    clear hxlo hxhi ha hb hu ht hr hv hw hq hFuture hx hA hB
    omega
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases hC with rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hv <;> subst v <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hw <;> subst w <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hq <;> subst q <;>
    unfold ElevenTwelveNextRows <;> omega

#print axioms forward_next_scalar
end P196.Research.ForwardNextScalarIsolated
