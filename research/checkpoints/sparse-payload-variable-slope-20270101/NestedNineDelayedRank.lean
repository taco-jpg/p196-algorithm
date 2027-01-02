import P196.Foundations.LychrelDigitSums

/- Local arithmetic and a finite original-step example, not a general
   semantic proof or a Lychrel witness. -/
namespace P196.NestedNineDelayedRank

theorem singleton_nine (a b : Nat)
    (_ha : a ≤ 4) (hb : b ≤ 4) (h : 10*a = 9+b) :
    a = 1 ∧ b = 1 := by omega

set_option maxHeartbeats 2000000 in
theorem f_nine_edges (x a b l h p t : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (hl : l ≤ 1) (hh : h ≤ 1) (_hp : p ≤ 9) (ht : t ≤ 9)
    (hlo : x+a = p+10*l) (hhi : x+h = t+10*b)
    (hs : p+t = 9) :
    (a=0 ∧ b=0 ∧ x=4 ∧ l=0 ∧ h=1) ∨
    (a=0 ∧ b=1 ∧ x=9 ∧ l=0 ∧ h=1) ∨
    (a=0 ∧ b=1 ∧ x=14 ∧ l=1 ∧ h=1) ∨
    (a=1 ∧ b=1 ∧ x=14 ∧ l=1 ∧ h=0) ∨
    (a=1 ∧ b=0 ∧ x=9 ∧ l=1 ∧ h=0) ∨
    (a=1 ∧ b=0 ∧ x=4 ∧ l=0 ∧ h=0) := by omega

theorem delayed_entry_value (Q : Nat) (hQ : 308 ≤ Q) :
    307*Q + (Q-308) = 308*(Q-1) := by omega

theorem quotient_next_residue (q a b d : Nat)
    (hq : q % 9 = 1) (hab : a % 9 = b % 9)
    (hd : d+b = q+1+a) : d % 9 = 2 := by omega

theorem complementary_pal_quotient_excluded (D S : Nat)
    (h : D % 9 = 2) (hs : (D-1) % 9 = S % 9)
    (hS : S % 9 = 0) (_hD : 0 < D) : False := by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem concrete_three_clocks :
    Lychrel196.step 59940540 = 64445535 ∧
    Lychrel196.step 64445535 = 117999981 ∧
    Lychrel196.step 117999981 = 307999692 ∧
    307999692 = 308*(10^6-1) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem concrete_prefix_safe :
    ∀ k, k < 4 → ¬ Lychrel196.Palindrome (Lychrel196.orbit 59940540 k) := by
  apply Lychrel196.noPalindromeFor_sound
  decide

#print axioms singleton_nine
#print axioms f_nine_edges
#print axioms delayed_entry_value
#print axioms quotient_next_residue
#print axioms complementary_pal_quotient_excluded
#print axioms concrete_three_clocks
#print axioms concrete_prefix_safe
end P196.NestedNineDelayedRank
