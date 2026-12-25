import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine

/-! Complete odd-width growth mass, retaining the actual central coefficient. -/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass

open DecimalDigits
open ZeroGapSevenEightGrowthCentreModNine

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem complementary_tail_mass
    (f : Nat → Nat) (r n : Nat) (hr : r = 2 ∨ r = 3)
    (hf : ∀ i, i < n →
      f i % 9 = (if i%2 = 0 then r else 9-r)) :
    DecimalMass.wordSum f n % 9 = (if n%2 = 0 then 0 else r) := by
  have hr9 : r < 9 := by rcases hr with h2 | h3 <;> omega
  revert hf
  induction n with
  | zero =>
      intro _
      rfl
  | succ n ih =>
      intro hf
      have hprev := ih (fun i hi => hf i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      have hcoefficient := hf n (Nat.lt_succ_self n)
      change (DecimalMass.wordSum f n + f n) % 9 =
        (if (n+1)%2 = 0 then 0 else r)
      rw [Nat.add_mod, hprev, hcoefficient]
      by_cases hn : n%2 = 0
      · have hn1 : (n+1)%2 ≠ 0 := by omega
        simp only [if_pos hn, if_neg hn1, Nat.zero_add]
        exact Nat.mod_eq_of_lt hr9
      · have hn1 : (n+1)%2 = 0 := by omega
        have hsum : r+(9-r) = 9 := by omega
        simp only [if_neg hn, if_pos hn1, hsum, Nat.reduceMod]

private theorem double_add_mod_congr (A B C : Nat)
    (h : A % 9 = B % 9) :
    (2*A+C) % 9 = (2*B+C) % 9 := by
  have hmul : (2*A) % 9 = (2*B) % 9 := by
    calc
      (2*A) % 9 = ((2%9)*(A%9)) % 9 := Nat.mul_mod 2 A 9
      _ = ((2%9)*(B%9)) % 9 :=
        congrArg (fun n => ((2%9)*n)%9) h
      _ = (2*B) % 9 := (Nat.mul_mod 2 B 9).symm
  calc
    (2*A+C) % 9 = ((2*A)%9+C%9)%9 := Nat.add_mod (2*A) C 9
    _ = ((2*B)%9+C%9)%9 :=
      congrArg (fun n => (n+C%9)%9) hmul
    _ = (2*B+C) % 9 := (Nat.add_mod (2*B) C 9).symm

/-- Both complete half profiles and the actual centre contribute to the
value. Arbitrary coefficient representatives with the given residues are
permitted; there is no digit bound or orbit assumption. -/
theorem growth_complementary_odd_profile_mod_nine
    (g : Nat → Nat) (j v r : Nat)
    (hj : 4 ≤ j) (hcut : j+1 ≤ v) (hr : r = 2 ∨ r = 3)
    (hs : ∀ i, i < 2*v+1 → g i = g (2*v+1-1-i))
    (h0 : g 0 = 10) (h1 : g 1 = 9) (h2 : g 2 = 0) (h3 : g 3 = 0)
    (hpre : ∀ i, 4 ≤ i → i < j → g i = 9)
    (hmarker : g j = 14)
    (hstrip : ∀ i, j+1 ≤ i → i < v →
      g i % 9 = (if (i-(j+1))%2 = 0 then r else 9-r)) :
    DecimalDigits.value g (2*v+1) % 9 =
      (2*(6+(if (v-j-1)%2 = 0 then 0 else r))+g v) % 9 := by
  let m := v-j-1
  have hlength : j+1+m = v := by
    dsimp only [m]
    omega
  have hprefix := growth_prefix_mass g j hj h0 h1 h2 h3 hpre
  have hmarkerPrefix : DecimalMass.wordSum g (j+1) % 9 = 6 := by
    simp only [DecimalMass.wordSum, Nat.add_mod, hprefix, hmarker,
      Nat.reduceMod, Nat.reduceAdd]
  have htail : DecimalMass.wordSum (fun i => g (j+1+i)) m % 9 =
      (if m%2 = 0 then 0 else r) := by
    apply complementary_tail_mass (fun i => g (j+1+i)) r m hr
    intro i hi
    have hlo : j+1 ≤ j+1+i := by omega
    have hhi : j+1+i < v := by omega
    have hshift : j+1+i-(j+1) = i := by omega
    simpa only [hshift] using hstrip (j+1+i) hlo hhi
  have hsplit := DecimalUnboundedMass.wordSum_split g (j+1) m
  rw [hlength] at hsplit
  have hhalf : DecimalMass.wordSum g v % 9 =
      (6+(if m%2 = 0 then 0 else r)) % 9 := by
    calc
      DecimalMass.wordSum g v % 9 =
          (DecimalMass.wordSum g (j+1) % 9 +
            DecimalMass.wordSum (fun i => g (j+1+i)) m % 9) % 9 := by
        rw [hsplit, Nat.add_mod]
      _ = (6+(if m%2 = 0 then 0 else r)) % 9 := by
        rw [hmarkerPrefix, htail]
  have hreflection :
      DecimalMass.wordSum (fun i => g (v+1+i)) v =
        DecimalMass.wordSum g v := by
    calc
      DecimalMass.wordSum (fun i => g (v+1+i)) v =
          DecimalMass.wordSum (DecimalDigits.reflected g v) v := by
        apply DecimalMass.wordSum_congr
        intro i hi
        have hvi : v+1+i < 2*v+1 := by omega
        have hrev : 2*v+1-1-(v+1+i) = v-1-i := by omega
        simpa only [DecimalDigits.reflected, hrev] using hs (v+1+i) hvi
      _ = DecimalMass.wordSum g v := DecimalMass.wordSum_reflected g v
  have hfull := DecimalUnboundedMass.wordSum_split g (v+1) v
  have hwidth : v+1+v = 2*v+1 := by omega
  rw [hwidth, hreflection] at hfull
  change DecimalMass.wordSum g (2*v+1) =
    DecimalMass.wordSum g v + g v + DecimalMass.wordSum g v at hfull
  change DecimalDigits.value g (2*v+1) % 9 =
    (2*(6+(if m%2 = 0 then 0 else r))+g v) % 9
  calc
    DecimalDigits.value g (2*v+1) % 9 =
        DecimalMass.wordSum g (2*v+1) % 9 :=
      value_mod_nine_eq_mass g (2*v+1)
    _ = (2*DecimalMass.wordSum g v+g v) % 9 := by
      rw [hfull]
      congr 1 <;> omega
    _ = (2*(6+(if m%2 = 0 then 0 else r))+g v) % 9 := by
      exact double_add_mod_congr (DecimalMass.wordSum g v)
        (6+(if m%2 = 0 then 0 else r)) (g v) hhalf

#print axioms growth_complementary_odd_profile_mod_nine

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass
