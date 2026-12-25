import P196.Foundations.LychrelDigitSums

/-!
The complete symmetric first-growth profile with an even three/six tail
has value three modulo nine. This is a coefficient statement: no digit
bound, independent carry choice, orbit assumption or truncation is used.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem ten_power_mod_nine (n : Nat) :
    10^n % 9 = 1 := by
  have h := congrArg (fun x => x % 9) (AstraModular.ten_pow_mod99 n)
  change (10^n % 99) % 9 = (if n%2 = 0 then 1 else 10) % 9 at h
  rw [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 99)] at h
  by_cases hn : n%2 = 0 <;> simpa [hn] using h

theorem value_mod_nine_eq_mass (g : Nat → Nat) (n : Nat) :
    DecimalDigits.value g n % 9 = DecimalMass.wordSum g n % 9 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [DecimalDigits.value, DecimalMass.wordSum, Nat.add_mod,
        Nat.mul_mod, ten_power_mod_nine, Nat.mul_one, Nat.mod_mod, ih]

theorem growth_prefix_mass (g : Nat → Nat) (j : Nat)
    (hj : 4 ≤ j)
    (h0 : g 0 = 10) (h1 : g 1 = 9) (h2 : g 2 = 0) (h3 : g 3 = 0)
    (hpre : ∀ i, 4 ≤ i → i < j → g i = 9) :
    DecimalMass.wordSum g j % 9 = 1 := by
  have hall : ∀ n, 4 ≤ n → n ≤ j →
      DecimalMass.wordSum g n % 9 = 1 := by
    intro n
    induction n with
    | zero => intro hn; omega
    | succ n ih =>
        intro hn hnj
        by_cases hn3 : n = 3
        · subst n
          simp [DecimalMass.wordSum, h0, h1, h2, h3]
        · have hn4 : 4 ≤ n := by omega
          have hprev := ih hn4 (by omega)
          have hgn := hpre n hn4 (by omega)
          change (DecimalMass.wordSum g n + g n) % 9 = 1
          simp only [Nat.add_mod, hprev, hgn, Nat.reduceMod, Nat.reduceAdd]
  exact hall j hj (Nat.le_refl j)

private theorem three_six_tail_mass (f : Nat → Nat) (k : Nat)
    (hf : ∀ i, i < 2*k →
      f i % 9 = (if i%2 = 0 then 3 else 6)) :
    DecimalMass.wordSum f (2*k) % 9 = 0 := by
  revert hf
  induction k with
  | zero =>
      intro _
      rfl
  | succ k ih =>
      intro hf
      have hprev := ih (fun i hi => hf i (by omega))
      have hp0 : (2*k)%2 = 0 := by omega
      have hp1 : (2*k+1)%2 ≠ 0 := by omega
      have hzero : f (2*k) % 9 = 3 := by
        simpa only [hp0, if_true] using hf (2*k) (by omega)
      have hone : f (2*k+1) % 9 = 6 := by
        simpa only [if_neg hp1] using hf (2*k+1) (by omega)
      have hlen : 2*(k+1) = 2*k+1+1 := by omega
      rw [hlen]
      change (DecimalMass.wordSum f (2*k) + f (2*k) + f (2*k+1)) % 9 = 0
      simp only [Nat.add_mod, hprev, hzero, hone, Nat.reduceMod, Nat.reduceAdd]

/-- The complete symmetric growth profile has value three modulo nine.
Only coefficient residues on the entire even tail are required. -/
theorem growth_three_six_profile_mod_nine
    (g : Nat → Nat) (j v : Nat)
    (hj : 4 ≤ j) (hcut : j+1 ≤ v)
    (hs : ∀ i, i < 2*v → g i = g (2*v-1-i))
    (h0 : g 0 = 10) (h1 : g 1 = 9) (h2 : g 2 = 0) (h3 : g 3 = 0)
    (hpre : ∀ i, 4 ≤ i → i < j → g i = 9)
    (hmarker : g j = 14)
    (heven : (v-j-1)%2 = 0)
    (hstrip : ∀ i, j+1 ≤ i → i < v →
      g i % 9 = (if (i-(j+1))%2 = 0 then 3 else 6)) :
    DecimalDigits.value g (2*v) % 9 = 3 := by
  let k := (v-j-1)/2
  have hdecomp := Nat.mod_add_div (v-j-1) 2
  have hlen : j+1+2*k = v := by
    dsimp only [k]
    omega
  have hprefix := growth_prefix_mass g j hj h0 h1 h2 h3 hpre
  have hmarkerPrefix : DecimalMass.wordSum g (j+1) % 9 = 6 := by
    simp only [DecimalMass.wordSum, Nat.add_mod, hprefix, hmarker,
      Nat.reduceMod, Nat.reduceAdd]
  have htail :
      DecimalMass.wordSum (fun i => g (j+1+i)) (2*k) % 9 = 0 := by
    apply three_six_tail_mass
    intro i hi
    have hlo : j+1 ≤ j+1+i := by omega
    have hhi : j+1+i < v := by omega
    have hshift : j+1+i-(j+1) = i := by omega
    simpa only [hshift] using hstrip (j+1+i) hlo hhi
  have hsplit := DecimalUnboundedMass.wordSum_split g (j+1) (2*k)
  rw [hlen] at hsplit
  have hhalf : DecimalMass.wordSum g v % 9 = 6 := by
    rw [hsplit]
    simp only [Nat.add_mod, hmarkerPrefix, htail, Nat.reduceAdd, Nat.reduceMod]
  have hreflection :
      DecimalMass.wordSum (fun i => g (v+i)) v = DecimalMass.wordSum g v := by
    calc
      DecimalMass.wordSum (fun i => g (v+i)) v =
          DecimalMass.wordSum (DecimalDigits.reflected g v) v := by
        apply DecimalMass.wordSum_congr
        intro i hi
        have hvi : v+i < 2*v := by omega
        have hrev : 2*v-1-(v+i) = v-1-i := by omega
        simpa only [DecimalDigits.reflected, hrev] using hs (v+i) hvi
      _ = DecimalMass.wordSum g v := DecimalMass.wordSum_reflected g v
  have hfull := DecimalUnboundedMass.wordSum_split g v v
  have hdouble : v+v = 2*v := by omega
  rw [hdouble, hreflection] at hfull
  calc
    DecimalDigits.value g (2*v) % 9 = DecimalMass.wordSum g (2*v) % 9 :=
      value_mod_nine_eq_mass g (2*v)
    _ = 3 := by
      rw [hfull]
      simp only [Nat.add_mod, hhalf, Nat.reduceAdd, Nat.reduceMod]

#print axioms growth_three_six_profile_mod_nine

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine
