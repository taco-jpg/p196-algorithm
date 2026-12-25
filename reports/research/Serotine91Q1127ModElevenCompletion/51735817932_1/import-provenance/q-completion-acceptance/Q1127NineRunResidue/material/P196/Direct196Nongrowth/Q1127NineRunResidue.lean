import P196.Direct196Nongrowth.FutureSixLowSeventh

namespace P196.Direct196Nongrowth.Q1127NineRunResidue

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Peel the two outer coefficients without a digit-bound assumption. -/
private theorem value_shell (q : Nat → Nat) (L : Nat) :
    value q (L+2) =
      q 0 + 10 * value (fun i => q (i+1)) L +
        q (L+1) * 10^(L+1) := by
  change value q (L+1) + q (L+1) * 10^(L+1) = _
  rw [value_shift]

/-- On odd total width, equal outer coefficients have the same mod11 sign. -/
private theorem odd_shell_mod (q : Nat → Nat) (L : Nat)
    (he : (L+1)%2=0) (hend : q (L+1)=q 0) :
    value q (L+2)%11 =
      (2*q 0 + 10*(value (fun i => q (i+1)) L%11))%11 := by
  have hdiv : 11 ∣ 99 := by decide
  have hp : 10^(L+1)%11=1 := by
    have h := congrArg (fun x : Nat => x%11)
      (AstraModular.ten_pow_mod99 (L+1))
    simpa only [Nat.mod_mod_of_dvd _ hdiv, if_pos he, Nat.reduceMod] using h
  calc
    value q (L+2)%11 =
        (q 0 + 10*value (fun i => q (i+1)) L +
          q 0*10^(L+1))%11 := by rw [value_shell, hend]
    _ = (q 0 + 10*value (fun i => q (i+1)) L + q 0)%11 := by
      simp only [Nat.add_mod, Nat.mul_mod, hp, Nat.mul_one, Nat.mod_mod]
    _ = (2*q 0 + 10*value (fun i => q (i+1)) L)%11 := by
      congr 1
      omega
    _ = (2*q 0 + 10*(value (fun i => q (i+1)) L%11))%11 := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

/-- A central ten with equally long runs of nine on either side. -/
private def centeredNines (m i : Nat) : Nat :=
  if i=m then 10 else 9

private theorem centered_nines_mod (m : Nat) :
    value (centeredNines m) (2*m+1)%11 =
      if m%2=0 then 10 else 8 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hz : (0 : Nat) ≠ m+1 := by omega
    have hleft : centeredNines (m+1) 0=9 := by
      simp only [centeredNines, if_neg hz]
    have hend :
        centeredNines (m+1) ((2*m+1)+1)=centeredNines (m+1) 0 := by
      have ht : (2*m+1)+1 ≠ m+1 := by omega
      simp only [centeredNines, if_neg ht, if_neg hz]
    have hmiddle :
        value (fun i => centeredNines (m+1) (i+1)) (2*m+1) =
          value (centeredNines m) (2*m+1) := by
      apply value_congr
      intro i _hi
      by_cases hi : i=m
      · subst i
        simp [centeredNines]
      · have hi' : i+1 ≠ m+1 := by omega
        simp only [centeredNines, if_neg hi', if_neg hi]
    have hs := odd_shell_mod (centeredNines (m+1)) (2*m+1)
      (by omega) hend
    rw [hmiddle, hleft, ih] at hs
    change value (centeredNines (m+1)) (2*(m+1)+1)%11 =
      if (m+1)%2=0 then 10 else 8
    have hlen : 2*(m+1)+1=(2*m+1)+2 := by omega
    rw [hlen]
    by_cases hm : m%2=0
    · have hnext : (m+1)%2 ≠ 0 := by omega
      simpa [hm, hnext] using hs
    · have hnext : (m+1)%2=0 := by omega
      simpa [hm, hnext] using hs

/-- The paired word is fully determined by its first half and reflection. -/
private theorem paired_word_mod (k : Nat) (q : Nat → Nat)
    (hs : ∀ i : Nat, i<2*k+9 → q i=q (2*k+9-1-i))
    (h0 : q 0=11) (h1 : q 1=2) (h2 : q 2=7)
    (hnines : ∀ i : Nat, 3≤i → i<k+4 → q i=9)
    (hcenter : q (k+4)=10) :
    value q (2*k+9)%11 = if k%2=0 then 2 else 0 := by
  have hs0 : q (2*k+8)=q 0 := by
    have h := hs 0 (by omega)
    have hi : 2*k+9-1-0=2*k+8 := by omega
    rw [hi] at h
    exact h.symm
  have hs1 : q (2*k+7)=q 1 := by
    have h := hs 1 (by omega)
    have hi : 2*k+9-1-1=2*k+7 := by omega
    rw [hi] at h
    exact h.symm
  have hs2 : q (2*k+6)=q 2 := by
    have h := hs 2 (by omega)
    have hi : 2*k+9-1-2=2*k+6 := by omega
    rw [hi] at h
    exact h.symm
  have hcore_value :
      value (fun i => q (i+3)) (2*k+3) =
        value (centeredNines (k+1)) (2*k+3) := by
    apply value_congr
    intro i hi
    by_cases hic : i=k+1
    · have hi3 : i+3=k+4 := by omega
      simp only [centeredNines, if_pos hic, hi3]
      exact hcenter
    · have hqi : q (i+3)=9 := by
        by_cases hilow : i<k+1
        · exact hnines (i+3) (by omega) (by omega)
        · have hr := hs (i+3) (by omega)
          rw [hr]
          exact hnines (2*k+9-1-(i+3)) (by omega) (by omega)
      simp only [centeredNines, if_neg hic]
      exact hqi
  have hcore :
      value (fun i => q (i+3)) (2*k+3)%11 =
        if (k+1)%2=0 then 10 else 8 := by
    rw [hcore_value]
    have hlen : 2*(k+1)+1=2*k+3 := by omega
    simpa only [hlen] using centered_nines_mod (k+1)
  have he0 : q ((2*k+7)+1)=q 0 := by
    have hi : (2*k+7)+1=2*k+8 := by omega
    simpa only [hi] using hs0
  have he1 : (fun i => q (i+1)) ((2*k+5)+1) =
      (fun i => q (i+1)) 0 := by
    change q (((2*k+5)+1)+1)=q 1
    have hi : ((2*k+5)+1)+1=2*k+7 := by omega
    simpa only [hi] using hs1
  have he2 : (fun i => q (i+2)) ((2*k+3)+1) =
      (fun i => q (i+2)) 0 := by
    change q (((2*k+3)+1)+2)=q 2
    have hi : ((2*k+3)+1)+2=2*k+6 := by omega
    simpa only [hi] using hs2
  have hv0 :
      value q (2*k+9)%11 =
        (2*q 0 + 10*(value (fun i => q (i+1)) (2*k+7)%11))%11 := by
    simpa only [Nat.add_assoc] using
      odd_shell_mod q (2*k+7) (by omega) he0
  have hv1 :
      value (fun i => q (i+1)) (2*k+7)%11 =
        (2*q 1 + 10*(value (fun i => q (i+2)) (2*k+5)%11))%11 := by
    simpa only [Nat.add_assoc] using
      odd_shell_mod (fun i => q (i+1)) (2*k+5) (by omega) he1
  have hv2 :
      value (fun i => q (i+2)) (2*k+5)%11 =
        (2*q 2 + 10*(value (fun i => q (i+3)) (2*k+3)%11))%11 := by
    simpa only [Nat.add_assoc] using
      odd_shell_mod (fun i => q (i+2)) (2*k+3) (by omega) he2
  rw [h2, hcore] at hv2
  rw [h1, hv2] at hv1
  rw [h0, hv1] at hv0
  by_cases hk : k%2=0
  · have hnext : (k+1)%2 ≠ 0 := by omega
    simpa [hk, hnext] using hv0
  · have hnext : (k+1)%2=0 := by omega
    simpa [hk, hnext] using hv0

/-- Every canonical realization of this paired word has the same residue. -/
theorem canonical_mod_eleven (k n : Nat) (d : Nat → Nat)
    (hd : Canonical n d (2*k+9))
    (hprefix :
      [columnSum d (2*k+9) 0, columnSum d (2*k+9) 1,
       columnSum d (2*k+9) 2]=[11,2,7])
    (hnines : ∀ i : Nat, 3≤i → i<k+4 → columnSum d (2*k+9) i=9)
    (hcenter : columnSum d (2*k+9) (k+4)=10) :
    n%11 = if k%2=0 then 1 else 0 := by
  have h0 : columnSum d (2*k+9) 0=11 := by
    simpa using congrArg (fun xs : List Nat => xs[0]!) hprefix
  have h1 : columnSum d (2*k+9) 1=2 := by
    simpa using congrArg (fun xs : List Nat => xs[1]!) hprefix
  have h2 : columnSum d (2*k+9) 2=7 := by
    simpa using congrArg (fun xs : List Nat => xs[2]!) hprefix
  have hv := paired_word_mod k (columnSum d (2*k+9))
    (columnSum_symmetric d (2*k+9)) h0 h1 h2 hnines hcenter
  have hstep := step_eq_word_value n d (columnSum d (2*k+9)) (2*k+9)
    hd (fun _ _ => rfl)
  have hmod := AstraModular.step_mod_of_dvd99 11 n d (2*k+9) (by decide) hd
  have hodd : (2*k+9)%2 ≠ 0 := by omega
  rw [if_neg hodd, hstep, hv] at hmod
  have hmul := Nat.mul_mod 2 n 11
  simp only [Nat.reduceMod] at hmul
  rw [hmul] at hmod
  have hbound := Nat.mod_lt n (by decide : 0<11)
  by_cases hk : k%2=0
  · simp only [if_pos hk] at hmod ⊢
    omega
  · simp only [if_neg hk] at hmod ⊢
    omega

#print axioms canonical_mod_eleven
end P196.Direct196Nongrowth.Q1127NineRunResidue
