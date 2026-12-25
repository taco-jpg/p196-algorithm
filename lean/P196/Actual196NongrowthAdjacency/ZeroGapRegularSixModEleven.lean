import P196.Foundations.LychrelDigitSums

/-!
Complete finite regular-six source arithmetic modulo eleven.
This source proves necessary carry-mask restrictions from an explicit whole
symmetric word and its supplied complete-value residue. Native verification pending.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapRegularSixModEleven

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem ten_power_mod_eleven (n : Nat) :
    10^n % 11 = if n%2 = 0 then 1 else 10 := by
  have h := congrArg (fun x => x%11) (AstraModular.ten_pow_mod99 n)
  change (10^n%99)%11 = (if n%2 = 0 then 1 else 10)%11 at h
  rw [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 99)] at h
  by_cases hn : n%2 = 0 <;> simpa [hn] using h

#check ten_power_mod_eleven

private theorem add_multiple_eleven (x y : Nat) :
    (x+11*y)%11 = x%11 := by
  rw [Nat.add_mod, Nat.mul_mod] <;>
    simp only [Nat.mod_self, Nat.zero_mul, Nat.zero_mod,
    Nat.add_zero, Nat.mod_mod]

private theorem linear_mod_eleven_congr (a b x y : Nat)
    (h : x%11 = y%11) :
    (a+b*x)%11 = (a+b*y)%11 := by
  have hx : (a+b*x)%11 = (a%11+(b%11*(x%11))%11)%11 := by
    rw [Nat.add_mod, Nat.mul_mod]
  have hy : (a+b*y)%11 = (a%11+(b%11*(y%11))%11)%11 := by
    rw [Nat.add_mod, Nat.mul_mod]
  exact hx.trans ((congrArg
    (fun z => (a%11+(b%11*z)%11)%11) h).trans hy.symm)

private theorem odd_outer_pair_mod_eleven
    (q : Nat → Nat) (L c : Nat)
    (hodd : L%2 = 1) (h0 : q 0 = c) (hhigh : q (L+1) = c) :
    value q (L+2)%11 =
      (2*c+10*value (fun i => q (i+1)) L)%11 := by
  have hp : 10^(L+1)%11 = 1 := by
    have h := ten_power_mod_eleven (L+1)
    have he : (L+1)%2 = 0 := by omega
    simpa only [if_pos he] using h
  have hv : value q (L+2) =
      q 0+10*value (fun i => q (i+1)) L+q (L+1)*10^(L+1) := by
    change value q (L+1)+q (L+1)*10^(L+1) = _
    rw [value_shift]
  rw [hv, h0, hhigh]
  have hm : (c*10^(L+1))%11 = c%11 := by
    rw [Nat.mul_mod, hp] <;>
      simp only [Nat.mul_one, Nat.mod_mod]
  calc
    (c+10*value (fun i => q (i+1)) L+c*10^(L+1))%11 =
        ((c+10*value (fun i => q (i+1)) L)%11+
          (c*10^(L+1))%11)%11 := Nat.add_mod _ _ _
    _ = ((c+10*value (fun i => q (i+1)) L)%11+c%11)%11 := by rw [hm]
    _ = (c+10*value (fun i => q (i+1)) L+c)%11 := (Nat.add_mod _ _ _).symm
    _ = (2*c+10*value (fun i => q (i+1)) L)%11 := by
      congr 1
      omega

#check odd_outer_pair_mod_eleven

private def coreResidue (A B D E F : Nat) : Nat :=
  7+4*(A+D+F)+7*(B+E)

/-- Exact thirteen-coefficient core. The positive identity avoids signed
subtraction and concerns the complete core, including its reflected half. -/
private theorem core_thirteen_mod_eleven
    (q : Nat → Nat) (A B D E F : Nat)
    (hs : ∀ i, i < 13 → q i = q (13-1-i))
    (h0 : q 0 = 14)
    (h1 : q 1 = 3+9*A) (h2 : q 2 = 4+9*B)
    (h3 : q 3 = 1+9*D) (h4 : q 4 = 8+9*E)
    (h5 : q 5 = 5+9*F) (h6 : q 6 = 6) :
    value q 13%11 = coreResidue A B D E F%11 := by
  have h7 : q 7 = 5+9*F := by
    simpa only [Nat.reduceSub, h5] using hs 7 (by decide)
  have h8 : q 8 = 8+9*E := by
    simpa only [Nat.reduceSub, h4] using hs 8 (by decide)
  have h9 : q 9 = 1+9*D := by
    simpa only [Nat.reduceSub, h3] using hs 9 (by decide)
  have h10 : q 10 = 4+9*B := by
    simpa only [Nat.reduceSub, h2] using hs 10 (by decide)
  have h11 : q 11 = 3+9*A := by
    simpa only [Nat.reduceSub, h1] using hs 11 (by decide)
  have h12 : q 12 = 14 := by
    simpa only [Nat.reduceSub, h0] using hs 12 (by decide)
  have hv : value q 13 = coreResidue A B D E F+
      11*(1303805143767+81818181826*A+8181818263*B+
        818182636*D+81826363*E+8263636*F) := by
    simp only [value, h0, h1, h2, h3, h4, h5, h6,
      h7, h8, h9, h10, h11, h12, Nat.reducePow, coreResidue] <;>
      omega
  rw [hv, add_multiple_eleven]

#check core_thirteen_mod_eleven

private theorem nine_shell_involution (x : Nat) :
    (18+10*(18+10*x))%11 = x%11 := by
  have he : 18+10*(18+10*x) = x+11*(18+9*x) := by omega
  rw [he, add_multiple_eleven]

private theorem prefix_eighteen_zero_identity (x : Nat) :
    (36+10*(10*x))%11 = (3+x)%11 := by
  have he : 36+10*(10*x) = (3+x)+11*(3+9*x) := by omega
  rw [he, add_multiple_eleven]

/-- Every actual nine shell is retained; its parity is the parity of its
number of symmetric pairs, not a count of selected non-nine entries. -/
private theorem neutral_core_mod_eleven
    (n : Nat) (q : Nat → Nat) (A B D E F : Nat)
    (hs : ∀ i, i < 2*n+13 → q i = q (2*n+13-1-i))
    (hpre : ∀ i, i < n → q i = 9)
    (h0 : q n = 14)
    (h1 : q (n+1) = 3+9*A) (h2 : q (n+2) = 4+9*B)
    (h3 : q (n+3) = 1+9*D) (h4 : q (n+4) = 8+9*E)
    (h5 : q (n+5) = 5+9*F) (h6 : q (n+6) = 6) :
    value q (2*n+13)%11 =
      (if n%2 = 0 then coreResidue A B D E F
        else 18+10*coreResidue A B D E F)%11 := by
  induction n generalizing q with
  | zero =>
      change value q 13%11 = coreResidue A B D E F%11
      exact core_thirteen_mod_eleven q A B D E F hs h0 h1 h2 h3 h4 h5 h6
  | succ n ih =>
      let q' : Nat → Nat := fun i => q (i+1)
      have hs' : ∀ i, i < 2*n+13 → q' i = q' (2*n+13-1-i) := by
        intro i hi
        have h := hs (i+1) (by omega)
        have ix : 2*(n+1)+13-1-(i+1) = (2*n+13-1-i)+1 := by omega
        simpa only [q', ix] using h
      have hpre' : ∀ i, i < n → q' i = 9 := by
        intro i hi
        exact hpre (i+1) (by omega)
      have h0' : q' n = 14 := h0
      have h1' : q' (n+1) = 3+9*A := by
        simpa only [q', Nat.add_assoc] using h1
      have h2' : q' (n+2) = 4+9*B := by
        simpa only [q', Nat.add_assoc] using h2
      have h3' : q' (n+3) = 1+9*D := by
        simpa only [q', Nat.add_assoc] using h3
      have h4' : q' (n+4) = 8+9*E := by
        simpa only [q', Nat.add_assoc] using h4
      have h5' : q' (n+5) = 5+9*F := by
        simpa only [q', Nat.add_assoc] using h5
      have h6' : q' (n+6) = 6 := by
        simpa only [q', Nat.add_assoc] using h6
      have hin := ih q' hs' hpre' h0' h1' h2' h3' h4' h5' h6'
      have hlo : q 0 = 9 := hpre 0 (by omega)
      have hhi : q ((2*n+13)+1) = 9 := by
        have h := hs 0 (by omega)
        have ix : 2*(n+1)+13-1-0 = (2*n+13)+1 := by omega
        rw [ix, hlo] at h
        exact h.symm
      have hw : 2*(n+1)+13 = (2*n+13)+2 := by omega
      have hp := odd_outer_pair_mod_eleven q (2*n+13) 9
        (by omega) hlo hhi
      have hout : value q (2*(n+1)+13)%11 =
          (18+10*value q' (2*n+13))%11 := by
        simpa only [hw, q'] using hp
      have hm := linear_mod_eleven_congr 18 10
        (value q' (2*n+13))
        (if n%2 = 0 then coreResidue A B D E F
          else 18+10*coreResidue A B D E F) hin
      rw [hout, hm]
      by_cases hn : n%2 = 0
      · have hn1 : (n+1)%2 ≠ 0 := by omega
        simp only [if_pos hn, if_neg hn1]
      · have hn1 : (n+1)%2 = 0 := by omega
        simp only [if_neg hn, if_pos hn1]
        exact nine_shell_involution (coreResidue A B D E F)

#check neutral_core_mod_eleven

private theorem odd_core_reduction (A B D E F : Nat) :
    (3+(18+10*coreResidue A B D E F))%11 =
      (3+7*(A+D+F)+4*(B+E))%11 := by
  have he : 3+(18+10*coreResidue A B D E F) =
      (3+7*(A+D+F)+4*(B+E))+11*(8+3*(A+D+F)+6*(B+E)) := by
    dsimp only [coreResidue]
    omega
  rw [he, add_multiple_eleven]

private theorem complete_regular_core_mod_eleven
    (n : Nat) (q : Nat → Nat) (A B D E F : Nat)
    (hs : ∀ i, i < 2*n+17 → q i = q (2*n+17-1-i))
    (h0 : q 0 = 18) (h1 : q 1 = 0)
    (hpre : ∀ i, 2 ≤ i → i < n+2 → q i = 9)
    (hmark : q (n+2) = 14)
    (hA : q (n+3) = 3+9*A) (hB : q (n+4) = 4+9*B)
    (hD : q (n+5) = 1+9*D) (hE : q (n+6) = 8+9*E)
    (hF : q (n+7) = 5+9*F) (hcentre : q (n+8) = 6) :
    value q (2*n+17)%11 =
      if n%2 = 0 then (10+4*(A+D+F)+7*(B+E))%11
        else (3+7*(A+D+F)+4*(B+E))%11 := by
  let q1 : Nat → Nat := fun i => q (i+1)
  let q2 : Nat → Nat := fun i => q (i+2)
  have hs2 : ∀ i, i < 2*n+13 → q2 i = q2 (2*n+13-1-i) := by
    intro i hi
    have h := hs (i+2) (by omega)
    have ix : 2*n+17-1-(i+2) = (2*n+13-1-i)+2 := by omega
    simpa only [q2, ix] using h
  have hpre2 : ∀ i, i < n → q2 i = 9 := by
    intro i hi
    exact hpre (i+2) (by omega) (by omega)
  have hmark2 : q2 n = 14 := hmark
  have hA2 : q2 (n+1) = 3+9*A := by
    simpa only [q2, Nat.add_assoc] using hA
  have hB2 : q2 (n+2) = 4+9*B := by
    simpa only [q2, Nat.add_assoc] using hB
  have hD2 : q2 (n+3) = 1+9*D := by
    simpa only [q2, Nat.add_assoc] using hD
  have hE2 : q2 (n+4) = 8+9*E := by
    simpa only [q2, Nat.add_assoc] using hE
  have hF2 : q2 (n+5) = 5+9*F := by
    simpa only [q2, Nat.add_assoc] using hF
  have hcentre2 : q2 (n+6) = 6 := by
    simpa only [q2, Nat.add_assoc] using hcentre
  have hin := neutral_core_mod_eleven n q2 A B D E F
    hs2 hpre2 hmark2 hA2 hB2 hD2 hE2 hF2 hcentre2
  have hhigh0 : q (((2*n+13)+2)+1) = 18 := by
    have h := hs 0 (by omega)
    have ix : 2*n+17-1-0 = ((2*n+13)+2)+1 := by omega
    rw [ix, h0] at h
    exact h.symm
  have hhigh1 : q1 ((2*n+13)+1) = 0 := by
    have h := hs 1 (by omega)
    have ix : 2*n+17-1-1 = ((2*n+13)+1)+1 := by omega
    rw [ix, h1] at h
    exact h.symm
  have hpair0 := odd_outer_pair_mod_eleven q ((2*n+13)+2) 18
    (by omega) h0 hhigh0
  have hpair1 := odd_outer_pair_mod_eleven q1 (2*n+13) 0
    (by omega) h1 hhigh1
  have hw : 2*n+17 = ((2*n+13)+2)+2 := by omega
  have houter : value q (2*n+17)%11 =
      (36+10*value q1 ((2*n+13)+2))%11 := by
    simpa only [← hw, q1] using hpair0
  have hinner : value q1 ((2*n+13)+2)%11 =
      (10*value q2 (2*n+13))%11 := by
    simpa only [q1, q2, Nat.add_assoc, Nat.mul_zero, Nat.zero_add] using hpair1
  have hcombine := linear_mod_eleven_congr 36 10
    (value q1 ((2*n+13)+2)) (10*value q2 (2*n+13)) hinner
  have hhead : value q (2*n+17)%11 = (3+value q2 (2*n+13))%11 :=
    houter.trans (hcombine.trans
      (prefix_eighteen_zero_identity (value q2 (2*n+13))))
  have htail : (3+value q2 (2*n+13))%11 =
      (3+(if n%2 = 0 then coreResidue A B D E F
        else 18+10*coreResidue A B D E F))%11 := by
    simpa only [Nat.one_mul] using
      linear_mod_eleven_congr 3 1 (value q2 (2*n+13))
        (if n%2 = 0 then coreResidue A B D E F
          else 18+10*coreResidue A B D E F) hin
  have hwhole := hhead.trans htail
  by_cases hn : n%2 = 0
  · simp only [if_pos hn] at hwhole ⊢
    calc
      value q (2*n+17)%11 = (3+coreResidue A B D E F)%11 := hwhole
      _ = (10+4*(A+D+F)+7*(B+E))%11 := by
        congr 1
        dsimp only [coreResidue]
        omega
  · simp only [if_neg hn] at hwhole ⊢
    exact hwhole.trans (odd_core_reduction A B D E F)

#check complete_regular_core_mod_eleven

private theorem even_mask_totals (P Q : Nat)
    (hP : P ≤ 3) (hQ : Q ≤ 2)
    (h : (10+4*P+7*Q)%11 = 0) : P = 3 ∧ Q = 0 := by
  have h8 : (8*(10+4*P+7*Q))%11 = 0 := by
    rw [Nat.mul_mod, h]
  have he : 8*(10+4*P+7*Q) =
      (3+Q-P)+11*(7+3*P+5*Q) := by omega
  rw [he, add_multiple_eleven] at h8
  have hsmall : 3+Q-P < 11 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at h8
  exact ⟨by omega, by omega⟩

#check even_mask_totals

private theorem odd_mask_totals (P Q : Nat)
    (hP : P ≤ 3) (hQ : Q ≤ 2)
    (h : (3+7*P+4*Q)%11 = 0) : P = 0 ∧ Q = 2 := by
  have h8 : (8*(3+7*P+4*Q))%11 = 0 := by
    rw [Nat.mul_mod, h]
  have he : 8*(3+7*P+4*Q) =
      (2+P-Q)+11*(2+5*P+3*Q) := by omega
  rw [he, add_multiple_eleven] at h8
  have hsmall : 2+P-Q < 11 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at h8
  exact ⟨by omega, by omega⟩

#check odd_mask_totals

private theorem even_mask_bits (A B D E F : Nat)
    (hA : A ≤ 1) (hB : B ≤ 1) (hD : D ≤ 1)
    (hE : E ≤ 1) (hF : F ≤ 1)
    (h : (10+4*(A+D+F)+7*(B+E))%11 = 0) :
    A = 1 ∧ B = 0 ∧ D = 1 ∧ E = 0 ∧ F = 1 := by
  obtain ⟨hP, hQ⟩ := even_mask_totals (A+D+F) (B+E) (by omega) (by omega) h
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

#check even_mask_bits

private theorem odd_mask_bits (A B D E F : Nat)
    (hA : A ≤ 1) (hB : B ≤ 1) (hD : D ≤ 1)
    (hE : E ≤ 1) (hF : F ≤ 1)
    (h : (3+7*(A+D+F)+4*(B+E))%11 = 0) :
    A = 0 ∧ B = 1 ∧ D = 0 ∧ E = 1 ∧ F = 0 := by
  obtain ⟨hP, hQ⟩ := odd_mask_totals (A+D+F) (B+E) (by omega) (by omega) h
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

#check odd_mask_bits

/-- The entire regular-six source, not merely its central window, selects
the actual five carry bits once its complete value is zero modulo eleven.
Even j gives mask21; odd j gives mask10 in the order A,B,D,E,F. -/
theorem regular_six_mod_eleven_carry_masks
    (p : Nat → Nat) (L j : Nat) (ha : Admissible L p)
    (hj : 3 ≤ j) (hL : L = 2*j+13)
    (h0 : p 0 = 18) (h1 : p 1 = 0)
    (hpre : ∀ i, 2 ≤ i → i < j → p i = 9)
    (hmark : p j = 14)
    (hA : p (j+1) = 3+9*carry p (j+2))
    (hB : p (j+2) = 4+9*carry p (j+3))
    (hD : p (j+3) = 1+9*carry p (j+4))
    (hE : p (j+4) = 8+9*carry p (j+5))
    (hF : p (j+5) = 5+9*carry p (j+6))
    (hcentre : p (j+6) = 6)
    (hmod : DecimalDigits.value p L%11 = 0) :
    (j%2 = 0 →
      carry p (j+2) = 1 ∧ carry p (j+3) = 0 ∧
      carry p (j+4) = 1 ∧ carry p (j+5) = 0 ∧ carry p (j+6) = 1) ∧
    (j%2 = 1 →
      carry p (j+2) = 0 ∧ carry p (j+3) = 1 ∧
      carry p (j+4) = 0 ∧ carry p (j+5) = 1 ∧ carry p (j+6) = 0) := by
  let n := j-2
  let A := carry p (j+2)
  let B := carry p (j+3)
  let D := carry p (j+4)
  let E := carry p (j+5)
  let F := carry p (j+6)
  have hn : n+2 = j := by dsimp only [n]; omega
  have hw : L = 2*n+17 := by omega
  have hs : ∀ i, i < 2*n+17 → p i = p (2*n+17-1-i) := by
    rw [← hw]
    exact ha.2.2.2.1
  have hpre' : ∀ i, 2 ≤ i → i < n+2 → p i = 9 := by
    intro i hi hlo
    exact hpre i hi (by omega)
  have hmark' : p (n+2) = 14 := by simpa only [hn] using hmark
  have hA' : p (n+3) = 3+9*A := by
    have ix : n+3 = j+1 := by omega
    simpa only [ix, A] using hA
  have hB' : p (n+4) = 4+9*B := by
    have ix : n+4 = j+2 := by omega
    simpa only [ix, B] using hB
  have hD' : p (n+5) = 1+9*D := by
    have ix : n+5 = j+3 := by omega
    simpa only [ix, D] using hD
  have hE' : p (n+6) = 8+9*E := by
    have ix : n+6 = j+4 := by omega
    simpa only [ix, E] using hE
  have hF' : p (n+7) = 5+9*F := by
    have ix : n+7 = j+5 := by omega
    simpa only [ix, F] using hF
  have hcentre' : p (n+8) = 6 := by
    have ix : n+8 = j+6 := by omega
    simpa only [ix] using hcentre
  have hres := complete_regular_core_mod_eleven n p A B D E F
    hs h0 h1 hpre' hmark' hA' hB' hD' hE' hF' hcentre'
  have hz : value p (2*n+17)%11 = 0 := by simpa only [hw] using hmod
  have hpar : n%2 = j%2 := by omega
  have cb := carry_bounded p L ha.2.2.1
  have hAb : A ≤ 1 := cb (j+2) (by omega)
  have hBb : B ≤ 1 := cb (j+3) (by omega)
  have hDb : D ≤ 1 := cb (j+4) (by omega)
  have hEb : E ≤ 1 := cb (j+5) (by omega)
  have hFb : F ≤ 1 := cb (j+6) (by omega)
  constructor
  · intro heven
    have hn0 : n%2 = 0 := hpar.trans heven
    rw [if_pos hn0] at hres
    exact even_mask_bits A B D E F hAb hBb hDb hEb hFb (hres.symm.trans hz)
  · intro hodd
    have hn1 : n%2 ≠ 0 := by omega
    rw [if_neg hn1] at hres
    exact odd_mask_bits A B D E F hAb hBb hDb hEb hFb (hres.symm.trans hz)

#print axioms regular_six_mod_eleven_carry_masks

end P196.Actual196NongrowthAdjacency.ZeroGapRegularSixModEleven
