import P196.Automata.RootLanguages.RootRun.Cyclic

/-! The all-run-length adjacent-ones root classification, using the
existing actual RootStep semantics and both binary-growth bounds. -/
namespace P196.PaperAdjacentOnes

open PaperRootRun

def familyOverflow (r t : Nat) : Bool := decide (t%(r+2)<2)

theorem family_initial (r : Nat) (hr : 1 ≤ r) :
    familyOverflow r 0=true ∧ familyOverflow r 1=true ∧ familyOverflow r 2=false := by
  simp [familyOverflow,Nat.mod_eq_of_lt (by omega : 0 < r+2),
    Nat.mod_eq_of_lt (by omega : 1 < r+2),Nat.mod_eq_of_lt (by omega : 2 < r+2)]

theorem family_zero (r : Nat) (j : Nat) (hj : j < r) : familyOverflow r (j+2)=false := by
  simp only [familyOverflow,Nat.mod_eq_of_lt (by omega : j+2<r+2),decide_eq_false_iff_not]
  omega

theorem family_restart (r : Nat) (hr : 1 ≤ r) :
    familyOverflow r (r+2)=true ∧ familyOverflow r (r+2+1)=true ∧
      familyOverflow r (r+2+2)=false := by
  simp [familyOverflow,Nat.add_mod,Nat.mod_eq_of_lt (by omega : 1 < r+2),
    Nat.mod_eq_of_lt (by omega : 2 < r+2)]

theorem root_bound_le {p : Nat} {g : Nat → Bool} {x : Nat → Nat}
    (h : CanonicalRootColumn 10 p g x) (t : Nat) (ht : t ≤ p) : x t ≤ 18 := by
  by_cases hl : t < p
  · exact h.coefficients t hl
  · have he : t=p := by omega
    rw [he,h.closed]
    exact h.coefficients 0 h.positivePeriod

theorem nongrowth_run_lower (b q : Nat) (hb : 2 ≤ b) (x : Nat → Nat)
    (hx : x 0=1)
    (hs : ∀ j, j < q → RootStep b false (x j) (x (j+1))) : 2^q ≤ x q := by
  have hall : ∀ j, j ≤ q → 2^j ≤ x j := by
    intro j
    induction j with
    | zero => intro _; simp [hx]
    | succ j ih =>
      intro hj
      have hp := ih (by omega)
      obtain ⟨_,c,hc,_,he⟩ := nongrowth_description hb (hs j (by omega))
      rw [Nat.pow_succ]
      omega
  exact hall q (by omega)

/-- A closed canonical-root column for (11 0^r)^k must have r=3,
for all positive r and k.  No finite cutoff for either parameter is used. -/
theorem root_family_run_length (r k : Nat) (hr : 1 ≤ r) (hk : 0 < k)
    (x : Nat → Nat) (h : CanonicalRootColumn 10 ((r+2)*k) (familyOverflow r) x) : r=3 := by
  have hm : r+2 ≤ (r+2)*k := by
    have ht := Nat.mul_le_mul_left (r+2) hk
    simpa only [Nat.mul_one] using ht
  obtain ⟨hg0,hg1,hg2⟩ := family_initial r hr
  have h0 : RootStep 10 true (x 0) (x 1) := by
    simpa only [hg0] using h.steps 0 (by omega)
  have h1 : RootStep 10 true (x 1) (x 2) := by
    simpa only [hg1] using h.steps 1 (by omega)
  have h2 : RootStep 10 false (x 2) (x 3) := by
    simpa only [hg2] using h.steps 2 (by omega)
  have hf := two_overflows_then_zero (by decide : 2 ≤ 10)
    (h.coefficients 0 (by omega)) h0 h1 h2
  have hstart : x 0=9 := hf.1
  have hreset : x 2=1 := hf.2.2
  have hend : x (r+2)=9 := by
    by_cases hk1 : k=1
    · subst k
      simpa only [Nat.mul_one,hstart] using h.closed
    · have hk2 : 2 ≤ k := by omega
      have hm2 : 2*(r+2) ≤ (r+2)*k := by
        have ht := Nat.mul_le_mul_left (r+2) hk2
        simpa only [Nat.mul_comm 2 (r+2)] using ht
      obtain ⟨ha,hb,hc⟩ := family_restart r hr
      have hsa : RootStep 10 true (x (r+2)) (x (r+2+1)) := by
        simpa only [ha] using h.steps (r+2) (by omega)
      have hsb : RootStep 10 true (x (r+2+1)) (x (r+2+2)) := by
        simpa only [hb,Nat.add_assoc] using h.steps (r+2+1) (by omega)
      have hsc : RootStep 10 false (x (r+2+2)) (x (r+2+3)) := by
        simpa only [hc,Nat.add_assoc] using h.steps (r+2+2) (by omega)
      exact (two_overflows_then_zero (by decide : 2 ≤ 10)
        (h.coefficients (r+2) (by omega)) hsa hsb hsc).1
  have hz : ∀ j, j < r → RootStep 10 false (x (j+2)) (x (j+3)) := by
    intro j hj
    simpa only [family_zero r j hj,Nat.add_assoc] using h.steps (j+2) (by omega)
  have hu := nongrowth_run_bound 10 r (by decide) (fun j => x (j+2)) hreset
    (by intro j hj; simpa only [Nat.add_assoc,Nat.add_comm 1 2] using hz j hj)
  have hl := nongrowth_run_lower 10 r (by decide) (fun j => x (j+2)) hreset
    (by intro j hj; simpa only [Nat.add_assoc,Nat.add_comm 1 2] using hz j hj)
  dsimp only at hu hl
  rw [hend] at hu hl
  have hrmax : r ≤ 3 := by
    by_cases hr4 : 4 ≤ r
    · have hp : 16 ≤ 2^r := Nat.pow_le_pow_right (n:=2) (i:=4) (j:=r) (by decide) hr4
      omega
    · omega
  have hrmin : 3 ≤ r := by
    by_cases hr2 : r ≤ 2
    · have hp : 2^(r+1) ≤ 8 := Nat.pow_le_pow_right (n:=2) (i:=r+1) (j:=3) (by decide) (by omega)
      omega
    · omega
  omega

end P196.PaperAdjacentOnes
