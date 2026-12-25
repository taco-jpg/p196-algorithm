import P196.Direct196Overflow.AZeroBinaryTailFifteenCenter

/-!
Actual paired-word adapter for the L15 centre constraints.
All rows use their own actualState, with the fixed four-growth width chain.
Every adjacent coefficient map is the same complete nextColumns map.
No ordinary-orbit membership or exclusion away from the centre is asserted.
-/
namespace Direct196Overflow.AZeroBinaryTailFifteenActualCenter
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroBinaryTailTwoColumn
open Direct196Overflow.AZeroBinaryTailFifteenCenter
set_option autoImplicit false
set_option Elab.async false

/-- R/P/L/K/J/I/H/G/F/E/D widths in the retained four-growth history. -/
def rowWidth (n r : Nat) : Nat :=
  if r = 0 then n else
  if r = 1 then n+1 else
  if r ≤ 6 then n+2 else
  if r ≤ 8 then n+3 else n+4

private theorem actual_even_terminal_pair
    (k : Nat) (q Q : Nat → Nat)
    (ha : Admissible (2*k) q) (hA : Admissible (2*k+1) Q)
    (hg : DecimalDigits.carry q (2*k) = 1)
    (hcols : ∀ j, j < 2*k+1 → Q j = nextColumns q (2*k) j) :
    Terminal (actualState (2*k) q k) none ∧
    Terminal (actualState (2*k+1) Q k)
      (terminalCenter (actualState (2*k) q k) none) := by
  have hd0 : 2*k/2 = k := by omega
  have hd1 : (2*k+1)/2 = k := by omega
  have hm0 : (2*k)%2 = 0 := by omega
  have hm1 : (2*k+1)%2 = 1 := by omega
  have ht0 : Terminal (actualState (2*k) q k) none := by
    simpa only [inputCenter,hd0,hm0,if_true] using actual_terminal (2*k) q ha
  have ht1 : Terminal (actualState (2*k+1) Q k) (some (Q k)) := by
    simpa only [inputCenter,hd1,hm1,Nat.one_ne_zero,if_false]
      using actual_terminal (2*k+1) Q hA
  have hword := (actual_output_even_overflow k q hg).trans
    (foldPrefix_congr (2*k+1) (nextColumns q (2*k)) Q
      (by intro j hj; exact (hcols j hj).symm))
  have hc := congrArg (fun w : Word => w.center) hword
  change terminalCenter (actualState (2*k) q (2*k/2)) (inputCenter (2*k) q) =
    inputCenter (2*k+1) Q at hc
  have hcenter : terminalCenter (actualState (2*k) q k) none = some (Q k) := by
    simpa only [inputCenter,hd0,hd1,hm0,hm1,if_true,
      Nat.one_ne_zero,if_false] using hc
  refine ⟨ht0,?_⟩
  rw [hcenter]
  exact ht1

/-- The L15 ports cannot occur at the R row's actual half-word endpoint.
The binary coefficient and every carry/centre are from these same rows. -/
theorem actual_fifteen_R_center_impossible
    (n : Nat) (q : Nat → Nat → Nat)
    (ha : ∀ r, r < 11 → Admissible (rowWidth n r) (q r))
    (hcols : ∀ r, r < 10 → ∀ j, j < rowWidth n (r+1) →
      q (r+1) j = nextColumns (q r) (rowWidth n r) j)
    (hp : FifteenFamily
      (fun r => actualState (rowWidth n r) (q r) (n/2)))
    (hb : q 10 (n/2) = 0 ∨ q 10 (n/2) = 11) : False := by
  let k := n/2
  let s : Nat → State := fun r => actualState (rowWidth n r) (q r) k
  have hs : FifteenFamily s := hp
  have hw0 : rowWidth n 0 = n := rfl
  have hw1 : rowWidth n 1 = n+1 := rfl
  have hw2 : rowWidth n 2 = n+2 := rfl
  have h01 : ∀ j, j < rowWidth n 1 →
      q 1 j = nextColumns (q 0) (rowWidth n 0) j := by
    intro j hj
    simpa only [Nat.reduceAdd] using hcols 0 (by decide) j hj
  have h12 : ∀ j, j < rowWidth n 2 →
      q 2 j = nextColumns (q 1) (rowWidth n 1) j := by
    intro j hj
    simpa only [Nat.reduceAdd] using hcols 1 (by decide) j hj
  by_cases hn : n%2 = 0
  · have hn0 : n = 2*k := by dsimp [k]; omega
    have w0 : rowWidth n 0 = 2*k := hw0.trans hn0
    have w1 : rowWidth n 1 = 2*k+1 := by omega
    have hq0 : Admissible (2*k) (q 0) := by
      simpa only [w0] using ha 0 (by decide)
    have hq1 : Admissible (2*k+1) (q 1) := by
      simpa only [w1] using ha 1 (by decide)
    have hg0 : DecimalDigits.carry (q 0) (2*k) = 1 := by
      have hx := hs.1.1
      change DecimalDigits.carry (q 0) (rowWidth n 0) = 1 at hx
      simpa only [w0] using hx
    have hmap : ∀ j, j < 2*k+1 → q 1 j = nextColumns (q 0) (2*k) j := by
      simpa only [w0,w1] using h01
    have hc := actual_even_terminal_pair k (q 0) (q 1) hq0 hq1 hg0 hmap
    have s0 : s 0 = actualState (2*k) (q 0) k := by
      change actualState (rowWidth n 0) (q 0) k = _
      rw [w0]
    have s1 : s 1 = actualState (2*k+1) (q 1) k := by
      change actualState (rowWidth n 1) (q 1) k = _
      rw [w1]
    exact fifteen_even_R_terminal_impossible s hs
      (by simpa only [s0] using hc.1)
      (by simpa only [s0,s1] using hc.2)
  · have hn1 : n = 2*k+1 := by dsimp [k]; omega
    let t : Nat → State := fun r => actualState (rowWidth n r) (q r) (k+1)
    let a : Nat → Nat := fun r => q r k
    have ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r) := by
      intro r hr hr10
      have hw : n+1 ≤ rowWidth n r := by
        unfold rowWidth
        split
        · omega
        · split
          · omega
          · split
            · omega
            · split <;> omega
      change Transition (actualState (rowWidth n r) (q r) k)
        (q r k) (actualState (rowWidth n r) (q r) (k+1))
      exact actual_transition (rowWidth n r) (q r) (ha r (by omega)) k (by omega)
    have he : ∀ r, 1 ≤ r → r < 10 →
        emit (s r) (a r) (t r).high = a (r+1) := by
      intro r hr hr10
      have hw : n+1 ≤ rowWidth n r := by
        unfold rowWidth
        split
        · omega
        · split
          · omega
          · split
            · omega
            · split <;> omega
      have hwNext : n ≤ rowWidth n (r+1) := by
        unfold rowWidth
        split
        · omega
        · split
          · omega
          · split
            · omega
            · split <;> omega
      have hemit := actual_emit (rowWidth n r) (q r) (ha r (by omega)) k (by omega)
      have hmap := hcols r hr10 k (by omega)
      exact hemit.trans hmap.symm
    have w1 : rowWidth n 1 = 2*(k+1) := by omega
    have w2 : rowWidth n 2 = 2*(k+1)+1 := by omega
    have hq1 : Admissible (2*(k+1)) (q 1) := by
      simpa only [w1] using ha 1 (by decide)
    have hq2 : Admissible (2*(k+1)+1) (q 2) := by
      simpa only [w2] using ha 2 (by decide)
    have hg1 : DecimalDigits.carry (q 1) (2*(k+1)) = 1 := by
      have hx := hs.2.1.1
      change DecimalDigits.carry (q 1) (rowWidth n 1) = 1 at hx
      simpa only [w1] using hx
    have hmap : ∀ j, j < 2*(k+1)+1 →
        q 2 j = nextColumns (q 1) (2*(k+1)) j := by
      simpa only [w1,w2] using h12
    have hc := actual_even_terminal_pair (k+1) (q 1) (q 2) hq1 hq2 hg1 hmap
    have t1 : t 1 = actualState (2*(k+1)) (q 1) (k+1) := by
      change actualState (rowWidth n 1) (q 1) (k+1) = _
      rw [w1]
    have t2 : t 2 = actualState (2*(k+1)+1) (q 2) (k+1) := by
      change actualState (rowWidth n 2) (q 2) (k+1) = _
      rw [w2]
    exact fifteen_even_P_terminal_impossible s t a ht he hs hb
      (by simpa only [t1] using hc.1)
      (by simpa only [t1,t2] using hc.2)

/-- On a consumed actual prefix, the saved family still has an ordinary
R half-column available. This does not assert two available columns. -/
theorem actual_fifteen_before_R_center
    (n j : Nat) (q : Nat → Nat → Nat)
    (ha : ∀ r, r < 11 → Admissible (rowWidth n r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < rowWidth n (r+1) →
      q (r+1) i = nextColumns (q r) (rowWidth n r) i)
    (hj : j ≤ n/2)
    (hp : FifteenFamily
      (fun r => actualState (rowWidth n r) (q r) j))
    (hb : q 10 j = 0 ∨ q 10 j = 11) : j < n/2 := by
  by_cases hlt : j < n/2
  · exact hlt
  · have heq : j = n/2 := by omega
    subst j
    exact False.elim (actual_fifteen_R_center_impossible n q ha hcols hp hb)

#print axioms actual_fifteen_R_center_impossible
#print axioms actual_fifteen_before_R_center
end Direct196Overflow.AZeroBinaryTailFifteenActualCenter
