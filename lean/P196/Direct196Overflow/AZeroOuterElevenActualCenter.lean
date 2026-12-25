import P196.Direct196Overflow.AZeroOuterElevenCenter
import P196.Direct196Overflow.AZeroBinaryTailFifteenActualCenter
import P196.Direct196Overflow.AZeroFullColumns

/-!
Actual paired-word adapter for the outer11 eta1 centre constraints.
The eleven rows have the same four-growth width chain as the L15 adapter.
Every adjacent map is a complete nextColumns identity on these same rows.
The all-column transition API is essential when P is an odd centre.
At an odd R centre, the same H centre emission supplies the next G input.
The original G continuation uses that exact coefficient and actual state.
No occurrence strictly before the R centre is excluded here.
-/
namespace Direct196Overflow.AZeroOuterElevenActualCenter
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroOuterElevenCenter
open Direct196Overflow.AZeroBinaryTailFifteenActualCenter
set_option autoImplicit false
set_option Elab.async false

/-- Project the same centre from the original complete actual output. -/
private theorem actual_center_link
    (L M : Nat) (q Q : Nat → Nat)
    (ha : Admissible L q) (hw : nextWidth q L = M)
    (hcols : ∀ j, j < M → Q j = nextColumns q L j) :
    terminalCenter (actualState L q (L/2)) (inputCenter L q) =
      inputCenter M Q := by
  have ho := actual_output L q ha
  rw [hw] at ho
  have hword := ho.trans (foldPrefix_congr M (nextColumns q L) Q
    (by intro j hj; exact (hcols j hj).symm))
  exact congrArg (fun w : Word => w.center) hword

/-- The saved outer11 eta1 ports cannot occur at the actual R centre.
The same binary D coefficient and complete maps supply every centre join. -/
theorem actual_outer_eleven_R_center_impossible
    (n : Nat) (q : Nat → Nat → Nat)
    (ha : ∀ r, r < 11 → Admissible (rowWidth n r) (q r))
    (hcols : ∀ r, r < 10 → ∀ j, j < rowWidth n (r+1) →
      q (r+1) j = nextColumns (q r) (rowWidth n r) j)
    (hp : OuterFamily
      (fun r => actualState (rowWidth n r) (q r) (n/2)))
    (hb : q 10 (n/2) = 0 ∨ q 10 (n/2) = 11) : False := by
  let k := n/2
  let s : Nat → State := fun r => actualState (rowWidth n r) (q r) k
  let t : Nat → State := fun r => actualState (rowWidth n r) (q r) (k+1)
  let a : Nat → Nat := fun r => q r k
  have hs : OuterFamily s := hp
  have hnpos : 0 < n := (ha 0 (by decide)).1
  have hk : k < n := by dsimp [k]; omega
  have hwge : ∀ r, n ≤ rowWidth n r := by
    intro r
    unfold rowWidth
    split
    · omega
    · split
      · omega
      · split
        · omega
        · split <;> omega
  have ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r) := by
    intro r _hr hr10
    have hw := hwge r
    exact actual_transition_full (rowWidth n r) (q r) (ha r (by omega))
      k (by omega)
  have he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1) := by
    intro r _hr hr10
    have hw := hwge r
    have hwNext := hwge (r+1)
    have hemit := actual_emit_full (rowWidth n r) (q r)
      (ha r (by omega)) k (by omega)
    have hmap := hcols r hr10 k (by omega)
    exact hemit.trans hmap.symm
  have hg0 : DecimalDigits.carry (q 0) (rowWidth n 0) = 1 := hs.1.1
  have hg1 : DecimalDigits.carry (q 1) (rowWidth n 1) = 1 := hs.2.1.1
  have hg2 : DecimalDigits.carry (q 2) (rowWidth n 2) = 0 := hs.2.2.1.1
  have hg3 : DecimalDigits.carry (q 3) (rowWidth n 3) = 0 := hs.2.2.2.1.1
  have hg4 : DecimalDigits.carry (q 4) (rowWidth n 4) = 0 := hs.2.2.2.2.1.1
  have hg5 : DecimalDigits.carry (q 5) (rowWidth n 5) = 0 := hs.2.2.2.2.2.1.1
  have hg6 : DecimalDigits.carry (q 6) (rowWidth n 6) = 1 := hs.2.2.2.2.2.2.1.1
  have wn0 : nextWidth (q 0) (rowWidth n 0) = rowWidth n 1 := by
    simpa only [nextWidth,hg0,Nat.one_ne_zero,if_false] using
      (show rowWidth n 0 + 1 = rowWidth n 1 from rfl)
  have wn1 : nextWidth (q 1) (rowWidth n 1) = rowWidth n 2 := by
    simpa only [nextWidth,hg1,Nat.one_ne_zero,if_false] using
      (show rowWidth n 1 + 1 = rowWidth n 2 from rfl)
  have wn2 : nextWidth (q 2) (rowWidth n 2) = rowWidth n 3 := by
    simpa only [nextWidth,hg2,if_true] using
      (show rowWidth n 2 = rowWidth n 3 from rfl)
  have wn3 : nextWidth (q 3) (rowWidth n 3) = rowWidth n 4 := by
    simpa only [nextWidth,hg3,if_true] using
      (show rowWidth n 3 = rowWidth n 4 from rfl)
  have wn4 : nextWidth (q 4) (rowWidth n 4) = rowWidth n 5 := by
    simpa only [nextWidth,hg4,if_true] using
      (show rowWidth n 4 = rowWidth n 5 from rfl)
  have wn5 : nextWidth (q 5) (rowWidth n 5) = rowWidth n 6 := by
    simpa only [nextWidth,hg5,if_true] using
      (show rowWidth n 5 = rowWidth n 6 from rfl)
  have c0 := actual_center_link (rowWidth n 0) (rowWidth n 1)
    (q 0) (q 1) (ha 0 (by decide)) wn0 (hcols 0 (by decide))
  have c1 := actual_center_link (rowWidth n 1) (rowWidth n 2)
    (q 1) (q 2) (ha 1 (by decide)) wn1 (hcols 1 (by decide))
  have c2 := actual_center_link (rowWidth n 2) (rowWidth n 3)
    (q 2) (q 3) (ha 2 (by decide)) wn2 (hcols 2 (by decide))
  have c3 := actual_center_link (rowWidth n 3) (rowWidth n 4)
    (q 3) (q 4) (ha 3 (by decide)) wn3 (hcols 3 (by decide))
  have c4 := actual_center_link (rowWidth n 4) (rowWidth n 5)
    (q 4) (q 5) (ha 4 (by decide)) wn4 (hcols 4 (by decide))
  have c5 := actual_center_link (rowWidth n 5) (rowWidth n 6)
    (q 5) (q 6) (ha 5 (by decide)) wn5 (hcols 5 (by decide))
  by_cases hn : n%2 = 0
  · have hn0 : n = 2*k := by dsimp [k]; omega
    have w0 : rowWidth n 0 = 2*k := hn0
    have w1 : rowWidth n 1 = 2*k+1 := by
      change n+1 = 2*k+1
      omega
    have hd0 : (2*k)/2 = k := by omega
    have hd1 : (2*k+1)/2 = k := by omega
    have hm0 : (2*k)%2 = 0 := by omega
    have hm1 : (2*k+1)%2 = 1 := by omega
    have hR : Terminal (s 0) none := by
      simpa only [s,w0,inputCenter,hd0,hm0,if_true]
        using actual_terminal (rowWidth n 0) (q 0) (ha 0 (by decide))
    have hRP : terminalCenter (s 0) none = some (a 1) := by
      simpa only [s,a,w0,w1,inputCenter,hd0,hd1,hm0,hm1,if_true,
        Nat.one_ne_zero,if_false] using c0
    exact outer_eleven_even_R_terminal_impossible s t a ht he hs hb hR hRP
  · have hn1 : n = 2*k+1 := by dsimp [k]; omega
    have w1 : rowWidth n 1 = 2*(k+1) := by
      change n+1 = 2*(k+1)
      omega
    have w2 : rowWidth n 2 = 2*(k+1)+1 := by
      change n+2 = 2*(k+1)+1
      omega
    have w3 : rowWidth n 3 = 2*(k+1)+1 := w2
    have w4 : rowWidth n 4 = 2*(k+1)+1 := w2
    have w5 : rowWidth n 5 = 2*(k+1)+1 := w2
    have w6 : rowWidth n 6 = 2*(k+1)+1 := w2
    have w7 : rowWidth n 7 = 2*(k+1)+2 := by
      change n+3 = 2*(k+1)+2
      omega
    have heven : (2*(k+1))%2 = 0 := by omega
    have hhalf1 : rowWidth n 1 / 2 = k+1 := by rw [w1]; omega
    have hhalf2 : rowWidth n 2 / 2 = k+1 := by rw [w2]; omega
    have hhalf3 : rowWidth n 3 / 2 = k+1 := by rw [w3]; omega
    have hhalf4 : rowWidth n 4 / 2 = k+1 := by rw [w4]; omega
    have hhalf5 : rowWidth n 5 / 2 = k+1 := by rw [w5]; omega
    have hhalf6 : rowWidth n 6 / 2 = k+1 := by rw [w6]; omega
    have hcP : inputCenter (rowWidth n 1) (q 1) = none := by
      simp only [inputCenter,w1,heven,if_true]
    have hP : Terminal (t 1) none := by
      simpa only [t,hhalf1,hcP]
        using actual_terminal (rowWidth n 1) (q 1) (ha 1 (by decide))
    have joinL : terminalCenter (t 1) none =
        inputCenter (rowWidth n 2) (q 2) := by
      simpa only [t,hhalf1,hcP] using c1
    have joinK : terminalCenter (t 2) (terminalCenter (t 1) none) =
        inputCenter (rowWidth n 3) (q 3) := by
      rw [joinL]
      simpa only [t,hhalf2] using c2
    have joinJ : terminalCenter (t 3)
        (terminalCenter (t 2) (terminalCenter (t 1) none)) =
        inputCenter (rowWidth n 4) (q 4) := by
      rw [joinK]
      simpa only [t,hhalf3] using c3
    have joinI : terminalCenter (t 4) (terminalCenter (t 3)
        (terminalCenter (t 2) (terminalCenter (t 1) none))) =
        inputCenter (rowWidth n 5) (q 5) := by
      rw [joinJ]
      simpa only [t,hhalf4] using c4
    have joinH : terminalCenter (t 5) (terminalCenter (t 4)
        (terminalCenter (t 3) (terminalCenter (t 2) (terminalCenter (t 1) none)))) =
        inputCenter (rowWidth n 6) (q 6) := by
      rw [joinI]
      simpa only [t,hhalf5] using c5
    have hL : Terminal (t 2) (terminalCenter (t 1) none) := by
      rw [joinL]
      simpa only [t,hhalf2]
        using actual_terminal (rowWidth n 2) (q 2) (ha 2 (by decide))
    have hK : Terminal (t 3)
        (terminalCenter (t 2) (terminalCenter (t 1) none)) := by
      rw [joinK]
      simpa only [t,hhalf3]
        using actual_terminal (rowWidth n 3) (q 3) (ha 3 (by decide))
    have hJ : Terminal (t 4) (terminalCenter (t 3)
        (terminalCenter (t 2) (terminalCenter (t 1) none))) := by
      rw [joinJ]
      simpa only [t,hhalf4]
        using actual_terminal (rowWidth n 4) (q 4) (ha 4 (by decide))
    have hI : Terminal (t 5) (terminalCenter (t 4) (terminalCenter (t 3)
        (terminalCenter (t 2) (terminalCenter (t 1) none)))) := by
      rw [joinI]
      simpa only [t,hhalf5]
        using actual_terminal (rowWidth n 5) (q 5) (ha 5 (by decide))
    have hH : Terminal (t 6) (terminalCenter (t 5) (terminalCenter (t 4)
        (terminalCenter (t 3) (terminalCenter (t 2) (terminalCenter (t 1) none))))) := by
      rw [joinH]
      simpa only [t,hhalf6]
        using actual_terminal (rowWidth n 6) (q 6) (ha 6 (by decide))
    have hG : Transition (t 7) (q 7 (k+1))
        (actualState (rowWidth n 7) (q 7) (k+2)) := by
      exact actual_transition_full (rowWidth n 7) (q 7) (ha 7 (by decide))
        (k+1) (by rw [w7]; omega)
    have hodd6 : (rowWidth n 6)%2 = 1 := by rw [w6]; omega
    have hcenter6 : inputCenter (rowWidth n 6) (q 6) =
        some (q 6 (k+1)) := by
      simp only [inputCenter,hodd6,Nat.one_ne_zero,if_false,hhalf6]
    have htg6 : (t 6).overflow = 1 := hg6
    have hvalue : (q 6 (k+1)+(t 6).low)%10+(t 6).delay.toNat =
        q 7 (k+1) := by
      have hemit := actual_emit_full (rowWidth n 6) (q 6) (ha 6 (by decide))
        (k+1) (by rw [w6]; omega)
      have hmap := hcols 6 (by decide) (k+1) (by rw [w7]; omega)
      have hsame := hemit.trans hmap.symm
      change emit (t 6) (q 6 (k+1))
        (actualState (rowWidth n 6) (q 6) ((k+1)+1)).high = q 7 (k+1) at hsame
      simpa only [emit,htg6,Nat.one_ne_zero,if_false] using hsame
    have hHG : terminalExtra (t 6) (terminalCenter (t 5) (terminalCenter (t 4)
        (terminalCenter (t 3) (terminalCenter (t 2) (terminalCenter (t 1) none))))) =
        some (q 7 (k+1)) := by
      rw [joinH,hcenter6]
      simpa only [terminalExtra,htg6,Nat.one_ne_zero,if_false,Option.map_some]
        using congrArg some hvalue
    exact outer_eleven_even_P_terminal_impossible s t a ht he hs hb hP hL hK hJ hI
      hH (q 7 (k+1)) (actualState (rowWidth n 7) (q 7) (k+2)) hG hHG

/-- A consumed prefix with these actual ports ends strictly before R's
centre. This supplies one ordinary R half-column, not two. -/
theorem actual_outer_eleven_before_R_center
    (n j : Nat) (q : Nat → Nat → Nat)
    (ha : ∀ r, r < 11 → Admissible (rowWidth n r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < rowWidth n (r+1) →
      q (r+1) i = nextColumns (q r) (rowWidth n r) i)
    (hj : j ≤ n/2)
    (hp : OuterFamily
      (fun r => actualState (rowWidth n r) (q r) j))
    (hb : q 10 j = 0 ∨ q 10 j = 11) : j < n/2 := by
  by_cases hlt : j < n/2
  · exact hlt
  · have heq : j = n/2 := by omega
    subst j
    exact False.elim (actual_outer_eleven_R_center_impossible n q ha hcols hp hb)

#print axioms actual_outer_eleven_R_center_impossible
#print axioms actual_outer_eleven_before_R_center
end Direct196Overflow.AZeroOuterElevenActualCenter
