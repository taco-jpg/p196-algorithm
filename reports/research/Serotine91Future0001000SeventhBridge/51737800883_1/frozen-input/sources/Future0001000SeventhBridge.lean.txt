import P196.Direct196Nongrowth.FutureSixLowSeventh
import P196.Direct196Nongrowth.FocusedIncomingSeventhTerminalBounds

/-!
The original 0001000 clock is read from one current column word.
The final no-growth step and the actual palindrome supply the low seventh
prefix required by FutureSixLowSeventh.  The initial canonical digits are
preserved literally in the constructed family.  No inverse enumeration,
additional future clock, age bound, or first-hit assumption is introduced.
-/
namespace P196.Direct196Nongrowth.Future0001000SeventhBridge
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

abbrev Clock0001000 (q : Nat → Nat) (L : Nat) : Prop :=
  carry q L = 0 ∧
  carry (nextColumns q L) L = 0 ∧
  carry (nextColumns (nextColumns q L) L) L = 0 ∧
  carry (nextColumns (nextColumns (nextColumns q L) L) L) L = 1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns q L) L) L) L)
    (L + 1) = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns
    (nextColumns q L) L) L) L) (L + 1)) (L + 1) = 0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns
    (nextColumns (nextColumns q L) L) L) L) (L + 1)) (L + 1))
    (L + 1) = 0

private theorem iter_width_ge (q : Nat → Nat) (L i : Nat) :
    L ≤ (iterPairs q L i).1 := by
  induction i with
  | zero => exact Nat.le_refl L
  | succ i ih =>
      change L ≤ nextWidth (iterPairs q L i).2 (iterPairs q L i).1
      unfold nextWidth
      split <;> omega

/-- The same numeric construction works for every retained prefix length. -/
private theorem numeric_clock_family
    (n t k : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : k ≤ L)
    (hclock : Clock0001000 (columnSum d L) L)
    (hpal : Palindrome (orbit n (t + 7))) :
    ∃ D : Nat → Nat → Nat, ∃ W : Nat → Nat,
      D 0 = d ∧ W 0 = L ∧
      (∀ i : Nat, i ≤ 6 → Canonical (orbit n (t + i)) (D i) (W i)) ∧
      (∀ i : Nat, i ≤ 6 → k ≤ W i) ∧
      (∀ i : Nat, i < k → columnSum (D 6) (W 6) i ≤ 9) := by
  classical
  have hex : ∀ i : Nat, ∃ e : Nat → Nat,
      Canonical (orbit n (t + i)) e (iterPairs (columnSum d L) L i).1 ∧
      (∀ j : Nat, j < (iterPairs (columnSum d L) L i).1 →
        columnSum e (iterPairs (columnSum d L) L i).1 j =
          (iterPairs (columnSum d L) L i).2 j) := by
    intro i
    obtain ⟨e,he,hr⟩ := iterPairs_representation
      (orbit n t) d (columnSum d L) L i hd (fun _ _ => rfl)
    refine ⟨e,?_,hr⟩
    simpa only [LychrelCertificates.orbit_add] using he
  let E : Nat → Nat → Nat := fun i => Classical.choose (hex i)
  have hE : ∀ i : Nat,
      Canonical (orbit n (t + i)) (E i) (iterPairs (columnSum d L) L i).1 ∧
      (∀ j : Nat, j < (iterPairs (columnSum d L) L i).1 →
        columnSum (E i) (iterPairs (columnSum d L) L i).1 j =
          (iterPairs (columnSum d L) L i).2 j) :=
    fun i => Classical.choose_spec (hex i)
  let D : Nat → Nat → Nat := fun i => if i = 0 then d else E i
  let W : Nat → Nat := fun i => (iterPairs (columnSum d L) L i).1
  have hc : ∀ i : Nat, i ≤ 6 →
      Canonical (orbit n (t + i)) (D i) (W i) := by
    intro i _hi
    by_cases hi0 : i = 0
    · subst i
      simpa only [D,W,iterPairs,if_pos rfl,Nat.add_zero] using hd
    · simpa only [D,W,if_neg hi0] using (hE i).1
  have hr : ∀ i j : Nat, j < W i →
      columnSum (D i) (W i) j = (iterPairs (columnSum d L) L i).2 j := by
    intro i j hj
    by_cases hi0 : i = 0
    · subst i
      rfl
    · simpa only [D,W,if_neg hi0] using (hE i).2 j hj
  have hw : ∀ i : Nat, i ≤ 6 → k ≤ W i := by
    intro i _hi
    exact Nat.le_trans hL (iter_width_ge (columnSum d L) L i)
  rcases hclock with ⟨hcU,hcT,hcR,hg,h0,h1,h2⟩
  have hlast :
      carry (iterPairs (columnSum d L) L 6).2
        (iterPairs (columnSum d L) L 6).1 = 0 := by
    simpa only [iterPairs,nextWidth,hcU,hcT,hcR,hg,h0,h1,
      Nat.one_ne_zero,if_true,if_false] using h2
  have hcarry : carry (columnSum (D 6) (W 6)) (W 6) = 0 :=
    (carry_congr_upto (columnSum (D 6) (W 6))
      (iterPairs (columnSum d L) L 6).2 (W 6) (hr 6)
      (W 6) (Nat.le_refl (W 6))).trans hlast
  have hc6 := hc 6 (by decide)
  have hstep : step (value (D 6) (W 6)) = orbit n (t + 7) := by
    rw [hc6.2.2.2]
    change orbit n ((t + 6) + 1) = orbit n (t + 7)
    exact congrArg (orbit n) (by omega)
  have hpal6 : Palindrome (step (value (D 6) (W 6))) := by
    rw [hstep]
    exact hpal
  have hsmall := (step_palindrome_iff_no_overflow (D 6) (W 6)
    hc6.1 hc6.2.1 hc6.2.2.1 hcarry).mp hpal6
  refine ⟨D,W,?_,rfl,hc,hw,?_⟩
  · simp only [D,if_pos rfl]
  · intro i hi
    exact hsmall i (by have := hw 6 (by decide); omega)

/-- One actual family realizes the original clock and the row before the palindrome. -/
theorem numeric_0001000_family
    (n t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 7 ≤ L)
    (hclock : Clock0001000 (columnSum d L) L)
    (hpal : Palindrome (orbit n (t + 7))) :
    ∃ D : Nat → Nat → Nat, ∃ W : Nat → Nat,
      D 0 = d ∧ W 0 = L ∧
      (∀ i : Nat, i ≤ 6 → Canonical (orbit n (t + i)) (D i) (W i)) ∧
      (∀ i : Nat, i ≤ 6 → 7 ≤ W i) ∧
      (∀ i : Nat, i < 7 → columnSum (D 6) (W 6) i ≤ 9) :=
  numeric_clock_family n t 7 d L hd hL hclock hpal

/-- The original clock also supplies the eighth-coordinate low-prefix interface. -/
theorem numeric_0001000_family_eight
    (n t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 8 ≤ L)
    (hclock : Clock0001000 (columnSum d L) L)
    (hpal : Palindrome (orbit n (t + 7))) :
    ∃ D : Nat → Nat → Nat, ∃ W : Nat → Nat,
      D 0 = d ∧ W 0 = L ∧
      (∀ i : Nat, i ≤ 6 → Canonical (orbit n (t + i)) (D i) (W i)) ∧
      (∀ i : Nat, i ≤ 6 → 8 ≤ W i) ∧
      (∀ i : Nat, i < 8 → columnSum (D 6) (W 6) i ≤ 9) :=
  numeric_clock_family n t 8 d L hd hL hclock hpal

/-- The unrestricted six-step checker applies to the very same current digits. -/
theorem numeric_0001000_future_seventh_allowed
    (n t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 7 ≤ L)
    (hclock : Clock0001000 (columnSum d L) L)
    (hpal : Palindrome (orbit n (t + 7)))
    (p allowed : List Nat)
    (hcase : (p,allowed) ∈ FutureSixLowSeventh.futureCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    columnSum d L 6 ∈ allowed := by
  obtain ⟨D,W,hD,hW,hc,hw,hlow⟩ :=
    numeric_0001000_family n t d L hd hL hclock hpal
  have hp : wordPrefix (columnSum (D 0) (W 0)) 6 = p := by
    simpa only [hD,hW] using hcurrent
  have hallowed := FutureSixLowSeventh.numeric_future_seventh_allowed
    n t p allowed hcase D W hc hw hp hlow
  simpa only [hD,hW] using hallowed

private theorem width_seven_of_end_conflict
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical n d L) (hL : 6 ≤ L) (p : List Nat)
    (hp : wordPrefix (columnSum d L) 6 = p)
    (hne : p[0]! ≠ p[5]!) : 7 ≤ L := by
  by_cases hwide : 7 ≤ L
  · exact hwide
  · have hfirst := congrArg (fun w : List Nat => w[0]!) hp
    have hlast := congrArg (fun w : List Nat => w[5]!) hp
    change columnSum d L 0 = p[0]! at hfirst
    change columnSum d L 5 = p[5]! at hlast
    have ha := NormalizationBridge.canonical_admissible n d L hd
    have hs := ha.2.2.2.1 0 (by omega)
    have hi : L - 1 - 0 = 5 := by omega
    rw [hi] at hs
    exact False.elim (hne (hfirst.symm.trans (hs.trans hlast)))

/-- The incoming and future requirements on the current seventh coefficient are disjoint. -/
theorem actual196_0001000_no_eleven_seven
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hclock : Clock0001000 (columnSum d L) L)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hcurrent : wordPrefix (columnSum d L) 6 = [1,7,15,11,4,7]) : False := by
  have hwide := width_seven_of_end_conflict
    (orbit 196 t) d L hd hL [1,7,15,11,4,7] hcurrent (by decide)
  have hin := FocusedIncomingSeventhTerminalBounds.actual196_eleven_bounds
    t d L hd hL [1,7,15,11,4,7] [10,6,9,2,2,5] [9,16,11,9,11,12]
    [[18,16,13,5,15,6],[18,16,13,5,15,15]] (by decide) hcurrent
  have hbound : 6 ≤ columnSum d L 6 ∧ columnSum d L 6 ≤ 15 := by
    simpa [FocusedIncomingSeventhTerminalBounds.SeventhBounds] using hin
  have hout := numeric_0001000_future_seventh_allowed
    196 t d L hd hwide hclock hpal [1,7,15,11,4,7] [0,1] (by decide) hcurrent
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hout
  omega

/-- The other narrowed current prefix has its seventh coefficient exactly three. -/
theorem actual196_0001000_ten_eight_seventh
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hclock : Clock0001000 (columnSum d L) L)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hcurrent : wordPrefix (columnSum d L) 6 = [1,7,15,10,9,8]) :
    columnSum d L 6 = 3 := by
  have hwide := width_seven_of_end_conflict
    (orbit 196 t) d L hd hL [1,7,15,10,9,8] hcurrent (by decide)
  have hin := FocusedIncomingSeventhTerminalBounds.actual196_ten_bounds
    t d L hd hL [1,7,15,10,9,8] [10,6,9,1,17,9]
    [[9,16,11,9,7,2],[9,16,11,9,7,11]] (by decide) hcurrent
  have hbound : columnSum d L 6 ≤ 3 := by
    simpa [FocusedIncomingSeventhTerminalBounds.SeventhBounds] using hin
  have hout := numeric_0001000_future_seventh_allowed
    196 t d L hd hwide hclock hpal [1,7,15,10,9,8]
    [3,4,5,6,7,8,9,14,15,16,17,18] (by decide) hcurrent
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hout
  omega

#print axioms numeric_0001000_family
#print axioms numeric_0001000_future_seventh_allowed
#print axioms actual196_0001000_no_eleven_seven
#print axioms actual196_0001000_ten_eight_seventh
#print axioms numeric_0001000_family_eight
end P196.Direct196Nongrowth.Future0001000SeventhBridge
