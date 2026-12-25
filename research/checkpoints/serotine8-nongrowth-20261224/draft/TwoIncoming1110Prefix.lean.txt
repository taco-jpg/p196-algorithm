import P196.Agent104P620Witness.ActualPrefix
import P196.Direct196Nongrowth.Original1110Canonical

/-!
# A second actual incoming edge bounds an original1110 prefix

INACTIVE SOURCE DRAFT: strict compilation, official same-object replay,
and the complete imported type/axiom audit are pending.

A two-step output beginning[18,1,1,1] has fifth coefficient at least3.
Only the accepted finite inverse and its complete actual-word projection
are consumed. The two successive words and widths in the general theorem
are computed from the same original admissible word.

The literal911009 is an actual image of807301 and satisfies the complete
original1110 language, but no complete admissible word of any width reaches
its full profile in two actual steps. No actual196 membership is asserted.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem no_overflow_18_1_1_1_0_empty :
    SevenColumn.noOverflowPred [18,1,1,1,0] 0 0 = [] := by
  decide +kernel

private theorem inverse_18_1_1_1_1_singleton :
    SevenColumn.noOverflowPred [18,1,1,1,1] 0 0 =
      [[9,0,10,10,0]] := by
  decide +kernel

/-- One new fixed inverse certificate; the saved parent evaluation is
computational evidence only until this kernel proof is compiled. -/
private theorem inverse_18_1_1_1_2_singleton :
    SevenColumn.noOverflowPred [18,1,1,1,2] 0 0 =
      [[9,0,10,10,0]] := by
  decide +kernel

private theorem inverse_9_0_10_10_0_empty :
    SevenColumn.noOverflowPred [9,0,10,10,0] 0 0 = [] := by
  decide +kernel

/-- The intervening forced prefix itself has no complete actual preimage.
The overflow branch is excluded by its actual first two coefficients. -/
private theorem actual_image_not_prefix_9_0_10_10_0
    (p : Nat → Nat) (U : Nat)
    (hp : Admissible U p) (hwidth : 5 ≤ nextWidth p U) :
    ¬ (nextColumns p U 0 = 9 ∧
       nextColumns p U 1 = 0 ∧
       nextColumns p U 2 = 10 ∧
       nextColumns p U 3 = 10 ∧
       nextColumns p U 4 = 0) := by
  rintro ⟨h0, h1, h2, h3, h4⟩
  have hng : carry p U = 0 := by
    by_cases hz : carry p U = 0
    · exact hz
    · have hbit := carry_bounded p U hp.2.2.1 U (Nat.le_refl U)
      have hg : carry p U = 1 := by omega
      have hw : 5 ≤ U + 1 := by
        simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using hwidth
      have houter := RunAncestry.next_overflow_zero p U hp hg
      have hp0bound := hp.2.2.1 0 hp.1
      have hsourceHead : p 0 = 18 := by
        by_cases hsmall : p 0 ≤ 8
        · have hzero := NormalizationBridge.outer_small_no_overflow
            p U hp hsmall
          omega
        · omega
      have hlastBit := carry_bounded p U hp.2.2.1 (U - 1) (by omega)
      have hemit := RunAncestry.next_overflow_pos p U 1 hp hg
        (by decide) (by omega)
      simp only [Nat.sub_self] at hemit
      rw [hsourceHead] at hemit
      omega
  have hU : 5 ≤ U := by
    simpa only [nextWidth, hng, if_true] using hwidth
  have hactual := SevenColumnProjection.actual_noOverflow
    p U 0 5 hp (by omega) hng
  change SevenColumn.NoOverflow
    [nextColumns p U 0,nextColumns p U 1,nextColumns p U 2,
     nextColumns p U 3,nextColumns p U 4]
    (SevenColumnProjection.segment p 0 5) 0 (carry p U) at hactual
  rw [hng, h0, h1, h2, h3, h4] at hactual
  have hmem := SevenColumn.NoOverflow.mem_noOverflowPred hactual
  rw [inverse_9_0_10_10_0_empty] at hmem
  simp at hmem

/-- Two complete actual additions with final prefix[18,1,1,1] have
fifth coefficient at least3. Both intervening word and width are computed
from the same original admissible source; no independent ports occur. -/
theorem two_actual_edges_18_1_1_1_fifth_ge_three
    (p : Nat → Nat) (U : Nat) (hp : Admissible U p)
    (hwidth : 5 ≤ nextWidth (nextColumns p U) (nextWidth p U)) :
    let q := nextColumns p U
    let L := nextWidth p U
    (nextColumns q L 0 = 18 ∧
     nextColumns q L 1 = 1 ∧
     nextColumns q L 2 = 1 ∧
     nextColumns q L 3 = 1) →
      3 ≤ nextColumns q L 4 := by
  let q : Nat → Nat := nextColumns p U
  let L : Nat := nextWidth p U
  change (nextColumns q L 0 = 18 ∧
    nextColumns q L 1 = 1 ∧ nextColumns q L 2 = 1 ∧
    nextColumns q L 3 = 1) → 3 ≤ nextColumns q L 4
  rintro ⟨h0, h1, h2, h3⟩
  have hq : Admissible L q :=
    NormalizationBridge.admissible_next p U hp
  have hw : 5 ≤ nextWidth q L := hwidth
  have hng : carry q L = 0 := by
    by_cases hz : carry q L = 0
    · exact hz
    · have hbit := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
      have hg : carry q L = 1 := by omega
      have hemit := RunAncestry.next_overflow_zero q L hq hg
      omega
  have hL : 5 ≤ L := by
    simpa only [nextWidth, hng, if_true] using hw
  have hactual := SevenColumnProjection.actual_noOverflow
    q L 0 5 hq (by omega) hng
  change SevenColumn.NoOverflow
    [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,
     nextColumns q L 3,nextColumns q L 4]
    (SevenColumnProjection.segment q 0 5) 0 (carry q L) at hactual
  rw [hng, h0, h1, h2, h3] at hactual
  have hmem := SevenColumn.NoOverflow.mem_noOverflowPred hactual
  by_cases hge : 3 ≤ nextColumns q L 4
  · exact hge
  · exfalso
    have hsmall : nextColumns q L 4 ≤ 2 := by omega
    have hcases : nextColumns q L 4 = 0 ∨
        nextColumns q L 4 = 1 ∨ nextColumns q L 4 = 2 := by omega
    have hsegment : SevenColumnProjection.segment q 0 5 =
        [9,0,10,10,0] := by
      rcases hcases with h4 | h4 | h4
      · rw [h4, no_overflow_18_1_1_1_0_empty] at hmem
        simp at hmem
      · rw [h4, inverse_18_1_1_1_1_singleton] at hmem
        simpa only [List.mem_singleton] using hmem
      · rw [h4, inverse_18_1_1_1_2_singleton] at hmem
        simpa only [List.mem_singleton] using hmem
    change [q 0,q 1,q 2,q 3,q 4] = [9,0,10,10,0] at hsegment
    obtain ⟨hq0, ht1⟩ := List.cons.inj hsegment
    obtain ⟨hq1, ht2⟩ := List.cons.inj ht1
    obtain ⟨hq2, ht3⟩ := List.cons.inj ht2
    obtain ⟨hq3, ht4⟩ := List.cons.inj ht3
    have hq4 := (List.cons.inj ht4).1
    exact actual_image_not_prefix_9_0_10_10_0 p U hp hL
      ⟨hq0, hq1, hq2, hq3, hq4⟩

/-- A literal actual one-edge witness in the complete original1110 language
whose full target profile has no two-edge actual predecessor of any width. -/
theorem original1110_one_edge_but_no_two_edge_witness :
    let m : Nat := 807301
    let n : Nat := 911009
    let e : Nat → Nat := fun i => m / 10 ^ i % 10
    let d : Nat → Nat := fun i => n / 10 ^ i % 10
    let src : Nat → Nat := fun i =>
      if i = 0 ∨ i = 5 then 9 else if i = 2 ∨ i = 3 then 10 else 0
    let r : Nat → Nat := fun i => if i = 0 ∨ i = 5 then 18 else 1
    Canonical m e 6 ∧ Canonical n d 6 ∧
    (∀ i, i < 6 → columnSum e 6 i = src i) ∧
    (∀ i, i < 6 → columnSum d 6 i = r i) ∧
    step m = n ∧ carry src 6 = 0 ∧ nextWidth src 6 = 6 ∧
    (∀ i, i < 6 → nextColumns src 6 i = r i) ∧
    m % 11 = 0 ∧ m % 9 = 1 ∧ m % 3 ≠ 0 ∧
    n % 11 = 0 ∧ n % 9 = 2 ∧ n % 3 ≠ 0 ∧
    (carry r 6 = 1 ∧
      carry (nextColumns r 6) 7 = 1 ∧
      carry (nextColumns (nextColumns r 6) 7) 8 = 1 ∧
      carry (nextColumns (nextColumns (nextColumns r 6) 7) 8) 9 = 0) ∧
    Original1110Grammar r 6 ∧
    (List.range 5).map (orbit n) =
      [n,1811128,10022309,100344310,113787311] ∧
    (∀ t : Fin 4, ¬ Palindrome (orbit n t.val)) ∧
    Palindrome (orbit n 4) ∧
    ¬ (∃ (p : Nat → Nat) (U : Nat),
      Admissible U p ∧
      nextWidth (nextColumns p U) (nextWidth p U) = 6 ∧
      ∀ i, i < 6 →
        nextColumns (nextColumns p U) (nextWidth p U) i = r i) := by
  let m : Nat := 807301
  let n : Nat := 911009
  let e : Nat → Nat := fun i => m / 10 ^ i % 10
  let d : Nat → Nat := fun i => n / 10 ^ i % 10
  let src : Nat → Nat := fun i =>
    if i = 0 ∨ i = 5 then 9 else if i = 2 ∨ i = 3 then 10 else 0
  let r : Nat → Nat := fun i => if i = 0 ∨ i = 5 then 18 else 1
  have hmcan : Canonical m e 6 := by
    refine ⟨by decide, ?_, ?_, ?_⟩
    · intro i _
      have hbound := Nat.mod_lt (m / 10 ^ i) (by decide : 0 < 10)
      dsimp only [e]
      omega
    · dsimp [e, m]
      decide +kernel
    · dsimp [e, m]
      decide +kernel
  have hcan : Canonical n d 6 := by
    refine ⟨by decide, ?_, ?_, ?_⟩
    · intro i _
      have hbound := Nat.mod_lt (n / 10 ^ i) (by decide : 0 < 10)
      dsimp only [d]
      omega
    · dsimp [d, n]
      decide +kernel
    · dsimp [d, n]
      decide +kernel
  have hmrepFin : ∀ i : Fin 6, columnSum e 6 i.val = src i.val := by
    dsimp [e, m, src]
    decide +kernel
  have hmrep : ∀ i, i < 6 → columnSum e 6 i = src i := by
    intro i hi
    exact hmrepFin ⟨i, hi⟩
  have hrepFin : ∀ i : Fin 6, columnSum d 6 i.val = r i.val := by
    dsimp [d, n, r]
    decide +kernel
  have hrep : ∀ i, i < 6 → columnSum d 6 i = r i := by
    intro i hi
    exact hrepFin ⟨i, hi⟩
  have hsourceCarry : carry src 6 = 0 := by
    dsimp [src]
    decide +kernel
  have hsourceWidth : nextWidth src 6 = 6 := by
    simp only [nextWidth, hsourceCarry, if_true]
  have himageFin : ∀ i : Fin 6, nextColumns src 6 i.val = r i.val := by
    dsimp [src, r]
    decide +kernel
  have himage : ∀ i, i < 6 → nextColumns src 6 i = r i := by
    intro i hi
    exact himageFin ⟨i, hi⟩
  have hclock :
      carry r 6 = 1 ∧
      carry (nextColumns r 6) 7 = 1 ∧
      carry (nextColumns (nextColumns r 6) 7) 8 = 1 ∧
      carry (nextColumns (nextColumns (nextColumns r 6) 7) 8) 9 = 0 := by
    have hr : Admissible 6 r :=
      NormalizationBridge.admissible_congr 6 (columnSum d 6) r
        (NormalizationBridge.canonical_admissible n d 6 hcan) hrep
    have hr0 : r 0 = 18 := by decide
    have hr1 : r 1 = 1 := by decide
    have hlastBit := carry_bounded r 6 hr.2.2.1 5 (by decide)
    have hfirst : carry r 6 = 1 := by
      have htop := RunAncestry.carry_top r 6 hr
      rw [hr0] at htop
      omega
    let q : Nat → Nat := nextColumns r 6
    have hq : Admissible 7 q := by
      simpa only [nextWidth, hfirst, Nat.one_ne_zero, if_false] using
        NormalizationBridge.admissible_next r 6 hr
    have hq0 : q 0 = 9 := by
      simpa only [q, hr0] using
        RunAncestry.next_overflow_zero r 6 hr hfirst
    have hlow : carry r 1 = 1 := by
      simpa only [DecimalDigits.carry, hr0, Nat.add_zero] using
        (show (18 : Nat) / 10 = 1 from by decide)
    have hq1 : 10 ≤ q 1 := by
      have hemit := RunAncestry.next_overflow_pos r 6 1 hr hfirst
        (by decide) (by decide)
      change q 1 = (r 1 + carry r 1) % 10 +
        (r 0 + carry r 5) % 10 at hemit
      rw [hr1, hr0, hlow] at hemit
      omega
    have hsecond : carry q 7 = 1 :=
      (nine_high_prefix_forces_overflow q 7 hq (by decide) hq0 hq1).2
    let s : Nat → Nat := nextColumns q 7
    have hs : Admissible 8 s := by
      simpa only [nextWidth, hsecond, Nat.one_ne_zero, if_false] using
        NormalizationBridge.admissible_next q 7 hq
    have hs0 : s 0 = 10 := by
      simpa only [s, hq0] using
        RunAncestry.next_overflow_zero q 7 hq hsecond
    have hthird : carry s 8 = 1 := by
      have hbit := carry_bounded s 8 hs.2.2.1 7 (by decide)
      have htop := RunAncestry.carry_top s 8 hs
      rw [hs0] at htop
      omega
    let u : Nat → Nat := nextColumns s 8
    have hu : Admissible 9 u := by
      simpa only [nextWidth, hthird, Nat.one_ne_zero, if_false] using
        NormalizationBridge.admissible_next s 8 hs
    have hu0 : u 0 = 1 := by
      simpa only [u, hs0] using
        RunAncestry.next_overflow_zero s 8 hs hthird
    have hfourth : carry u 9 = 0 :=
      NormalizationBridge.outer_small_no_overflow u 9 hu (by omega)
    exact ⟨hfirst, hsecond, hthird, hfourth⟩
  have hfinite :
      step m = n ∧ m % 11 = 0 ∧ m % 9 = 1 ∧ m % 3 ≠ 0 ∧
      n % 11 = 0 ∧ n % 9 = 2 ∧ n % 3 ≠ 0 ∧
      (List.range 5).map (orbit n) =
        [n,1811128,10022309,100344310,113787311] ∧
      (∀ t : Fin 4, ¬ Palindrome (orbit n t.val)) ∧
      Palindrome (orbit n 4) := by
    dsimp [m, n]
    decide +kernel
  obtain ⟨hstep, hm11, hm9, hm3, hn11, hn9, hn3, htrace, hfirst, hpal⟩ :=
    hfinite
  have hgrammar : Original1110Grammar r 6 :=
    (canonical_three_overflows_fourth_palindrome_iff_original
      n d r 6 hcan hrep).mp
        ⟨hclock.1, hclock.2.1, hclock.2.2.1, hpal⟩
  have hnonimageTwo :
      ¬ (∃ (p : Nat → Nat) (U : Nat),
        Admissible U p ∧
        nextWidth (nextColumns p U) (nextWidth p U) = 6 ∧
        ∀ i, i < 6 →
          nextColumns (nextColumns p U) (nextWidth p U) i = r i) := by
    rintro ⟨p, U, hp, hwidth, hcolumns⟩
    have hbound :=
      two_actual_edges_18_1_1_1_fifth_ge_three p U hp (by omega) (by
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [r] using hcolumns 0 (by decide)
        · simpa [r] using hcolumns 1 (by decide)
        · simpa [r] using hcolumns 2 (by decide)
        · simpa [r] using hcolumns 3 (by decide))
    have hfifth :
        nextColumns (nextColumns p U) (nextWidth p U) 4 = 1 := by
      simpa [r] using hcolumns 4 (by decide)
    omega
  exact ⟨hmcan, hcan, hmrep, hrep, hstep, hsourceCarry, hsourceWidth,
    himage, hm11, hm9, hm3, hn11, hn9, hn3, hclock, hgrammar,
    htrace, hfirst, hpal, hnonimageTwo⟩

#print axioms Direct196Nongrowth.two_actual_edges_18_1_1_1_fifth_ge_three
#print axioms Direct196Nongrowth.original1110_one_edge_but_no_two_edge_witness

end Direct196Nongrowth
