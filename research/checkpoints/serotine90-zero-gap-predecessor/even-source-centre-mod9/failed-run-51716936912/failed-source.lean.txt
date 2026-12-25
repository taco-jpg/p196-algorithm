import P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenSourceCentre

/-!
The complete even source profile has residue six modulo nine, for every
permitted strip length. The physical consumer preserves the SAME first-exit
witness and all inherited clauses, then excludes its even source-centre
width under explicit complete-value nondivisibility by three.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapEvenSourceCentreModNine

open DecimalDigits FoldedDecimal
open ZeroGapMarkerState21NineStrip (State21Ports)
open ZeroGapMarkerState21SourceExitLift (SourceExitSupport)
open ZeroGapMarkerState21EvenSourceCentre (EvenSourceCentreProfile)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem mod9_ten_pow (n : Nat) :
    10 ^ n % 9 = 1 := by
  have h := congrArg (fun x => x % 9) (AstraModular.ten_pow_mod99 n)
  change (10 ^ n % 99) % 9 =
    (if n % 2 = 0 then 1 else 10) % 9 at h
  rw [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 99)] at h
  by_cases hn : n % 2 = 0 <;> simpa [hn] using h

private theorem mod9_value_wordSum (q : Nat → Nat) (L : Nat) :
    DecimalDigits.value q L % 9 = DecimalMass.wordSum q L % 9 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [DecimalDigits.value, DecimalMass.wordSum, Nat.add_mod,
      Nat.mul_mod, mod9_ten_pow, Nat.mul_one, Nat.mod_mod, ih]

private theorem mod9_even_wordSum (q : Nat → Nat) (n : Nat)
    (hs : ∀ i, i < 2*n → q i = q (2*n-1-i)) :
    DecimalMass.wordSum q (2*n) = 2 * DecimalMass.wordSum q n := by
  have htail :
      DecimalMass.wordSum (fun i => q (n+i)) n = DecimalMass.wordSum q n := by
    calc
      DecimalMass.wordSum (fun i => q (n+i)) n =
          DecimalMass.wordSum (DecimalDigits.reflected q n) n := by
        apply DecimalMass.wordSum_congr
        intro i hi
        have hni : n+i < 2*n := by omega
        have hrev : 2*n-1-(n+i) = n-1-i := by omega
        simpa only [DecimalDigits.reflected, hrev] using hs (n+i) hni
      _ = DecimalMass.wordSum q n := DecimalMass.wordSum_reflected q n
  have hsplit := DecimalUnboundedMass.wordSum_split q n n
  have hnn : n+n = 2*n := by omega
  rw [hnn, htail] at hsplit
  omega

private theorem mod9_prefix_wordSum (q : Nat → Nat) (j : Nat)
    (hj : 4 ≤ j)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9) :
    DecimalMass.wordSum q j = 9*j+1 := by
  have hall : ∀ k, 4 ≤ k → k ≤ j →
      DecimalMass.wordSum q k = 9*k+1 := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk hkj
      by_cases hk3 : k = 3
      · subst k
        simp [DecimalMass.wordSum, h0, h1, h2, h3]
      · have hk4 : 4 ≤ k := by omega
        have hprev := ih hk4 (by omega)
        have hq := hpre k hk4 (by omega)
        change DecimalMass.wordSum q k + q k = 9*(k+1)+1
        rw [hprev, hq] <;> omega
  exact hall j hj (Nat.le_refl j)

private theorem mod9_alternating_wordSum (k : Nat) :
    DecimalMass.wordSum (fun i => if i % 2 = 0 then 4 else 5) (2*k) = 9*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hi0 : (if (2*k) % 2 = 0 then 4 else 5) = 4 := by
      have h : (2*k) % 2 = 0 := by omega
      simp [h]
    have hi1 : (if (2*k+1) % 2 = 0 then 4 else 5) = 5 := by
      have h : (2*k+1) % 2 ≠ 0 := by omega
      simp [h]
    have hlen : 2*(k+1) = 2*k+1+1 := by omega
    rw [hlen]
    change DecimalMass.wordSum (fun i => if i % 2 = 0 then 4 else 5) (2*k) +
        (if (2*k) % 2 = 0 then 4 else 5) +
        (if (2*k+1) % 2 = 0 then 4 else 5) = 9*(k+1)
    rw [ih, hi0, hi1] <;> omega

/-- The complete even source profile has residue six modulo nine. -/
theorem even_source_centre_value_mod_nine
    (q : Nat → Nat) (L j v : Nat)
    (hj0 : 6 ≤ j) (hv0 : j+2 ≤ v) (hL : L = 2*v+2)
    (hs : ∀ i, i < L → q i = q (L-1-i))
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hstrip : ∀ i, j ≤ i → i < v →
      q i = (if (i-j) % 2 = 0 then 4 else 5) +
        9 * DecimalDigits.carry q (i+1))
    (hparity : (v-1-j) % 2 = 1)
    (hqv : q v = 2 ∨ q v = 11) :
    DecimalDigits.value q L % 9 = 6 := by
  have heven : (v-j) % 2 = 0 := by omega
  let k := (v-j) / 2
  have hdecomp := Nat.mod_add_div (v-j) 2
  have hlen : j+2*k = v := by
    dsimp only [k]
    omega
  have hprefix := mod9_prefix_wordSum q j (by omega) h0 h1 h2 h3 hpre
  have hprefixMod : DecimalMass.wordSum q j % 9 = 1 := by
    rw [hprefix]
    omega
  have hstripSum :
      DecimalMass.wordSum (fun i => q (j+i)) (2*k) =
        9*k + 9 * DecimalMass.wordSum
          (fun i => DecimalDigits.carry q (j+i+1)) (2*k) := by
    calc
      DecimalMass.wordSum (fun i => q (j+i)) (2*k) =
          DecimalMass.wordSum
            (fun i => (if i % 2 = 0 then 4 else 5) +
              9 * DecimalDigits.carry q (j+i+1)) (2*k) := by
        apply DecimalMass.wordSum_congr
        intro i hi
        have hji : j ≤ j+i := by omega
        have hiv : j+i < v := by omega
        have hsub : j+i-j = i := by omega
        simpa only [hsub] using hstrip (j+i) hji hiv
      _ = 9*k + 9 * DecimalMass.wordSum
          (fun i => DecimalDigits.carry q (j+i+1)) (2*k) := by
        rw [DecimalMass.wordSum_add, DecimalMass.wordSum_mul,
          mod9_alternating_wordSum]
  have hstripMod :
      DecimalMass.wordSum (fun i => q (j+i)) (2*k) % 9 = 0 := by
    rw [hstripSum]
    omega
  have hsplit := DecimalUnboundedMass.wordSum_split q j (2*k)
  rw [hlen] at hsplit
  have hvMod : DecimalMass.wordSum q v % 9 = 1 := by
    simp only [hsplit, Nat.add_mod, hprefixMod, hstripMod,
      Nat.reduceAdd, Nat.reduceMod]
  have hmiddle : q v % 9 = 2 := by
    rcases hqv with hqv | hqv <;> simp [hqv]
  have hhalf : DecimalMass.wordSum q (v+1) % 9 = 3 := by
    simp only [DecimalMass.wordSum, Nat.add_mod, hvMod, hmiddle,
      Nat.reduceAdd, Nat.reduceMod]
  have hL2 : L = 2*(v+1) := by omega
  have hsym : ∀ i, i < 2*(v+1) → q i = q (2*(v+1)-1-i) := by
    intro i hi
    have hiL : i < L := by omega
    simpa only [hL2] using hs i hiL
  calc
    DecimalDigits.value q L % 9 = DecimalMass.wordSum q L % 9 :=
      mod9_value_wordSum q L
    _ = (2 * DecimalMass.wordSum q (v+1)) % 9 := by
      rw [hL2, mod9_even_wordSum q (v+1) hsym]
    _ = 6 := by
      simp only [Nat.mul_mod, hhalf, Nat.reduceMod, Nat.reduceMul]

/-- Preserve the SAME accepted first-exit witness and all existing clauses;
exclude its even original source centre using complete-value nondivisibility. -/
theorem physical_four_marker_even_source_centre_excluded_mod_three
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hfour : q j = 4) (hnot3 : ¬ 3 ∣ DecimalDigits.value q L) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    e (j+1) = 4 →
    ∃ v, j+2 ≤ v ∧ 2*v ≤ L ∧ e v ≠ 9 ∧
      (∀ i, j+2 ≤ i → i < v → e i = 9) ∧
      (∀ i, j+2 ≤ i → i ≤ v → State21Ports e N i) ∧
      (∀ i, j+2 ≤ i → i < v →
        nextColumns e N i = 9 ∧
        nextColumns (nextColumns e N) N i = 9 ∧
        nextColumns (nextColumns (nextColumns e N) N) N i = 9) ∧
      (e v = 14 ∨ e v = 17 ∨ e v = 18) ∧
      (∀ i, j+1 ≤ i → i < v → g i = 9) ∧
      (∀ i, j+2 ≤ i → i ≤ v → carry g i = 1 ∧ carry g (W-i) = 0) ∧
      (∀ i, j ≤ i → i < v →
        q i = (if (i-j)%2 = 0 then 4 else 5)+9*carry q (i+1) ∧
        carry q (i+1) = carry q (L-i)) ∧
      (carry g (v+1) = 0 ∧ e v = g v+10 ∧
        (g v = 4 ∨ g v = 7 ∨ g v = 8)) ∧
      carry q v = carry q (L-v+1) ∧
      g v+10*carry q (v+1) =
        q v+(if (v-1-j)%2 = 0 then 4 else 5)+carry q (L-v) ∧
      SourceExitSupport (if (v-1-j)%2 = 0 then 4 else 5)
        (g v) (q v) (carry q v) (carry q (L-v)) (carry q (v+1)) ∧
      (L = 2*v+2 → (v-1-j)%2 = 1 ∧
        (q v = 2 ∨ q v = 11) ∧ EvenSourceCentreProfile e N v) ∧
      L ≠ 2*v+2 := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  change carry e N = 0 → carry h N = 0 → carry k N = 0 →
    (∀ i, i < N → m i ≤ 9) → e (j+1) = 4 → _
  intro hc0 hc1 hc2 hsmall hnext
  obtain ⟨v, hv0, hvL, hvNon, hstripE, hports, hstripHKM, hcases,
      hstripG, hgports, hstripQ, hgexit, hqmatch, heq, hsupport, hcentre⟩ :=
    ZeroGapMarkerState21EvenSourceCentre.physical_four_marker_even_source_centre_exit
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour
      hc0 hc1 hc2 hsmall hnext
  refine ⟨v, hv0, hvL, hvNon, hstripE, hports, hstripHKM, hcases,
    hstripG, hgports, hstripQ, hgexit, hqmatch, heq, hsupport, hcentre, ?_⟩
  intro hL
  obtain ⟨hparity, hmiddle, _⟩ := hcentre hL
  have hres : DecimalDigits.value q L % 9 = 6 :=
    even_source_centre_value_mod_nine q L j v hj0 hv0 hL ha.2.2.2.1
      h0 h1 h2 h3 hpre (fun i hi hiv => (hstripQ i hi hiv).1)
      hparity hmiddle
  have hres3 := congrArg (fun n : Nat => n % 3) hres
  rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at hres3
  have hzero : DecimalDigits.value q L % 3 = 0 := by
    simpa only [Nat.reduceMod] using hres3
  exact hnot3 (Nat.dvd_of_mod_eq_zero hzero)

#print axioms even_source_centre_value_mod_nine
#print axioms physical_four_marker_even_source_centre_excluded_mod_three

end P196.Actual196NongrowthAdjacency.ZeroGapEvenSourceCentreModNine
