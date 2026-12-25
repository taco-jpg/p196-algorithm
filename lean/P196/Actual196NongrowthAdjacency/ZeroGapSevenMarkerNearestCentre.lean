import P196.Actual196NongrowthAdjacency.ZeroGapMarkerCentre
import P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven

/-!
The nearest original-source centres for a nonempty seven marker.
All central carries belong to the same actual two-growth / three-nongrowth
history. Complete-source divisibility by11 is an explicit hypothesis.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenMarkerNearestCentre

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem seven_mod11_single_value (k a n : Nat) :
    value (fun i => if i = k then a else 0) n =
      if k < n then a * 10 ^ k else 0 := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value, ih]
    by_cases h : k < n
    · have hne : n ≠ k := by omega
      have hlt : k < n + 1 := by omega
      simp [h, hne, hlt]
    · by_cases he : n = k
      · subst n
        simp
      · have hnot : ¬ k < n + 1 := by omega
        simp [h, he, hnot]

private theorem seven_mod11_nines_value (n : Nat) :
    value (fun _ => 9) n + 1 = 10 ^ n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    simp only [value, Nat.pow_succ]
    omega

private theorem seven_mod11_ten_pow (n : Nat) :
    10 ^ n % 11 = if n % 2 = 0 then 1 else 10 := by
  have h := congrArg (fun x => x % 11) (AstraModular.ten_pow_mod99 n)
  change (10 ^ n % 99) % 11 =
    (if n % 2 = 0 then 1 else 10) % 11 at h
  rw [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 99)] at h
  by_cases hn : n % 2 = 0 <;> simpa [hn] using h

/-- The complete symmetric source forces its odd middle coefficient to be5 modulo11. -/
theorem seven_centre_middle_mod11
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (hj0 : 6 ≤ j) (hL : L = 2*j+3)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hseven : q j = 7) (hdiv : 11 ∣ DecimalDigits.value q L) :
    q (j+1) = 5 ∨ q (j+1) = 16 := by
  subst L
  have hleft : ∀ i, i < j → q i = if i = 2 then 10 else 9 := by
    intro i hi
    by_cases hi4 : i < 4
    · have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]
    · have hi2 : i ≠ 2 := by omega
      simp [if_neg hi2, hpre i (by omega) hi]
  have hright : q (j+2) = 7 := by
    have hs := ha.2.2.2.1 (j+2) (by omega : j+2 < 2*j+3)
    have hi : 2*j+3-1-(j+2) = j := by omega
    simpa only [hi, hseven] using hs
  have hshape : ∀ i, i < 2*j+3 →
      ((q i + (if i = j then 2 else 0)) +
        (if i = j+2 then 2 else 0)) + (if i = j+1 then 9 else 0) =
      ((9 + (if i = 2 then 1 else 0)) +
        (if i = 2*j then 1 else 0)) + (if i = j+1 then q (j+1) else 0) := by
    intro i hi
    by_cases hij : i = j
    · subst i
      have h2 : j ≠ 2 := by omega
      have hr : j ≠ 2*j := by omega
      have ha1 : j ≠ j+1 := by omega
      have ha2 : j ≠ j+2 := by omega
      simp [hseven, h2, hr, ha1, ha2]
    · by_cases hic : i = j+1
      · subst i
        have h2 : j+1 ≠ 2 := by omega
        have hr : j+1 ≠ 2*j := by omega
        have ha0 : j+1 ≠ j := by omega
        have ha2 : j+1 ≠ j+2 := by omega
        simp [h2, hr, ha0, ha2, Nat.add_comm]
      · by_cases hir : i = j+2
        · subst i
          have h2 : j+2 ≠ 2 := by omega
          have hr : j+2 ≠ 2*j := by omega
          have ha0 : j+2 ≠ j := by omega
          have ha1 : j+2 ≠ j+1 := by omega
          simp [hright, h2, hr, ha0, ha1]
        · simp only [if_neg hij, if_neg hic, if_neg hir, Nat.add_zero]
          by_cases hil : i < j
          · have hhigh : i ≠ 2*j := by omega
            rw [hleft i hil]
            by_cases hi2 : i = 2 <;> simp [hi2, hhigh] <;> omega
          · let k := 2*j+2-i
            have hkj : k < j := by dsimp [k]; omega
            have hrev : 2*j+3-1-i = k := by dsimp [k] <;> omega
            have hsym := ha.2.2.2.1 i hi
            rw [hrev] at hsym
            have hi2 : i ≠ 2 := by omega
            have hk2 : k = 2 ↔ i = 2*j := by dsimp [k]; omega
            rw [hsym, hleft k hkj]
            by_cases hk : k = 2
            · have hhigh := hk2.mp hk
              simp [hk, hhigh, hi2] <;> omega
            · have hhigh : i ≠ 2*j := fun h => hk (hk2.mpr h)
              simp [hk, hhigh, hi2]
  have hv := DecimalDigits.value_congr
    (fun i => ((q i + (if i = j then 2 else 0)) +
      (if i = j+2 then 2 else 0)) + (if i = j+1 then 9 else 0))
    (fun i => ((9 + (if i = 2 then 1 else 0)) +
      (if i = 2*j then 1 else 0)) + (if i = j+1 then q (j+1) else 0))
    (2*j+3) hshape
  simp only [DecimalDigits.value_add, seven_mod11_single_value] at hv
  have hjlt : j < 2*j+3 := by omega
  have hj1lt : j+1 < 2*j+3 := by omega
  have hj2lt : j+2 < 2*j+3 := by omega
  have h2lt : 2 < 2*j+3 := by omega
  have hrlt : 2*j < 2*j+3 := by omega
  simp only [if_pos hjlt, if_pos hj1lt, if_pos hj2lt, if_pos h2lt,
    if_pos hrlt, Nat.one_mul] at hv
  have hb : DecimalDigits.value (fun _ => 9) (2*j+3)%11 = 9 := by
    have h := congrArg (fun x => x%11) (seven_mod11_nines_value (2*j+3))
    have hp := seven_mod11_ten_pow (2*j+3)
    have ho : (2*j+3)%2 ≠ 0 := by omega
    simp only [if_neg ho] at hp
    change (DecimalDigits.value (fun _ => 9) (2*j+3)+1)%11 =
      10^(2*j+3)%11 at h
    rw [hp] at h
    omega
  have hrp : 10^(2*j)%11 = 1 := by
    have h := seven_mod11_ten_pow (2*j)
    have he : (2*j)%2 = 0 := by omega
    simpa only [if_pos he] using h
  have hzero : DecimalDigits.value q (2*j+3)%11 = 0 :=
    Nat.mod_eq_zero_of_dvd hdiv
  have hA : q (j+1) ≤ 18 := ha.2.2.1 (j+1) hj1lt
  have hm := congrArg (fun x => x%11) hv
  have hpj := seven_mod11_ten_pow j
  have hpj1 := seven_mod11_ten_pow (j+1)
  have hpj2 := seven_mod11_ten_pow (j+2)
  by_cases he : j%2 = 0
  · have he1 : (j+1)%2 ≠ 0 := by omega
    have he2 : (j+2)%2 = 0 := by omega
    rw [if_pos he] at hpj
    rw [if_neg he1] at hpj1
    rw [if_pos he2] at hpj2
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, hzero, hb, hrp,
      hpj, hpj1, hpj2, Nat.zero_add, Nat.reducePow, Nat.reduceMod,
      Nat.mul_one, Nat.one_mul] at hm
    omega
  · have he1 : (j+1)%2 = 0 := by omega
    have he2 : (j+2)%2 ≠ 0 := by omega
    rw [if_neg he] at hpj
    rw [if_pos he1] at hpj1
    rw [if_neg he2] at hpj2
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, hzero, hb, hrp,
      hpj, hpj1, hpj2, Nat.zero_add, Nat.reducePow, Nat.reduceMod,
      Nat.mul_one, Nat.one_mul] at hm
    omega


private def fourOuter (A C a : Nat) : Nat :=
  let p := (A+a)/10
  let d := (C+p)/10
  let b := (C+d)/10
  (A+a)%10 + (A+b)%10

private def fourInner (A C a : Nat) : Nat :=
  let p := (A+a)/10
  let d := (C+p)/10
  (C+p)%10 + (C+d)%10

private def fiveOuter (A C D a : Nat) : Nat :=
  let p := (A+a)/10
  let d := (C+p)/10
  let f := (D+d)/10
  let b := (C+f)/10
  (A+a)%10 + (A+b)%10

private def fiveInner (A C D a : Nat) : Nat :=
  let p := (A+a)/10
  let d := (C+p)/10
  let f := (D+d)/10
  (C+p)%10 + (C+f)%10

private def fiveCentre (A C D a : Nat) : Nat :=
  let p := (A+a)/10
  let d := (C+p)/10
  2*((D+d)%10)

private theorem four_indices (N j : Nat) (hN : N = 2*j+4) :
    j < N ∧ j+1 < N ∧ N-1-j = j+3 ∧ N-1-(j+1) = j+2 := by
  omega

/-- The actual reflected inlet at j+3 is obtained by continuing the SAME
forward carry through the two equal source-middle columns. -/
private theorem actual_four_step
    (x : Nat → Nat) (N j a : Nat)
    (hN : N = 2*j+4) (ha : Admissible N x)
    (hc : carry x N = 0) (hlo : carry x j = a) :
    nextColumns x N j = fourOuter (x j) (x (j+1)) a ∧
      nextColumns x N (j+1) = fourInner (x j) (x (j+1)) a := by
  obtain ⟨hj, hj1, hm0, hm1⟩ := four_indices N j hN
  have hpair : x (j+2) = x (j+1) := by
    have hs := ha.2.2.2.1 (j+1) hj1
    rw [hm1] at hs
    exact hs.symm
  have hp : carry x (j+1) = (x j+a)/10 := by
    change (x j+carry x j)/10 = (x j+a)/10
    rw [hlo]
  have hd : carry x (j+2) = (x (j+1)+(x j+a)/10)/10 := by
    change (x (j+1)+carry x (j+1))/10 = (x (j+1)+(x j+a)/10)/10
    rw [hp]
  have hb : carry x (j+3) =
      (x (j+1)+(x (j+1)+(x j+a)/10)/10)/10 := by
    change (x (j+2)+carry x (j+2))/10 =
      (x (j+1)+(x (j+1)+(x j+a)/10)/10)/10
    rw [hpair, hd]
  have ho := folded_emission_no_overflow x N j hj ha.2.2.2.1 hc
  rw [hm0, hlo, hb] at ho
  have hi := folded_emission_no_overflow x N (j+1) hj1 ha.2.2.2.1 hc
  rw [hm1, hp, hd] at hi
  exact ⟨ho, hi⟩

private theorem five_indices (N j : Nat) (hN : N = 2*j+5) :
    j < N ∧ j+1 < N ∧ j+2 < N ∧
      N-1-j = j+4 ∧ N-1-(j+1) = j+3 ∧ N = 2*(j+2)+1 := by
  omega

/-- The centre quotient is carried through the actual reflected inner
column; all three outputs belong to the same finite nongrowth row. -/
private theorem actual_five_step
    (x : Nat → Nat) (N j a : Nat)
    (hN : N = 2*j+5) (ha : Admissible N x)
    (hc : carry x N = 0) (hlo : carry x j = a) :
    nextColumns x N j = fiveOuter (x j) (x (j+1)) (x (j+2)) a ∧
      nextColumns x N (j+1) = fiveInner (x j) (x (j+1)) (x (j+2)) a ∧
      nextColumns x N (j+2) = fiveCentre (x j) (x (j+1)) (x (j+2)) a := by
  obtain ⟨hj, hj1, _, hm0, hm1, hNodd⟩ := five_indices N j hN
  have hpair : x (j+3) = x (j+1) := by
    have hs := ha.2.2.2.1 (j+1) hj1
    rw [hm1] at hs
    exact hs.symm
  have hp : carry x (j+1) = (x j+a)/10 := by
    change (x j+carry x j)/10 = (x j+a)/10
    rw [hlo]
  have hd : carry x (j+2) = (x (j+1)+(x j+a)/10)/10 := by
    change (x (j+1)+carry x (j+1))/10 = (x (j+1)+(x j+a)/10)/10
    rw [hp]
  have hf : carry x (j+3) =
      (x (j+2)+(x (j+1)+(x j+a)/10)/10)/10 := by
    change (x (j+2)+carry x (j+2))/10 =
      (x (j+2)+(x (j+1)+(x j+a)/10)/10)/10
    rw [hd]
  have hb : carry x (j+4) =
      (x (j+1)+(x (j+2)+(x (j+1)+(x j+a)/10)/10)/10)/10 := by
    change (x (j+3)+carry x (j+3))/10 =
      (x (j+1)+(x (j+2)+(x (j+1)+(x j+a)/10)/10)/10)/10
    rw [hpair, hf]
  have ho := folded_emission_no_overflow x N j hj ha.2.2.2.1 hc
  rw [hm0, hlo, hb] at ho
  have hi := folded_emission_no_overflow x N (j+1) hj1 ha.2.2.2.1 hc
  rw [hm1, hp, hf] at hi
  have hcOdd : carry x (2*(j+2)+1) = 0 := by
    simpa only [hNodd] using hc
  have hm := odd_center_no_overflow x (j+2) hcOdd
  have hm' : nextColumns x N (j+2) =
      2*((x (j+2)+(x (j+1)+(x j+a)/10)/10)%10) := by
    simpa only [← hNodd, hd] using hm
  exact ⟨ho, hi, hm'⟩

private theorem admissible_ng (x : Nat → Nat) (N : Nat)
    (ha : Admissible N x) (hc : carry x N = 0) :
    Admissible N (nextColumns x N) := by
  simpa only [nextWidth, hc, if_true] using
    NormalizationBridge.admissible_next x N ha

private theorem small_contradiction (x y : Nat)
    (hs : x ≤ 9) (he : x = y) (hy : 9 < y) : False := by
  omega

private theorem four_centre_contradiction
    (e : Nat → Nat) (N j : Nat)
    (ha : Admissible N e) (hN : N = 2*j+4)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (hloE : carry e j = 1)
    (hloH : carry (nextColumns e N) j = 0)
    (hloK : carry (nextColumns (nextColumns e N) N) j = 0)
    (h7 : e j = 7) (h13 : e (j+1) = 13) : False := by
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  have hcH : carry h N = 0 := hc1
  have hcK : carry k N = 0 := hc2
  have haH : Admissible N h := admissible_ng e N ha hc0
  have haK : Admissible N k := admissible_ng h N haH hcH
  have eh := actual_four_step e N j 1 hN ha hc0 hloE
  change h j = fourOuter (e j) (e (j+1)) 1 ∧
    h (j+1) = fourInner (e j) (e (j+1)) 1 at eh
  rw [h7, h13] at eh
  change h j = 16 ∧ h (j+1) = 7 at eh
  have hk := actual_four_step h N j 0 hN haH hcH hloH
  change k j = fourOuter (h j) (h (j+1)) 0 ∧
    k (j+1) = fourInner (h j) (h (j+1)) 0 at hk
  rw [eh.1, eh.2] at hk
  change k j = 12 ∧ k (j+1) = 15 at hk
  have km := actual_four_step k N j 0 hN haK hcK hloK
  change m j = fourOuter (k j) (k (j+1)) 0 ∧
    m (j+1) = fourInner (k j) (k (j+1)) 0 at km
  rw [hk.1, hk.2] at km
  change m j = 5 ∧ m (j+1) = 12 at km
  have hj1 : j+1 < N := (four_indices N j hN).2.1
  exact small_contradiction (m (j+1)) 12 (hsmall (j+1) hj1) km.2 (by decide)

private theorem five_centre_contradiction
    (e : Nat → Nat) (N j : Nat)
    (ha : Admissible N e) (hN : N = 2*j+5)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (hloE : carry e j = 1)
    (hloH : carry (nextColumns e N) j = 0)
    (hloK : carry (nextColumns (nextColumns e N) N) j = 0)
    (h7 : e j = 7) (h13 : e (j+1) = 13)
    (h10 : e (j+2) = 10) : False := by
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  have hcH : carry h N = 0 := hc1
  have hcK : carry k N = 0 := hc2
  have haH : Admissible N h := admissible_ng e N ha hc0
  have haK : Admissible N k := admissible_ng h N haH hcH
  have eh := actual_five_step e N j 1 hN ha hc0 hloE
  change h j = fiveOuter (e j) (e (j+1)) (e (j+2)) 1 ∧
    h (j+1) = fiveInner (e j) (e (j+1)) (e (j+2)) 1 ∧
    h (j+2) = fiveCentre (e j) (e (j+1)) (e (j+2)) 1 at eh
  rw [h7, h13, h10] at eh
  change h j = 16 ∧ h (j+1) = 7 ∧ h (j+2) = 2 at eh
  have hk := actual_five_step h N j 0 hN haH hcH hloH
  change k j = fiveOuter (h j) (h (j+1)) (h (j+2)) 0 ∧
    k (j+1) = fiveInner (h j) (h (j+1)) (h (j+2)) 0 ∧
    k (j+2) = fiveCentre (h j) (h (j+1)) (h (j+2)) 0 at hk
  rw [eh.1, eh.2.1, eh.2.2] at hk
  change k j = 12 ∧ k (j+1) = 15 ∧ k (j+2) = 4 at hk
  have km := actual_five_step k N j 0 hN haK hcK hloK
  change m j = fiveOuter (k j) (k (j+1)) (k (j+2)) 0 ∧
    m (j+1) = fiveInner (k j) (k (j+1)) (k (j+2)) 0 ∧
    m (j+2) = fiveCentre (k j) (k (j+1)) (k (j+2)) 0 at km
  rw [hk.1, hk.2.1, hk.2.2] at km
  change m j = 5 ∧ m (j+1) = 11 ∧ m (j+2) = 10 at km
  have hj1 : j+1 < N := (five_indices N j hN).2.1
  exact small_contradiction (m (j+1)) 11 (hsmall (j+1) hj1) km.2.1 (by decide)

private theorem even_source_indices (L j : Nat) (hL : L = 2*j+2) :
    j < L ∧ j+1 < L ∧ L-1-j = j+1 ∧ L = 2*(j+1) := by
  omega

private theorem odd_source_indices (L j : Nat) (hL : L = 2*j+3) :
    j < L ∧ j+1 < L ∧ j+2 < L ∧ L-1-j = j+2 ∧
      L-(j+1) = j+2 ∧ j+1 = L-1-(j+1) := by
  omega

private theorem seven_source_reset (q : Nat → Nat) (j : Nat)
    (h7 : q j = 7) (hlo : carry q j = 1) :
    carry q (j+1) = 0 := by
  change (q j+carry q j)/10 = 0
  rw [h7, hlo]

private theorem even_source_middle_fourteen
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (hL : L = 2*j+2) (hc : carry q L = 1)
    (h7 : q j = 7) (hlo : carry q j = 1) :
    nextColumns q L (j+1) = 14 := by
  obtain ⟨hj, hj1, hmirror, hLeven⟩ := even_source_indices L j hL
  have hpair : q (j+1) = 7 := by
    have hs := ha.2.2.2.1 j hj
    rw [hmirror, h7] at hs
    exact hs.symm
  have hc1 := seven_source_reset q j h7 hlo
  have hout : DecimalDigits.output q (j+1) = 7 := by
    change (q (j+1)+carry q (j+1))%10 = 7
    rw [hpair, hc1]
  have hext : extended q L (j+1) = 7 := by
    simpa only [extended, if_pos hj1] using hout
  have hcEven : carry q (2*(j+1)) = 1 := by
    simpa only [hLeven] using hc
  have he := even_center_overflow q (j+1) hcEven
  simpa only [← hLeven, hext] using he

private theorem odd_source_middle_fourteen
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (hL : L = 2*j+3) (hc : carry q L = 1)
    (h7 : q j = 7) (h16 : q (j+1) = 16)
    (hlo : carry q j = 1) :
    nextColumns q L (j+1) = 14 := by
  obtain ⟨hj, hj1, hj2, hmirror, hback, _⟩ := odd_source_indices L j hL
  have hpair : q (j+2) = 7 := by
    have hs := ha.2.2.2.1 j hj
    rw [hmirror, h7] at hs
    exact hs.symm
  have hc1 := seven_source_reset q j h7 hlo
  have hc2 : carry q (j+2) = 1 := by
    change (q (j+1)+carry q (j+1))/10 = 1
    rw [h16, hc1]
  have hout : DecimalDigits.output q (j+2) = 8 := by
    change (q (j+2)+carry q (j+2))%10 = 8
    rw [hpair, hc2]
  have hext : extended q L (j+2) = 8 := by
    simpa only [extended, if_pos hj2] using hout
  have he := folded_emission_overflow q L (j+1) hj1 hc
  simpa only [hback, h16, hc1, hext] using he

private theorem grown_marker_carries (g : Nat → Nat) (j : Nat)
    (h17 : g j = 17) (h14 : g (j+1) = 14)
    (hlo : carry g j = 0) :
    carry g (j+1) = 1 ∧ carry g (j+2) = 1 := by
  have hc1 : carry g (j+1) = 1 := by
    change (g j+carry g j)/10 = 1
    rw [h17, hlo]
  have hc2 : carry g (j+2) = 1 := by
    change (g (j+1)+carry g (j+1))/10 = 1
    rw [h14, hc1]
  exact ⟨hc1, hc2⟩

private theorem grown_odd_indices (W j : Nat) (hW : W = 2*j+3) :
    j+1 < W ∧ j+2 < W ∧ W-1-(j+2) = j ∧ W-(j+1) = j+2 := by
  omega

private theorem grown_odd_middle_thirteen
    (g : Nat → Nat) (W j : Nat) (ha : Admissible W g)
    (hW : W = 2*j+3) (hc : carry g W = 1)
    (h17 : g j = 17) (h14 : g (j+1) = 14)
    (hlo : carry g j = 0) :
    nextColumns g W (j+1) = 13 := by
  obtain ⟨hj1, hj2, hmirror, hback⟩ := grown_odd_indices W j hW
  have hpair : g (j+2) = 17 := by
    have hs := ha.2.2.2.1 (j+2) hj2
    simpa only [hmirror, h17] using hs
  obtain ⟨hc1, hc2⟩ := grown_marker_carries g j h17 h14 hlo
  have hout : DecimalDigits.output g (j+2) = 8 := by
    change (g (j+2)+carry g (j+2))%10 = 8
    rw [hpair, hc2]
  have hext : extended g W (j+2) = 8 := by
    simpa only [extended, if_pos hj2] using hout
  have he := folded_emission_overflow g W (j+1) hj1 hc
  simpa only [hback, h14, hc1, hext] using he

private theorem grown_even_indices (W j : Nat) (hW : W = 2*j+4) :
    j < W ∧ j+1 < W ∧ j+2 < W ∧ j+3 < W ∧
      W-1-j = j+3 ∧ W-1-(j+1) = j+2 ∧
      W-(j+1) = j+3 ∧ W = 2*(j+2) := by
  omega

private theorem grown_even_middle_thirteen_ten
    (g : Nat → Nat) (W j : Nat) (ha : Admissible W g)
    (hW : W = 2*j+4) (hc : carry g W = 1)
    (h17 : g j = 17) (h14 : g (j+1) = 14)
    (hlo : carry g j = 0) :
    nextColumns g W (j+1) = 13 ∧ nextColumns g W (j+2) = 10 := by
  obtain ⟨hj, hj1, hj2, hj3, hm0, hm1, hback, hWeven⟩ :=
    grown_even_indices W j hW
  have hpair0 : g (j+3) = 17 := by
    have hs := ha.2.2.2.1 j hj
    rw [hm0, h17] at hs
    exact hs.symm
  have hpair1 : g (j+2) = 14 := by
    have hs := ha.2.2.2.1 (j+1) hj1
    rw [hm1, h14] at hs
    exact hs.symm
  obtain ⟨hc1, hc2⟩ := grown_marker_carries g j h17 h14 hlo
  have hc3 : carry g (j+3) = 1 := by
    change (g (j+2)+carry g (j+2))/10 = 1
    rw [hpair1, hc2]
  have hout3 : DecimalDigits.output g (j+3) = 8 := by
    change (g (j+3)+carry g (j+3))%10 = 8
    rw [hpair0, hc3]
  have hext3 : extended g W (j+3) = 8 := by
    simpa only [extended, if_pos hj3] using hout3
  have he1 := folded_emission_overflow g W (j+1) hj1 hc
  have h13 : nextColumns g W (j+1) = 13 := by
    simpa only [hback, h14, hc1, hext3] using he1
  have hout2 : DecimalDigits.output g (j+2) = 5 := by
    change (g (j+2)+carry g (j+2))%10 = 5
    rw [hpair1, hc2]
  have hext2 : extended g W (j+2) = 5 := by
    simpa only [extended, if_pos hj2] using hout2
  have hcEven : carry g (2*(j+2)) = 1 := by
    simpa only [hWeven] using hc
  have he2 := even_center_overflow g (j+2) hcEven
  have h10 : nextColumns g W (j+2) = 10 := by
    simpa only [← hWeven, hext2] using he2
  exact ⟨h13, h10⟩

private theorem marker_lower_indices (j : Nat) (hj : 6 ≤ j) :
    4 ≤ j ∧ 5 ≤ j := by
  omega

private theorem marker_inside (L N j : Nat)
    (hj : j < L-4) (hN : N = L+2) : j < N := by
  omega

private theorem even_middle_sixteen (A : Nat)
    (hA : A = 5 ∨ A = 16) (heven : A%2 = 0) : A = 16 := by
  omega

private theorem width_after_exclusions (L j : Nat)
    (hlower : 2*j+2 ≤ L) (h2 : L ≠ 2*j+2) (h3 : L ≠ 2*j+3) :
    2*j+4 ≤ L := by
  omega

/-- Complete-source divisibility and the SAME two-growth / three-nongrowth
history exclude both remaining nearest centres for a seven marker. -/
theorem physical_seven_marker_centre_bound
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hseven : q j = 7) (hdiv : 11 ∣ DecimalDigits.value q L) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    2*j+4 ≤ L := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  change carry e N = 0 → carry h N = 0 → carry k N = 0 →
    (∀ i, i < N → m i ≤ 9) → _
  intro hc0 hc1 hc2 hsmall
  obtain ⟨hj4, hj5⟩ := marker_lower_indices j hj0
  have hlower : 2*j+2 ≤ L :=
    ZeroGapMarkerCentre.first_low_marker_before_centre
      q L j ha hj4 hj h0 h1 h2 h3 hx hpre hdiv
  obtain ⟨hcq, hW, qp, hcg, hN, gp, e0, e1, e2, e3, e4, estrip, emarker⟩ :=
    ZeroGapMarkerSecondGrowth.first_marker_two_step_output
      q L j ha h0 h1 h2 h3 hj5 hj hx hpre
  change W = L+1 at hW
  change carry g W = 1 at hcg
  change N = L+2 at hN
  change e j = q j at emarker
  have e7 : e j = 7 := emarker.trans hseven
  have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
  have ea : Admissible N e := NormalizationBridge.admissible_next g W ga
  have hjN : j < N := marker_inside L N j hj hN
  have esmall : e j ≤ 8 := by
    simpa only [e7] using (show (7 : Nat) ≤ 8 by decide)
  obtain ⟨elo, _, hlo, _, klo, _, _⟩ :=
    ZeroGapNonemptyMarkerFourSeven.physical_marker_ports
      e N j hj0 hjN ea.2.2.1 ea.2.2.2.1 hc0 hc1 hc2 hsmall
      e0 e1 e2 e3 e4 estrip esmall
  have qlo : carry q j = 1 := (qp j hj4 (Nat.le_refl j)).1
  have glo : carry g j = 0 := (gp j hj4 (Nat.le_refl j)).1
  obtain ⟨_, _, gmarker⟩ :=
    ZeroGapMarkerOutput.first_marker_output_strip
      q L j ha h0 h1 h2 h3 hj4 hj hx hpre
  change g j = q j+10 at gmarker
  have g17 : g j = 17 := by simpa only [hseven] using gmarker
  have htwo : L ≠ 2*j+2 := by
    intro hL
    have hWcentre : W = 2*j+3 := by
      simpa only [hL, Nat.add_assoc] using hW
    have hNcentre : N = 2*j+4 := by
      simpa only [hL, Nat.add_assoc] using hN
    have g14 : g (j+1) = 14 :=
      even_source_middle_fourteen q L j ha hL hcq hseven qlo
    have e13 : e (j+1) = 13 :=
      grown_odd_middle_thirteen g W j ga hWcentre hcg g17 g14 glo
    exact four_centre_contradiction e N j ea hNcentre hc0 hc1 hc2
      hsmall elo hlo klo e7 e13
  have hthree : L ≠ 2*j+3 := by
    intro hL
    have hA : q (j+1) = 5 ∨ q (j+1) = 16 :=
      seven_centre_middle_mod11 q L j ha hj0 hL
        h0 h1 h2 h3 hpre hseven hdiv
    obtain ⟨_, hj1, _, _, _, hmirror⟩ := odd_source_indices L j hL
    have heven : q (j+1)%2 = 0 := ha.2.2.2.2 (j+1) hj1 hmirror
    have h16 : q (j+1) = 16 := even_middle_sixteen (q (j+1)) hA heven
    have hWcentre : W = 2*j+4 := by
      simpa only [hL, Nat.add_assoc] using hW
    have hNcentre : N = 2*j+5 := by
      simpa only [hL, Nat.add_assoc] using hN
    have g14 : g (j+1) = 14 :=
      odd_source_middle_fourteen q L j ha hL hcq hseven h16 qlo
    have edata : e (j+1) = 13 ∧ e (j+2) = 10 :=
      grown_even_middle_thirteen_ten g W j ga hWcentre hcg g17 g14 glo
    exact five_centre_contradiction e N j ea hNcentre hc0 hc1 hc2
      hsmall elo hlo klo e7 edata.1 edata.2
  exact width_after_exclusions L j hlower htwo hthree

#print axioms seven_centre_middle_mod11
#print axioms physical_seven_marker_centre_bound

end P196.Actual196NongrowthAdjacency.ZeroGapSevenMarkerNearestCentre
