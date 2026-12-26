import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
The second outer-five incoming branch has clocks G/NG/NG/G/NG.
All rows and finite joins below are the same supplied rows.
The 2/4/17/14 terminal prefix is excluded without a target census.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveSecondGrowth

open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem ng_cell
    (v : Nat → Nat) (L i : Nat) (hv : Admissible L v)
    (hNG : carry v L = 0) (hi : i < L) :
    v i ≤ 18 ∧ carry v (L-(i+1)) ≤ 1 ∧
      carry v (L-i) = (v i+carry v (L-(i+1)))/10 ∧
      nextColumns v L i =
        (v i+carry v i)%10+(v i+carry v (L-(i+1)))%10 := by
  have hidx : L-1-i = L-(i+1) := by omega
  refine ⟨hv.2.2.1 i hi,
    carry_bounded v L hv.2.2.1 _ (by omega), ?_, ?_⟩
  · simpa only [hidx] using
      (folded_carry_transition v L i hi hv.2.2.2.1).2
  · simpa only [hidx] using
      folded_emission_no_overflow v L i hi hv.2.2.2.1 hNG

private theorem g_cell
    (v : Nat → Nat) (L i : Nat) (hv : Admissible L v)
    (hG : carry v L = 1) (hi0 : 1 ≤ i) (hi : i < L) :
    v i ≤ 18 ∧ carry v (L-i) ≤ 1 ∧ carry v (L-(i+1)) ≤ 1 ∧
      carry v (L-i) = (v i+carry v (L-(i+1)))/10 ∧
      nextColumns v L i =
        (v i+carry v i)%10+(v (i-1)+carry v (L-i))%10 := by
  have hidx : L-1-i = L-(i+1) := by omega
  have hprev : i-1+1 = i := by omega
  have hdelay : L-1-(i-1) = L-i := by omega
  have hd := folded_delay_update v L (i-1) (by omega) hv.2.2.2.1
  rw [hprev, hdelay] at hd
  refine ⟨hv.2.2.1 i hi,
    carry_bounded v L hv.2.2.1 _ (by omega),
    carry_bounded v L hv.2.2.1 _ (by omega), ?_, ?_⟩
  · simpa only [hidx] using
      (folded_carry_transition v L i hi hv.2.2.2.1).2
  · exact (folded_emission_overflow v L i hi hG).trans
      (congrArg (fun z => (v i+carry v i)%10+z) hd)

private theorem eleven_delay_emission_bound
    (x c y : Nat) (hc : c ≤ 1)
    (he : y = (x+1)%10+(11+c)%10) : y ≤ 11 := by
  omega

private theorem eight_delay_zero
    (x c d : Nat) (hx : x ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1)
    (hb : c = (x+d)/10)
    (he : 8 = (x+0)%10+(8+c)%10) : x = 0 := by
  have hsmall : 8 + c < 10 := by omega
  simp only [Nat.add_zero, Nat.mod_eq_of_lt hsmall] at he
  have hc0 : c = 0 := by omega
  rw [hc0] at hb
  have hxsmall : x < 10 := by omega
  rw [Nat.mod_eq_of_lt hxsmall] at he
  omega

private theorem first_column
    (t s r q a b : Nat → Nat) (T : Nat) (hT : 3 ≤ T)
    (ht : Admissible T t)
    (hs : Admissible (T+1) s) (hr : Admissible (T+1) r)
    (hq : Admissible (T+1) q)
    (ha : Admissible (T+2) a) (hb : Admissible (T+2) b)
    (htG : carry t T = 1) (hsNG : carry s (T+1) = 0)
    (hrNG : carry r (T+1) = 0) (hqG : carry q (T+1) = 1)
    (haNG : carry a (T+2) = 0)
    (hts : ∀ i, i < T+1 → nextColumns t T i = s i)
    (hsr : ∀ i, i < T+1 → nextColumns s (T+1) i = r i)
    (hrq : ∀ i, i < T+1 → nextColumns r (T+1) i = q i)
    (hqa : ∀ i, i < T+2 → nextColumns q (T+1) i = a i)
    (hab : ∀ i, i < T+2 → nextColumns a (T+2) i = b i)
    (hHeads : t 0 = 11 ∧ s 0 = 2 ∧ r 0 = 5 ∧
      q 0 = 10 ∧ a 0 = 1 ∧ b 0 = 2)
    (hbOne : b 1 = 4) :
    a 1 = 2 ∧ q 1 = 1 ∧ r 1 = 0 ∧ s 1 = 10 ∧
      carry a ((T+2)-2) = 0 ∧
      carry r ((T+1)-2) = 1 ∧
      carry s ((T+1)-2) = 0 ∧
      carry q ((T+1)-1) = 0 ∧
      (t 1 = 8 ∨ t 1 = 17) := by
  obtain ⟨ht0, hs0, hr0, hq0, ha0, hb0⟩ := hHeads
  have htL1 : carry t 1 = 1 := by simp [carry, ht0]
  have hsL1 : carry s 1 = 0 := by simp [carry, hs0]
  have hrL1 : carry r 1 = 0 := by simp [carry, hr0]
  have hqL1 : carry q 1 = 1 := by simp [carry, hq0]
  have haL1 : carry a 1 = 0 := by simp [carry, ha0]
  obtain ⟨_, hsH1B, _, hsE0⟩ :=
    ng_cell s (T+1) 0 hs hsNG (by omega)
  obtain ⟨_, hrH1B, _, hrE0⟩ :=
    ng_cell r (T+1) 0 hr hrNG (by omega)
  obtain ⟨_, haH1B, _, haE0⟩ :=
    ng_cell a (T+2) 0 ha haNG (by omega)
  have hsOut0 : nextColumns s (T+1) 0 = 5 :=
    (hsr 0 (by omega)).trans hr0
  have hrOut0 : nextColumns r (T+1) 0 = 10 :=
    (hrq 0 (by omega)).trans hq0
  have haOut0 : nextColumns a (T+2) 0 = 2 :=
    (hab 0 (by omega)).trans hb0
  rw [hsOut0, hs0] at hsE0
  rw [hrOut0, hr0] at hrE0
  rw [haOut0, ha0] at haE0
  change carry s ((T+1)-1) ≤ 1 at hsH1B
  change carry r ((T+1)-1) ≤ 1 at hrH1B
  change carry a ((T+2)-1) ≤ 1 at haH1B
  change 5 = 2+(2+carry s ((T+1)-1))%10 at hsE0
  change 10 = 5+(5+carry r ((T+1)-1))%10 at hrE0
  change 2 = 1+(1+carry a ((T+2)-1))%10 at haE0
  have hsH1 : carry s ((T+1)-1) = 1 := by omega
  have hrH1 : carry r ((T+1)-1) = 0 := by omega
  have haH1 : carry a ((T+2)-1) = 0 := by omega
  obtain ⟨ha1B, haH2B, haBack1, haE1⟩ :=
    ng_cell a (T+2) 1 ha haNG (by omega)
  have haOut1 : nextColumns a (T+2) 1 = 4 :=
    (hab 1 (by omega)).trans hbOne
  change carry a ((T+2)-2) ≤ 1 at haH2B
  change carry a ((T+2)-1) =
    (a 1+carry a ((T+2)-2))/10 at haBack1
  change nextColumns a (T+2) 1 =
    (a 1+carry a 1)%10+(a 1+carry a ((T+2)-2))%10 at haE1
  rw [haH1] at haBack1
  rw [haOut1, haL1] at haE1
  have haOne : a 1 = 2 ∧ carry a ((T+2)-2) = 0 := by omega
  obtain ⟨ha1, haH2⟩ := haOne
  obtain ⟨hq1B, hqH1B, hqH2B, hqBack1, hqE1⟩ :=
    g_cell q (T+1) 1 hq hqG (by decide) (by omega)
  change carry q ((T+1)-2) ≤ 1 at hqH2B
  change carry q ((T+1)-1) =
    (q 1+carry q ((T+1)-2))/10 at hqBack1
  change nextColumns q (T+1) 1 =
    (q 1+carry q 1)%10+(q 0+carry q ((T+1)-1))%10 at hqE1
  rw [hqa 1 (by omega), ha1, hqL1, hq0] at hqE1
  obtain ⟨hr1B, hrH2B, hrBack1, hrE1⟩ :=
    ng_cell r (T+1) 1 hr hrNG (by omega)
  change carry r ((T+1)-2) ≤ 1 at hrH2B
  change carry r ((T+1)-1) =
    (r 1+carry r ((T+1)-2))/10 at hrBack1
  change nextColumns r (T+1) 1 =
    (r 1+carry r 1)%10+(r 1+carry r ((T+1)-2))%10 at hrE1
  rw [hrH1] at hrBack1
  rw [hrq 1 (by omega), hrL1] at hrE1
  obtain ⟨hs1B, hsH2B, hsBack1, hsE1⟩ :=
    ng_cell s (T+1) 1 hs hsNG (by omega)
  change carry s ((T+1)-2) ≤ 1 at hsH2B
  change carry s ((T+1)-1) =
    (s 1+carry s ((T+1)-2))/10 at hsBack1
  change nextColumns s (T+1) 1 =
    (s 1+carry s 1)%10+(s 1+carry s ((T+1)-2))%10 at hsE1
  rw [hsH1] at hsBack1
  rw [hsr 1 (by omega), hsL1] at hsE1
  obtain ⟨ht1B, htH1B, htH2B, htBack1, htE1⟩ :=
    g_cell t T 1 ht htG (by decide) (by omega)
  change carry t (T-2) ≤ 1 at htH2B
  change carry t (T-1) = (t 1+carry t (T-2))/10 at htBack1
  change nextColumns t T 1 =
    (t 1+carry t 1)%10+(t 0+carry t (T-1))%10 at htE1
  rw [hts 1 (by omega), htL1, ht0] at htE1
  have htDigit : (t 1+1)%10 < 10 := Nat.mod_lt _ (by decide)
  have hsOneBound : s 1 ≤ 11 :=
    eleven_delay_emission_bound (t 1) (carry t (T-1)) (s 1) htH1B htE1
  have hqH1 : carry q ((T+1)-1) = 0 := by
    by_cases hz : carry q ((T+1)-1) = 0
    · exact hz
    · have ho : carry q ((T+1)-1) = 1 := by omega
      rw [ho] at hqBack1 hqE1
      have hq1Ten : q 1 = 10 := by omega
      have hr1Five : r 1 = 5 := by omega
      have hs1Twelve : s 1 = 12 := by omega
      omega
  rw [hqH1] at hqBack1 hqE1
  have hq1 : q 1 = 1 := by omega
  have hrOne : r 1 = 0 ∧ carry r ((T+1)-2) = 1 := by omega
  obtain ⟨hr1, hrH2⟩ := hrOne
  have hsOne : s 1 = 10 ∧ carry s ((T+1)-2) = 0 := by omega
  obtain ⟨hs1, hsH2⟩ := hsOne
  have htOne : t 1 = 8 ∨ t 1 = 17 := by
    by_cases hz : carry t (T-1) = 0
    · rw [hz] at htBack1 htE1
      exact Or.inl (by omega)
    · have ho : carry t (T-1) = 1 := by omega
      rw [ho] at htBack1 htE1
      exact Or.inr (by omega)
  exact ⟨ha1, hq1, hr1, hs1, haH2, hrH2, hsH2, hqH1, htOne⟩

theorem second_growth_prefix
    (t s r q a b : Nat → Nat) (T : Nat) (hT : 3 ≤ T)
    (ht : Admissible T t)
    (hs : Admissible (T+1) s) (hr : Admissible (T+1) r)
    (hq : Admissible (T+1) q)
    (ha : Admissible (T+2) a) (hb : Admissible (T+2) b)
    (htG : carry t T = 1) (hsNG : carry s (T+1) = 0)
    (hrNG : carry r (T+1) = 0) (hqG : carry q (T+1) = 1)
    (haNG : carry a (T+2) = 0)
    (hts : ∀ i, i < T+1 → nextColumns t T i = s i)
    (hsr : ∀ i, i < T+1 → nextColumns s (T+1) i = r i)
    (hrq : ∀ i, i < T+1 → nextColumns r (T+1) i = q i)
    (hqa : ∀ i, i < T+2 → nextColumns q (T+1) i = a i)
    (hab : ∀ i, i < T+2 → nextColumns a (T+2) i = b i)
    (hHeads : t 0 = 11 ∧ s 0 = 2 ∧ r 0 = 5 ∧
      q 0 = 10 ∧ a 0 = 1 ∧ b 0 = 2)
    (hbOne : b 1 = 4)
    (hbTwo : b 2 = 17) :
    a 1 = 2 ∧ a 2 = 8 ∧ q 1 = 1 ∧ q 2 = 16 ∧
      r 1 = 0 ∧ r 2 = 18 ∧ s 1 = 10 ∧ s 2 = 8 ∧
      carry a 3 = 0 ∧ carry a ((T+2)-3) = 1 ∧
      (t 1 = 8 ∨ t 1 = 17) := by
  obtain ⟨ha1, hq1, hr1, hs1, haH2, hrH2, hsH2, hqH1, htOne⟩ :=
    first_column t s r q a b T hT ht hs hr hq ha hb
      htG hsNG hrNG hqG haNG hts hsr hrq hqa hab hHeads hbOne
  obtain ⟨ht0, hs0, hr0, hq0, ha0, hb0⟩ := hHeads
  have haL2 : carry a 2 = 0 := by simp [carry, ha0, ha1]
  have hqL2 : carry q 2 = 0 := by simp [carry, hq0, hq1]
  have hrL2 : carry r 2 = 0 := by simp [carry, hr0, hr1]
  have hsL2 : carry s 2 = 1 := by simp [carry, hs0, hs1]
  obtain ⟨ha2B, haH3B, haBack2, haE2⟩ :=
    ng_cell a (T+2) 2 ha haNG (by omega)
  change carry a ((T+2)-3) ≤ 1 at haH3B
  change carry a ((T+2)-2) =
    (a 2+carry a ((T+2)-3))/10 at haBack2
  change nextColumns a (T+2) 2 =
    (a 2+carry a 2)%10+(a 2+carry a ((T+2)-3))%10 at haE2
  rw [haH2] at haBack2
  rw [hab 2 (by omega), hbTwo, haL2] at haE2
  have haTwo : a 2 = 8 ∧ carry a ((T+2)-3) = 1 := by omega
  obtain ⟨ha2, haH3⟩ := haTwo
  obtain ⟨hq2B, hqH2B, hqH3B, hqBack2, hqE2⟩ :=
    g_cell q (T+1) 2 hq hqG (by decide) (by omega)
  change carry q ((T+1)-3) ≤ 1 at hqH3B
  change carry q ((T+1)-2) =
    (q 2+carry q ((T+1)-3))/10 at hqBack2
  change nextColumns q (T+1) 2 =
    (q 2+carry q 2)%10+(q 1+carry q ((T+1)-2))%10 at hqE2
  rw [hqa 2 (by omega), ha2, hqL2, hq1] at hqE2
  obtain ⟨hr2B, hrH3B, hrBack2, hrE2⟩ :=
    ng_cell r (T+1) 2 hr hrNG (by omega)
  change carry r ((T+1)-3) ≤ 1 at hrH3B
  change carry r ((T+1)-2) =
    (r 2+carry r ((T+1)-3))/10 at hrBack2
  change nextColumns r (T+1) 2 =
    (r 2+carry r 2)%10+(r 2+carry r ((T+1)-3))%10 at hrE2
  rw [hrH2] at hrBack2
  rw [hrq 2 (by omega), hrL2] at hrE2
  obtain ⟨hs2B, hsH3B, hsBack2, hsE2⟩ :=
    ng_cell s (T+1) 2 hs hsNG (by omega)
  change carry s ((T+1)-3) ≤ 1 at hsH3B
  change carry s ((T+1)-2) =
    (s 2+carry s ((T+1)-3))/10 at hsBack2
  change nextColumns s (T+1) 2 =
    (s 2+carry s 2)%10+(s 2+carry s ((T+1)-3))%10 at hsE2
  rw [hsH2] at hsBack2
  rw [hsr 2 (by omega), hsL2] at hsE2
  obtain ⟨_, htH2B, _, _, htE2⟩ :=
    g_cell t T 2 ht htG (by decide) (by omega)
  change nextColumns t T 2 =
    (t 2+carry t 2)%10+(t 1+carry t (T-2))%10 at htE2
  rw [hts 2 (by omega)] at htE2
  have hsTwoLower : 7 ≤ s 2 := by
    rcases htOne with ht1 | ht1
    · rw [ht1] at htE2
      omega
    · rw [ht1] at htE2
      omega
  have hqH2 : carry q ((T+1)-2) = 1 := by
    by_cases ho : carry q ((T+1)-2) = 1
    · exact ho
    · have hz : carry q ((T+1)-2) = 0 := by omega
      rw [hz] at hqBack2 hqE2
      have hq2Seven : q 2 = 7 := by omega
      have hr2Thirteen : r 2 = 13 := by omega
      have hs2Six : s 2 = 6 := by omega
      omega
  rw [hqH2] at hqBack2 hqE2
  have hq2 : q 2 = 16 := by omega
  have hr2 : r 2 = 18 := by omega
  have hs2 : s 2 = 8 := by omega
  have haL3 : carry a 3 = 0 := by simp [carry, ha0, ha1, ha2]
  exact ⟨ha1, ha2, hq1, hq2, hr1, hr2, hs1, hs2, haL3, haH3, htOne⟩

theorem second_growth_fourteen_impossible
    (t s r q a b : Nat → Nat) (T : Nat) (hT : 3 ≤ T)
    (ht : Admissible T t)
    (hs : Admissible (T+1) s) (hr : Admissible (T+1) r)
    (hq : Admissible (T+1) q)
    (ha : Admissible (T+2) a) (hb : Admissible (T+2) b)
    (htG : carry t T = 1) (hsNG : carry s (T+1) = 0)
    (hrNG : carry r (T+1) = 0) (hqG : carry q (T+1) = 1)
    (haNG : carry a (T+2) = 0)
    (hts : ∀ i, i < T+1 → nextColumns t T i = s i)
    (hsr : ∀ i, i < T+1 → nextColumns s (T+1) i = r i)
    (hrq : ∀ i, i < T+1 → nextColumns r (T+1) i = q i)
    (hqa : ∀ i, i < T+2 → nextColumns q (T+1) i = a i)
    (hab : ∀ i, i < T+2 → nextColumns a (T+2) i = b i)
    (hHeads : t 0 = 11 ∧ s 0 = 2 ∧ r 0 = 5 ∧
      q 0 = 10 ∧ a 0 = 1 ∧ b 0 = 2)
    (hbOne : b 1 = 4)
    (hbTwo : b 2 = 17) (hbThree : b 3 = 14) : False := by
  obtain ⟨ha1, ha2, hq1, hq2, hr1, hr2, hs1, hs2, haL3, haH3, htOne⟩ :=
    second_growth_prefix t s r q a b T hT ht hs hr hq ha hb
      htG hsNG hrNG hqG haNG hts hsr hrq hqa hab hHeads hbOne hbTwo
  obtain ⟨ha3B, haH4B, haBack3, haE3⟩ :=
    ng_cell a (T+2) 3 ha haNG (by omega)
  change carry a ((T+2)-4) ≤ 1 at haH4B
  change carry a ((T+2)-3) =
    (a 3+carry a ((T+2)-4))/10 at haBack3
  change nextColumns a (T+2) 3 =
    (a 3+carry a 3)%10+(a 3+carry a ((T+2)-4))%10 at haE3
  rw [haH3] at haBack3
  rw [hab 3 (by omega), hbThree, haL3] at haE3
  have ha3 : a 3 = 17 := by omega
  obtain ⟨_, hqH3B, _, _, hqE3⟩ :=
    g_cell q (T+1) 3 hq hqG (by decide) (by omega)
  change nextColumns q (T+1) 3 =
    (q 3+carry q 3)%10+(q 2+carry q ((T+1)-3))%10 at hqE3
  rw [hqa 3 (by omega), ha3, hq2] at hqE3
  have hDigit : (q 3+carry q 3)%10 < 10 := Nat.mod_lt _ (by decide)
  omega

theorem second_growth_eleven_impossible
    (t s r q a b : Nat → Nat) (T : Nat) (hT : 3 ≤ T)
    (ht : Admissible T t)
    (hs : Admissible (T+1) s) (hr : Admissible (T+1) r)
    (hq : Admissible (T+1) q)
    (ha : Admissible (T+2) a) (hb : Admissible (T+2) b)
    (htG : carry t T = 1) (hsNG : carry s (T+1) = 0)
    (hrNG : carry r (T+1) = 0) (hqG : carry q (T+1) = 1)
    (haNG : carry a (T+2) = 0)
    (hts : ∀ i, i < T+1 → nextColumns t T i = s i)
    (hsr : ∀ i, i < T+1 → nextColumns s (T+1) i = r i)
    (hrq : ∀ i, i < T+1 → nextColumns r (T+1) i = q i)
    (hqa : ∀ i, i < T+2 → nextColumns q (T+1) i = a i)
    (hab : ∀ i, i < T+2 → nextColumns a (T+2) i = b i)
    (hHeads : t 0 = 11 ∧ s 0 = 2 ∧ r 0 = 5 ∧
      q 0 = 10 ∧ a 0 = 1 ∧ b 0 = 2)
    (hbOne : b 1 = 4)
    (hbTwo : b 2 = 17) (hbThree : b 3 = 11) : False := by
  obtain ⟨ha1, ha2, hq1, hq2, hr1, hr2, hs1, hs2, haL3, haH3, htOne⟩ :=
    second_growth_prefix t s r q a b T hT ht hs hr hq ha hb
      htG hsNG hrNG hqG haNG hts hsr hrq hqa hab hHeads hbOne hbTwo
  obtain ⟨ht0, hs0, hr0, hq0, ha0, hb0⟩ := hHeads
  have hqL3 : carry q 3 = 1 := by simp [carry, hq0, hq1, hq2]
  have hrL2 : carry r 2 = 0 := by simp [carry, hr0, hr1]
  have hrL3 : carry r 3 = 1 := by simp [carry, hr0, hr1, hr2]
  have hsL2 : carry s 2 = 1 := by simp [carry, hs0, hs1]
  have hsL3 : carry s 3 = 0 := by simp [carry, hs0, hs1, hs2]
  obtain ⟨ht2B, htH2B, htH3B, htBack2, htE2⟩ :=
    g_cell t T 2 ht htG (by decide) (by omega)
  change carry t (T-3) ≤ 1 at htH3B
  change carry t (T-2) = (t 2+carry t (T-3))/10 at htBack2
  change nextColumns t T 2 =
    (t 2+carry t 2)%10+(t 1+carry t (T-2))%10 at htE2
  rw [hts 2 (by omega), hs2] at htE2
  have htTwo : t 2 = 0 ∨ (t 2 = 9 ∧ carry t (T-3) = 1) := by
    rcases htOne with ht1 | ht1
    · have htL2 : carry t 2 = 0 := by simp [carry, ht0, ht1]
      rw [ht1, htL2] at htE2
      exact Or.inl (eight_delay_zero (t 2) (carry t (T-2))
        (carry t (T-3)) ht2B htH2B htH3B htBack2 htE2)
    · have htL2 : carry t 2 = 1 := by simp [carry, ht0, ht1]
      rw [ht1, htL2] at htE2
      by_cases hz : carry t (T-2) = 0
      · rw [hz] at htBack2 htE2
        exact Or.inl (by omega)
      · have ho : carry t (T-2) = 1 := by omega
        rw [ho] at htBack2 htE2
        exact Or.inr ⟨by omega, by omega⟩
  obtain ⟨_, hrH3B, _, hrE2⟩ :=
    ng_cell r (T+1) 2 hr hrNG (by omega)
  change carry r ((T+1)-3) ≤ 1 at hrH3B
  change nextColumns r (T+1) 2 =
    (r 2+carry r 2)%10+(r 2+carry r ((T+1)-3))%10 at hrE2
  rw [hrq 2 (by omega), hq2, hr2, hrL2] at hrE2
  have hrH3 : carry r ((T+1)-3) = 0 := by omega
  obtain ⟨_, hsH3B, _, hsE2⟩ :=
    ng_cell s (T+1) 2 hs hsNG (by omega)
  change carry s ((T+1)-3) ≤ 1 at hsH3B
  change nextColumns s (T+1) 2 =
    (s 2+carry s 2)%10+(s 2+carry s ((T+1)-3))%10 at hsE2
  rw [hsr 2 (by omega), hr2, hs2, hsL2] at hsE2
  have hsH3 : carry s ((T+1)-3) = 1 := by omega
  obtain ⟨ha3B, haH4B, haBack3, haE3⟩ :=
    ng_cell a (T+2) 3 ha haNG (by omega)
  change carry a ((T+2)-4) ≤ 1 at haH4B
  change carry a ((T+2)-3) =
    (a 3+carry a ((T+2)-4))/10 at haBack3
  change nextColumns a (T+2) 3 =
    (a 3+carry a 3)%10+(a 3+carry a ((T+2)-4))%10 at haE3
  rw [haH3] at haBack3
  rw [hab 3 (by omega), hbThree, haL3] at haE3
  have ha3 : a 3 = 15 := by omega
  obtain ⟨hq3B, hqH3B, hqH4B, hqBack3, hqE3⟩ :=
    g_cell q (T+1) 3 hq hqG (by decide) (by omega)
  change carry q ((T+1)-4) ≤ 1 at hqH4B
  change carry q ((T+1)-3) =
    (q 3+carry q ((T+1)-4))/10 at hqBack3
  change nextColumns q (T+1) 3 =
    (q 3+carry q 3)%10+(q 2+carry q ((T+1)-3))%10 at hqE3
  rw [hqa 3 (by omega), ha3, hq2, hqL3] at hqE3
  obtain ⟨hr3B, hrH4B, hrBack3, hrE3⟩ :=
    ng_cell r (T+1) 3 hr hrNG (by omega)
  change carry r ((T+1)-4) ≤ 1 at hrH4B
  change carry r ((T+1)-3) =
    (r 3+carry r ((T+1)-4))/10 at hrBack3
  change nextColumns r (T+1) 3 =
    (r 3+carry r 3)%10+(r 3+carry r ((T+1)-4))%10 at hrE3
  rw [hrH3] at hrBack3
  rw [hrq 3 (by omega), hrL3] at hrE3
  obtain ⟨hs3B, hsH4B, hsBack3, hsE3⟩ :=
    ng_cell s (T+1) 3 hs hsNG (by omega)
  change carry s ((T+1)-4) ≤ 1 at hsH4B
  change carry s ((T+1)-3) =
    (s 3+carry s ((T+1)-4))/10 at hsBack3
  change nextColumns s (T+1) 3 =
    (s 3+carry s 3)%10+(s 3+carry s ((T+1)-4))%10 at hsE3
  rw [hsH3] at hsBack3
  rw [hsr 3 (by omega), hsL3] at hsE3
  have hsThreeLower : 11 ≤ s 3 := by
    by_cases hz : carry q ((T+1)-3) = 0
    · rw [hz] at hqBack3 hqE3
      have hq3Eight : q 3 = 8 := by omega
      have hr3Three : r 3 = 3 := by omega
      have hs3Eleven : s 3 = 11 := by omega
      omega
    · have ho : carry q ((T+1)-3) = 1 := by omega
      rw [ho] at hqBack3 hqE3
      have hq3Seventeen : q 3 = 17 := by omega
      have hr3Eight : r 3 = 8 := by omega
      have hs3Fourteen : s 3 = 14 := by omega
      omega
  have hsThreeUpper : s 3 ≤ 10 := by
    by_cases hBig : 4 ≤ T
    · obtain ⟨_, htH3B', _, _, htE3⟩ :=
        g_cell t T 3 ht htG (by decide) (by omega)
      change nextColumns t T 3 =
        (t 3+carry t 3)%10+(t 2+carry t (T-3))%10 at htE3
      rw [hts 3 (by omega)] at htE3
      have hDigit : (t 3+carry t 3)%10 < 10 := Nat.mod_lt _ (by decide)
      rcases htTwo with ht2 | ⟨ht2, htH3⟩
      · rw [ht2] at htE3
        omega
      · rw [ht2, htH3] at htE3
        omega
    · have hTThree : T = 3 := by omega
      have hSym := hs.2.2.2.1 3 (by omega)
      have hidx : (T+1)-1-3 = 0 := by omega
      rw [hidx, hs0] at hSym
      omega
  omega

#print axioms second_growth_prefix
#print axioms second_growth_fourteen_impossible
#print axioms second_growth_eleven_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapOuterFiveSecondGrowth
