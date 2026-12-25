import P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceExitLift

/-!
Necessary actual profiles at an even original-source centre.
The first-exit witness and every inherited conclusion remain unchanged.
The literal central word was already present in earlier finite data; this
module concerns its source phase and its shared physical carry history.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenSourceCentre

open DecimalDigits FoldedDecimal
open ZeroGapMarkerState21NineStrip (State21Ports)
open ZeroGapMarkerState21SourceExitLift (SourceExitSupport)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Four literal central coefficients in each of the SAME four rows. -/
def EvenSourceCentreProfile (e : Nat → Nat) (N v : Nat) : Prop :=
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  (e v = 17 ∧ e (v+1) = 11 ∧ e (v+2) = 11 ∧ e (v+3) = 17) ∧
  (h v = 15 ∧ h (v+1) = 4 ∧ h (v+2) = 4 ∧ h (v+3) = 15) ∧
  (k v = 10 ∧ k (v+1) = 9 ∧ k (v+2) = 9 ∧ k (v+3) = 10) ∧
  (m v = 1 ∧ m (v+1) = 0 ∧ m (v+2) = 0 ∧ m (v+3) = 1)

private def pairOuter (A C : Nat) : Nat :=
  A%10 + (A + (C + (C+A/10)/10)/10)%10

private def pairInner (A C : Nat) : Nat :=
  (C+A/10)%10 + (C+(C+A/10)/10)%10

private theorem even_four_indices (N v : Nat) (hN : N = 2*v+4) :
    v < N ∧ v+1 < N ∧ v+2 < N ∧ v+3 < N ∧
      N-1-v = v+3 ∧ N-1-(v+1) = v+2 := by
  omega

/-- The reflected inlet is the SAME carry at v+3, computed through both
middle columns. No independent edge or guessed carry is introduced. -/
private theorem actual_even_pair
    (q : Nat → Nat) (N v : Nat) (hN : N = 2*v+4)
    (ha : Admissible N q) (hc : carry q N = 0)
    (hlo : carry q v = 0) :
    nextColumns q N v = pairOuter (q v) (q (v+1)) ∧
      nextColumns q N (v+1) = pairInner (q v) (q (v+1)) := by
  obtain ⟨hv, hv1, _, _, hmirror0, hmirror1⟩ := even_four_indices N v hN
  have hmiddle : q (v+2) = q (v+1) := by
    have hs := ha.2.2.2.1 (v+1) hv1
    rw [hmirror1] at hs
    exact hs.symm
  have hp : carry q (v+1) = q v/10 := by
    change (q v+carry q v)/10 = q v/10
    rw [hlo, Nat.add_zero]
  have hd : carry q (v+2) = (q (v+1)+q v/10)/10 := by
    change (q (v+1)+carry q (v+1))/10 = (q (v+1)+q v/10)/10
    rw [hp]
  have hb : carry q (v+3) =
      (q (v+1)+(q (v+1)+q v/10)/10)/10 := by
    change (q (v+2)+carry q (v+2))/10 =
      (q (v+1)+(q (v+1)+q v/10)/10)/10
    rw [hmiddle, hd]
  have hout := folded_emission_no_overflow q N v hv ha.2.2.2.1 hc
  rw [hmirror0, hlo, hb, Nat.add_zero] at hout
  have hinner := folded_emission_no_overflow q N (v+1) hv1 ha.2.2.2.1 hc
  rw [hmirror1, hp, hd] at hinner
  exact ⟨hout, hinner⟩

private theorem four_from_pair
    (q : Nat → Nat) (N v A C : Nat) (hN : N = 2*v+4)
    (ha : Admissible N q) (hA : q v = A) (hC : q (v+1) = C) :
    q v = A ∧ q (v+1) = C ∧ q (v+2) = C ∧ q (v+3) = A := by
  obtain ⟨hv, hv1, _, _, hmirror0, hmirror1⟩ := even_four_indices N v hN
  have hs0 := ha.2.2.2.1 v hv
  have hs1 := ha.2.2.2.1 (v+1) hv1
  rw [hmirror0, hA] at hs0
  rw [hmirror1, hC] at hs1
  exact ⟨hA, hC, hs1.symm, hs0.symm⟩

private theorem add_eq_sub (a b c : Nat) (h : a+b = c) :
    a = c-b := by
  omega

private theorem small_value_contradiction (a b : Nat)
    (hsmall : a ≤ 9) (he : a = b) (hlarge : 9 < b) : False := by
  omega

/-- The source coupling selects one necessary four-column profile of the
SAME three nongrowth steps. The conclusion is not a realization claim. -/
theorem physical_state21_even_source_centre_profile
    (e : Nat → Nat) (N v r G : Nat)
    (hN : N = 2*v+4) (ha : Admissible N e)
    (hp : State21Ports e N v)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (hr : r = 4 ∨ r = 5) (hG : G = 4 ∨ G = 7 ∨ G = 8)
    (houter : e v = G+10) (hcouple : e (v+1)+2*r = 3*G) :
    r = 5 ∧ G = 7 ∧ EvenSourceCentreProfile e N v := by
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  have hcH : carry h N = 0 := hc1
  have hcK : carry k N = 0 := hc2
  have haH : Admissible N h := by
    simpa only [nextWidth, hc0, if_true] using
      NormalizationBridge.admissible_next e N ha
  have haK : Admissible N k := by
    simpa only [nextWidth, hcH, if_true] using
      NormalizationBridge.admissible_next h N haH
  have haM : Admissible N m := by
    simpa only [nextWidth, hcK, if_true] using
      NormalizationBridge.admissible_next k N haK
  have hloE : carry e v = 0 := hp.1
  have hloH : carry h v = 0 := hp.2.1
  have hloK : carry k v = 0 := hp.2.2.1
  obtain ⟨hv, hv1, _, _, _, _⟩ := even_four_indices N v hN
  have hm0 : m v ≤ 9 := hsmall v hv
  have hm1 : m (v+1) ≤ 9 := hsmall (v+1) hv1
  have hinner : e (v+1) = 3*G-2*r :=
    add_eq_sub (e (v+1)) (2*r) (3*G) hcouple
  have eh := actual_even_pair e N v hN ha hc0 hloE
  change h v = pairOuter (e v) (e (v+1)) ∧
    h (v+1) = pairInner (e v) (e (v+1)) at eh
  rw [houter, hinner] at eh
  have hk := actual_even_pair h N v hN haH hcH hloH
  change k v = pairOuter (h v) (h (v+1)) ∧
    k (v+1) = pairInner (h v) (h (v+1)) at hk
  rw [eh.1, eh.2] at hk
  have km := actual_even_pair k N v hN haK hcK hloK
  change m v = pairOuter (k v) (k (v+1)) ∧
    m (v+1) = pairInner (k v) (k (v+1)) at km
  rw [hk.1, hk.2] at km
  rcases hr with rfl | rfl
  · rcases hG with rfl | rfl | rfl
    · change m v = 13 ∧ m (v+1) = 18 at km
      exact False.elim (small_value_contradiction (m v) 13 hm0 km.1 (by decide))
    · change m v = 1 ∧ m (v+1) = 16 at km
      exact False.elim (small_value_contradiction (m (v+1)) 16 hm1 km.2 (by decide))
    · change m v = 11 ∧ m (v+1) = 2 at km
      exact False.elim (small_value_contradiction (m v) 11 hm0 km.1 (by decide))
  · rcases hG with rfl | rfl | rfl
    · change m v = 13 ∧ m (v+1) = 2 at km
      exact False.elim (small_value_contradiction (m v) 13 hm0 km.1 (by decide))
    · change h v = 15 ∧ h (v+1) = 4 at eh
      change k v = 10 ∧ k (v+1) = 9 at hk
      change m v = 1 ∧ m (v+1) = 0 at km
      refine ⟨rfl, rfl, ?_⟩
      exact ⟨four_from_pair e N v 17 11 hN ha houter hinner,
        four_from_pair h N v 15 4 hN haH eh.1 eh.2,
        four_from_pair k N v 10 9 hN haK hk.1 hk.2,
        four_from_pair m N v 1 0 hN haM km.1 km.2⟩
    · change m v = 10 ∧ m (v+1) = 5 at km
      exact False.elim (small_value_contradiction (m v) 10 hm0 km.1 (by decide))

private theorem source_middle_indices (L v : Nat) (hL : L = 2*v+2) :
    v < L ∧ v+1 < L ∧ L-1-v = v+1 ∧
      L-v = v+2 ∧ L = 2*(v+1) := by
  omega

private theorem middle_carry_stable (B a : Nat)
    (hB : B ≤ 18) (ha : a ≤ 1) :
    (B+(B+a)/10)/10 = (B+a)/10 := by
  omega

private theorem exit_value_small (G : Nat) (hG : G = 4 ∨ G = 7 ∨ G = 8) :
    G ≤ 8 := by
  omega

private theorem source_middle_arithmetic (T G B r d o : Nat)
    (hr : r = 4 ∨ r = 5) (hG : G ≤ 8)
    (he : G+10*d = B+r+d) (ho : o+10*d = B+d)
    (hT : T = 2*o) :
    T+2*r = 2*G ∧ T ≤ 8 := by
  omega

/-- Only the actual RIGHT source-middle digit enters even_center_overflow.
The accepted source-exit equation already accounts for the delayed column;
in particular no false formula pairing q_v with q_(v+1) is used for g_v. -/
private theorem actual_source_middle
    (q : Nat → Nat) (L v r : Nat)
    (ha : Admissible L q) (hL : L = 2*v+2)
    (hc : carry q L = 1) (hr : r = 4 ∨ r = 5)
    (hG : nextColumns q L v = 4 ∨
      nextColumns q L v = 7 ∨ nextColumns q L v = 8)
    (he : nextColumns q L v+10*carry q (v+1) =
      q v+r+carry q (L-v)) :
    nextColumns q L (v+1)+2*r = 2*nextColumns q L v ∧
      nextColumns q L (v+1) ≤ 8 := by
  obtain ⟨hv, hv1, hreflect, hback, hLeven⟩ := source_middle_indices L v hL
  have hpair : q (v+1) = q v := by
    have hs := ha.2.2.2.1 v hv
    rw [hreflect] at hs
    exact hs.symm
  have hd : carry q (v+1) = (q v+carry q v)/10 := rfl
  have hab : carry q v ≤ 1 :=
    carry_bounded q L ha.2.2.1 v (Nat.le_of_lt hv)
  have hb : carry q (L-v) = carry q (v+1) := by
    rw [hback]
    change (q (v+1)+carry q (v+1))/10 = carry q (v+1)
    rw [hpair, hd]
    exact middle_carry_stable (q v) (carry q v) (ha.2.2.1 v hv) hab
  have hbNext : carry q (v+2) = carry q (v+1) := by
    simpa only [hback] using hb
  have ho := column_equation q (v+1)
  change DecimalDigits.output q (v+1)+10*carry q (v+2) =
    q (v+1)+carry q (v+1) at ho
  rw [hpair, hbNext] at ho
  have hcEven : carry q (2*(v+1)) = 1 := by
    simpa only [hLeven] using hc
  have hmid := even_center_overflow q (v+1) hcEven
  have hT : nextColumns q L (v+1) = 2*DecimalDigits.output q (v+1) := by
    simpa only [← hLeven, extended, if_pos hv1] using hmid
  have he' : nextColumns q L v+10*carry q (v+1) =
      q v+r+carry q (v+1) := by
    simpa only [hb] using he
  exact source_middle_arithmetic (nextColumns q L (v+1))
    (nextColumns q L v) (q v) r (carry q (v+1))
    (DecimalDigits.output q (v+1)) hr
    (exit_value_small (nextColumns q L v) hG) he' ho hT

private theorem odd_growth_indices (W v : Nat) (hW : W = 2*v+3) :
    v+1 < W ∧ v+2 < W ∧ W-1-(v+2) = v ∧
      W-(v+1) = v+2 := by
  omega

/-- The small actual g centre advances its zero incoming carry to zero.
The second growth then adds that centre to the reflected actual g_v. -/
private theorem actual_odd_growth_middle
    (g : Nat → Nat) (W v : Nat)
    (ha : Admissible W g) (hW : W = 2*v+3)
    (hc : carry g W = 1) (hlo : carry g (v+1) = 0)
    (hG : g v ≤ 8) (hT : g (v+1) ≤ 8) :
    nextColumns g W (v+1) = g (v+1)+g v := by
  obtain ⟨hv1, hv2, hreflect, hback⟩ := odd_growth_indices W v hW
  have hpair : g (v+2) = g v := by
    simpa only [hreflect] using ha.2.2.2.1 (v+2) hv2
  have hTlt : g (v+1) < 10 := Nat.lt_of_le_of_lt hT (by decide)
  have hGlt : g v < 10 := Nat.lt_of_le_of_lt hG (by decide)
  have hcNext : carry g (v+2) = 0 := by
    change (g (v+1)+carry g (v+1))/10 = 0
    rw [hlo, Nat.add_zero]
    exact Nat.div_eq_of_lt hTlt
  have hext : extended g W (v+2) = g v := by
    simp only [extended, if_pos hv2, DecimalDigits.output,
      hpair, hcNext, Nat.add_zero, Nat.mod_eq_of_lt hGlt]
  have he := folded_emission_overflow g W (v+1) hv1 hc
  simpa only [hback, hlo, Nat.add_zero, Nat.mod_eq_of_lt hTlt, hext] using he

private theorem growth_middle_coupling (C T G r : Nat)
    (hC : C = T+G) (hT : T+2*r = 2*G) :
    C+2*r = 3*G := by
  omega

private theorem five_seven_source_support (B a b d : Nat)
    (hs : SourceExitSupport 5 7 B a b d) :
    B = 2 ∨ B = 11 := by
  unfold SourceExitSupport at hs
  rcases hs with h44 | h47 | h48 | h54 | h57 | h58
  · exact False.elim ((by decide : ¬ (5 : Nat) = 4) h44.1)
  · exact False.elim ((by decide : ¬ (5 : Nat) = 4) h47.1)
  · exact False.elim ((by decide : ¬ (5 : Nat) = 4) h48.1)
  · exact False.elim ((by decide : ¬ (7 : Nat) = 4) h54.2.1)
  · rcases h57.2.2 with h2 | h11
    · exact Or.inl h2.1
    · exact Or.inr h11.1
  · exact False.elim ((by decide : ¬ (7 : Nat) = 8) h58.2.1)

private theorem residue_five_odd (t : Nat)
    (h : (if t%2 = 0 then 4 else 5) = 5) :
    t%2 = 1 := by
  have hm : t%2 < 2 := Nat.mod_lt t (by decide)
  by_cases hz : t%2 = 0
  · rw [if_pos hz] at h
    exact False.elim ((by decide : ¬ (4 : Nat) = 5) h)
  · omega

private theorem six_implies_five (j : Nat) (hj : 6 ≤ j) : 5 ≤ j := by
  omega

/-- Preserve every inherited first-exit conclusion for the SAME v.
At an even source middle pair, the source phase is odd, the middle
coefficient is2 or11, and the four actual central rows are fixed. -/
theorem physical_four_marker_even_source_centre_exit
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hfour : q j = 4) :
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
        (q v = 2 ∨ q v = 11) ∧ EvenSourceCentreProfile e N v) := by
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
  intro hc0 hc1 hc2 hsmall hEfour
  obtain ⟨v, huv, hbound, hnine, hstrip, hports, houtputs, hlabels,
      hgstrip, hgports, hqstrip, hgdata, hqmatch, hsource, hsupport⟩ :=
    ZeroGapMarkerState21SourceExitLift.physical_four_marker_source_exit_lift
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour hc0 hc1 hc2 hsmall hEfour
  change (∀ i, j+2 ≤ i → i ≤ v → State21Ports e N i) at hports
  change carry g (v+1) = 0 ∧ e v = g v+10 ∧
    (g v = 4 ∨ g v = 7 ∨ g v = 8) at hgdata
  change g v+10*carry q (v+1) =
    q v+(if (v-1-j)%2 = 0 then 4 else 5)+carry q (L-v) at hsource
  change SourceExitSupport (if (v-1-j)%2 = 0 then 4 else 5)
    (g v) (q v) (carry q v) (carry q (L-v)) (carry q (v+1)) at hsupport
  have hcentre :
      L = 2*v+2 → (v-1-j)%2 = 1 ∧
        (q v = 2 ∨ q v = 11) ∧ EvenSourceCentreProfile e N v := by
    intro hL
    let r := if (v-1-j)%2 = 0 then 4 else 5
    have hr : r = 4 ∨ r = 5 := by
      by_cases ht : (v-1-j)%2 = 0
      · exact Or.inl (if_pos ht)
      · exact Or.inr (if_neg ht)
    obtain ⟨hcq, hW, _, hcg, hN, _, _, _, _, _, _, _, _⟩ :=
      ZeroGapMarkerSecondGrowth.first_marker_two_step_output
        q L j ha h0 h1 h2 h3 (six_implies_five j hj0) hj hx hpre
    change W = L+1 at hW
    change carry g W = 1 at hcg
    change N = L+2 at hN
    have hWcentre : W = 2*v+3 := by
      simpa only [hL, Nat.add_assoc] using hW
    have hNcentre : N = 2*v+4 := by
      simpa only [hL, Nat.add_assoc] using hN
    have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
    have ea : Admissible N e := NormalizationBridge.admissible_next g W ga
    have hmiddle : g (v+1)+2*r = 2*g v ∧ g (v+1) ≤ 8 :=
      actual_source_middle q L v r ha hL hcq hr hgdata.2.2 hsource
    have hC : e (v+1) = g (v+1)+g v :=
      actual_odd_growth_middle g W v ga hWcentre hcg hgdata.1
        (exit_value_small (g v) hgdata.2.2) hmiddle.2
    have hcouple : e (v+1)+2*r = 3*g v :=
      growth_middle_coupling (e (v+1)) (g (v+1)) (g v) r hC hmiddle.1
    have hprofile : r = 5 ∧ g v = 7 ∧ EvenSourceCentreProfile e N v :=
      physical_state21_even_source_centre_profile e N v r (g v)
        hNcentre ea (hports v huv (Nat.le_refl v))
        hc0 hc1 hc2 hsmall hr hgdata.2.2 hgdata.2.1 hcouple
    have hphase : (v-1-j)%2 = 1 :=
      residue_five_odd (v-1-j) hprofile.1
    have hs : SourceExitSupport r (g v) (q v)
        (carry q v) (carry q (L-v)) (carry q (v+1)) := hsupport
    rw [hprofile.1, hprofile.2.1] at hs
    exact ⟨hphase, five_seven_source_support (q v)
      (carry q v) (carry q (L-v)) (carry q (v+1)) hs, hprofile.2.2⟩
  exact ⟨v, huv, hbound, hnine, hstrip, hports, houtputs, hlabels,
    hgstrip, hgports, hqstrip, hgdata, hqmatch, hsource, hsupport, hcentre⟩

#print axioms physical_state21_even_source_centre_profile
#print axioms physical_four_marker_even_source_centre_exit

end P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenSourceCentre
