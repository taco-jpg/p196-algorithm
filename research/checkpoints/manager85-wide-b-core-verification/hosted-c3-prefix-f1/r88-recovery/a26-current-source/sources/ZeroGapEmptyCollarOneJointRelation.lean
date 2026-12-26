import P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification

/-!
SOURCE_ONLY: necessary joint correlations for the surviving empty-collar marker1.
All rows are literal successors of one original admissible source.
No actual196 reachability, global realization, branch exclusion, or P196 verdict.
The two-growth source bound F<=17 is essential; tail-only F<=18 is insufficient.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarOneJointRelation
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/- Exact private scalar normalization reused from accepted source2116c167. -/
private theorem scalar_emission_mod (v a b y : Nat)
    (h : y + 10*((v+a)/10 + (v+b)/10) = 2*v+a+b) :
    y = (v+a)%10 + (v+b)%10 := by
  omega

private theorem marker_one_ports_finite :
    ∀ alpha beta gamma : Fin 2,
      let H := 3+alpha.val
      let K := H%10+(H+beta.val)%10
      K%10+(K+gamma.val)%10 ≤ 9 →
        alpha.val = 1 ∧ beta.val = 1 ∧ gamma.val = 1 := by
  decide

private theorem marker_one_ports
    (H K M alpha beta gamma : Nat)
    (ha : alpha ≤ 1) (hb : beta ≤ 1) (hc : gamma ≤ 1)
    (hH : H = 3+alpha)
    (hK : K+10*(H/10+(H+beta)/10) = 2*H+beta)
    (hM : M+10*(K/10+(K+gamma)/10) = 2*K+gamma)
    (hm : M ≤ 9) :
    alpha = 1 ∧ beta = 1 ∧ gamma = 1 ∧ H = 4 ∧ K = 9 ∧ M = 9 := by
  have hk : K = H%10+(H+beta)%10 := by
    simpa only [Nat.add_zero] using scalar_emission_mod H 0 beta K
      (by simpa only [Nat.add_zero] using hK)
  have hm' : M = K%10+(K+gamma)%10 := by
    simpa only [Nat.add_zero] using scalar_emission_mod K 0 gamma M
      (by simpa only [Nat.add_zero] using hM)
  have ht := marker_one_ports_finite
    ⟨alpha, Nat.lt_succ_iff.mpr ha⟩ ⟨beta, Nat.lt_succ_iff.mpr hb⟩
    ⟨gamma, Nat.lt_succ_iff.mpr hc⟩
  dsimp only at ht
  simp only [← hH, ← hk, ← hm'] at ht
  obtain ⟨ha1, hb1, hc1⟩ := ht hm
  have hh4 : H = 4 := by omega
  have hk9 : K = 9 := by omega
  have hm9 : M = 9 := by omega
  exact ⟨ha1, hb1, hc1, hh4, hk9, hm9⟩

private theorem second_growth_one_upper
    (E G b c : Nat) (hb : b ≤ 1)
    (hc : c = (G+1)/10)
    (he : E+10*c = G+1+1+b) : E ≤ 11 := by
  omega

/- SOURCE_ONLY proof-context isolation; original mathematics remains researcher88's. -/
private theorem marker_one_adjacent_value_nine
    (E H a delta epsilon : Nat)
    (hE : E ≤ 11) (hd : delta ≤ 1) (he : epsilon ≤ 1)
    (ha : a = E/10) (hpa : (E+delta)/10 = 1)
    (hH : H+10*(a+1) = 2*E+delta)
    (hpb : (H+epsilon)/10 = 1) : E = 9 := by
  omega

private theorem marker_one_nine_bit (bit : Nat)
    (hb : bit ≤ 1) (hcarry : (9+bit)/10 = 1) : bit = 1 := by
  omega

private theorem marker_one_emit_nine (Y : Nat)
    (h : Y+10 = 19) : Y = 9 := by
  omega

private theorem one_neighbour_tail
    (E H K M a b c delta epsilon zeta : Nat)
    (hE : E ≤ 11) (hd : delta ≤ 1) (he : epsilon ≤ 1) (hz : zeta ≤ 1)
    (ha : a = E/10) (hpa : (E+delta)/10 = 1)
    (hH : H+10*(a+1) = 2*E+delta)
    (hb : b = H/10) (hpb : (H+epsilon)/10 = 1)
    (hK : K+10*(b+1) = 2*H+epsilon)
    (hc : c = K/10) (hpc : (K+zeta)/10 = 1)
    (hM : M+10*(c+1) = 2*K+zeta) :
    E = 9 ∧ H = 9 ∧ K = 9 ∧ M = 9 ∧
      delta = 1 ∧ epsilon = 1 ∧ zeta = 1 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have hE9 : E = 9 :=
    marker_one_adjacent_value_nine E H a delta epsilon hE hd he ha hpa hH hpb
  have hd1 : delta = 1 :=
    marker_one_nine_bit delta hd (by simpa only [hE9] using hpa)
  have ha0 : a = 0 := by simpa only [hE9] using ha
  have hH9 : H = 9 :=
    marker_one_emit_nine H (by simpa only [hE9, hd1, ha0] using hH)
  have he1 : epsilon = 1 :=
    marker_one_nine_bit epsilon he (by simpa only [hH9] using hpb)
  have hb0 : b = 0 := by simpa only [hH9] using hb
  have hK9 : K = 9 :=
    marker_one_emit_nine K (by simpa only [hH9, he1, hb0] using hK)
  have hz1 : zeta = 1 :=
    marker_one_nine_bit zeta hz (by simpa only [hK9] using hpc)
  have hc0 : c = 0 := by simpa only [hK9] using hc
  have hM9 : M = 9 :=
    marker_one_emit_nine M (by simpa only [hK9, hz1, hc0] using hM)
  exact ⟨hE9, hH9, hK9, hM9, hd1, he1, hz1, ha0, hb0, hc0⟩


private theorem coupled_one_source
    (A G p u r v b c : Nat)
    (hA : A ≤ 18) (hu1 : u ≤ 1) (hr : r ≤ 1) (hv : v ≤ 1) (hb1 : b ≤ 1)
    (hp : p = A/10) (hu : u = (A+r)/10)
    (hg : G+10*p = A+1+u)
    (hc : c = (G+1)/10) (hb : b = (G+v)/10)
    (he : 9+10*c = G+1+1+b) :
    G = 7 ∧ b = 0 ∧ c = 0 ∧
      ((A = 6 ∧ p = 0 ∧ u = 0) ∨ (A = 15 ∧ p = 1 ∧ u = 1)) := by
  have hG11 : G ≤ 11 := by omega
  have hG7 : G = 7 := by omega
  have hb0 : b = 0 := by omega
  have hc0 : c = 0 := by omega
  have hs : (A = 6 ∧ p = 0 ∧ u = 0) ∨ (A = 15 ∧ p = 1 ∧ u = 1) := by
    omega
  exact ⟨hG7, hb0, hc0, hs⟩

private theorem following_column_upper
    (F V v d : Nat) (hv : v ≤ 1)
    (hd : d = V/10) (hf : F+10*d = V+7+v) : F ≤ 17 := by
  omega

/-- 144 bounded tail cases, after the original source coupling supplies F<=17.
The analogous assertion with F<=18 would be false. -/
private theorem one_tail_finite :
    ∀ F : Fin 18, ∀ eta theta iota : Fin 2,
      let H := F.val%10+(F.val+eta.val)%10
      let K := H%10+(H+theta.val)%10
      (F.val+eta.val)/10 = 1 →
      (H+theta.val)/10 = 1 →
      (K+iota.val)/10 = 1 →
        F.val = 9 ∨ F.val = 14 ∨ F.val = 17 := by
  intro F eta theta iota
  dsimp only
  intro hfirst hsecond hthird
  have hF := F.isLt
  have heta := eta.isLt
  have htheta := theta.isLt
  have hiota := iota.isLt
  by_cases hsmall : F.val < 10
  · omega
  · by_cases hmiddle : F.val%10+(F.val+eta.val)%10 < 10
    · omega
    · omega


private theorem one_tail_small
    (F H K a b eta theta iota : Nat)
    (hF : F ≤ 17) (heta : eta ≤ 1) (htheta : theta ≤ 1) (hiota : iota ≤ 1)
    (ha : a = F/10) (hpa : (F+eta)/10 = 1)
    (hH : H+10*(a+1) = 2*F+eta)
    (hb : b = H/10) (hpb : (H+theta)/10 = 1)
    (hK : K+10*(b+1) = 2*H+theta)
    (hpc : (K+iota)/10 = 1) :
    F = 9 ∨ F = 14 ∨ F = 17 := by
  have hHmod : H = F%10+(F+eta)%10 := by
    simpa only [Nat.add_zero] using scalar_emission_mod F 0 eta H
      (by simpa only [ha, hpa, Nat.add_zero] using hH)
  have hKmod : K = H%10+(H+theta)%10 := by
    simpa only [Nat.add_zero] using scalar_emission_mod H 0 theta K
      (by simpa only [hb, hpb, Nat.add_zero] using hK)
  have ht := one_tail_finite
    ⟨F, Nat.lt_succ_iff.mpr hF⟩ ⟨eta, Nat.lt_succ_iff.mpr heta⟩
    ⟨theta, Nat.lt_succ_iff.mpr htheta⟩ ⟨iota, Nat.lt_succ_iff.mpr hiota⟩
  dsimp only at ht
  simp only [← hHmod, ← hKmod] at ht
  exact ht hpa hpb hpc

/- Exact accepted private physical-prefix decoder; copied provenance is recorded. -/
private theorem actual_tail_low_ports
    (e : Nat → Nat) (N : Nat) (hN : 8 ≤ N)
    (hb : ∀ i, i < N → e i ≤ 18)
    (hs : ∀ i, i < N → e i = e (N-1-i))
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hlow : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (h0 : e 0 = 1) (h1 : e 1 = 0) (h2 : e 2 = 10)
    (h3 : e 3 = 0) (h4 : e 4 = 10) :
    carry (nextColumns e N) 5 = 0 ∧
      carry (nextColumns (nextColumns e N) N) 5 = 0 := by
  let labels : Nat → P196.Agent9.InverseFibers.Symbol := fun i =>
    if hi : i < N then ⟨e i, by have h := hb i hi; omega⟩ else 0
  let states : Nat → _root_.Direct196Nongrowth.TripleProduct.ProductState := fun i =>
    if hi : i ≤ N then
      _root_.Direct196Nongrowth.TripleProductProfiles.profileState3 e N hb hc0 hc1 i hi
    else 0
  have hroot : states 0 = 0 := by
    simpa only [states, dif_pos (Nat.zero_le N)] using
      _root_.Direct196Nongrowth.TripleProductProfiles.profileState3_left e N hb hc0 hc1 hc2
  have hedge : ∀ i, i < 5 →
      _root_.Direct196Nongrowth.TripleProduct.edgeB
        (labels i) (states i) (states (i+1)) = true := by
    intro i hi
    have hiN : i < N := by omega
    simpa only [labels, dif_pos hiN, states,
      dif_pos (show i ≤ N by omega), dif_pos (show i+1 ≤ N by omega)] using
      _root_.Direct196Nongrowth.TripleProductProfiles.profile_edgeB
        e N hb hs hc0 hc1 hc2 i hiN (hlow i hiN)
  have hl0 : labels 0 = 1 := by
    apply Fin.ext
    simpa only [labels, dif_pos (show 0 < N by omega)] using h0
  have hl1 : labels 1 = 0 := by
    apply Fin.ext
    simpa only [labels, dif_pos (show 1 < N by omega)] using h1
  have hl2 : labels 2 = 10 := by
    apply Fin.ext
    simpa only [labels, dif_pos (show 2 < N by omega)] using h2
  have hl3 : labels 3 = 0 := by
    apply Fin.ext
    simpa only [labels, dif_pos (show 3 < N by omega)] using h3
  have hl4 : labels 4 = 10 := by
    apply Fin.ext
    simpa only [labels, dif_pos (show 4 < N by omega)] using h4
  obtain ⟨_, _, _, _, hp⟩ :=
    ZeroGapMarkerTripleCollar.prefix_states labels states hroot hedge hl0 hl1 hl2 hl3 hl4
  have hz :
      P196.Agent9.InverseFibers.low
        (_root_.Direct196Nongrowth.TripleProduct.second (states 5)) = 0 ∧
      P196.Agent9.InverseFibers.low
        (_root_.Direct196Nongrowth.TripleProduct.third (states 5)) = 0 := by
    unfold ZeroGapMarkerTripleCollar.PrefixTarget at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
    all_goals
      rw [hp]
      decide
  constructor
  · simpa only [states, dif_pos (show 5 ≤ N by omega),
      _root_.Direct196Nongrowth.TripleProductProfiles.profileState3,
      _root_.Direct196Nongrowth.TripleProduct.second_pack3,
      P196.Actual196NongrowthAdjacency.carryState,
      P196.Agent9.InverseFibers.low_mkState] using hz.1
  · simpa only [states, dif_pos (show 5 ≤ N by omega),
      _root_.Direct196Nongrowth.TripleProductProfiles.profileState3,
      _root_.Direct196Nongrowth.TripleProduct.third_pack3,
      P196.Actual196NongrowthAdjacency.carryState,
      P196.Agent9.InverseFibers.low_mkState] using hz.2


/-- SAME physical marker1 joint relation, with the original complete low-row premise. -/
theorem physical_empty_collar_one_joint_relation
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 12 ≤ L)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10)
    (h3 : q 3 = 9) (h4 : q 4 = 9) (hx : q 5 ≤ 8) (hx1 : q 5 = 1) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    let h := nextColumns e N
    let k := nextColumns h N
    let m := nextColumns k N
    carry e N = 0 →
    carry h N = 0 →
    carry k N = 0 →
    (∀ i, i < N → m i ≤ 9) →
    carry q L = 1 ∧ W = L+1 ∧ carry g W = 1 ∧ N = L+2 ∧
      e 6 = 9 ∧ (e 7 = 9 ∨ e 7 = 14 ∨ e 7 = 17) ∧
      carry e (N-6) = 1 ∧ carry h (N-6) = 1 ∧ carry k (N-6) = 1 ∧
      h 5 = 4 ∧ k 5 = 9 ∧ m 5 = 9 ∧
      h 6 = 9 ∧ k 6 = 9 ∧ m 6 = 9 ∧
      carry e (N-7) = 1 ∧ carry h (N-7) = 1 ∧ carry k (N-7) = 1 ∧
      g 6 = 7 ∧ carry g 7 = 0 ∧ carry g (W-6) = 0 ∧
      ((q 6 = 6 ∧ carry q 7 = 0 ∧ carry q (L-6) = 0) ∨
        (q 6 = 15 ∧ carry q 7 = 1 ∧ carry q (L-6) = 1)) := by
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
  intro hc0 hc1 hc2 hlow
  have hpre : ∀ i, 4 ≤ i → i < 5 → q i = 9 := by
    intro i hi hj
    have heq : i = 4 := by omega
    simpa only [heq] using h4
  obtain ⟨hcq, hW, qp, hcg, hNN, gp, he0, he1, he2, he3, he4, _, he5⟩ :=
    ZeroGapMarkerSecondGrowth.first_marker_two_step_output
      q L 5 ha h0 h1 h2 h3 (by decide) (by omega) hx hpre
  obtain ⟨_, _, hg5⟩ :=
    ZeroGapMarkerOutput.first_marker_output_strip
      q L 5 ha h0 h1 h2 h3 (by decide) (by omega) hx hpre
  change W = L+1 at hW
  change N = L+2 at hNN
  change carry g W = 1 at hcg
  change g 5 = q 5+10 at hg5
  change e 0 = 1 at he0
  change e 1 = 0 at he1
  change e 2 = 10 at he2
  change e 3 = 0 at he3
  change e 4 = 10 at he4
  change e 5 = q 5 at he5
  have hN : 12 ≤ N := by omega
  have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
  have ea : Admissible N e := NormalizationBridge.admissible_next g W ga
  have ha' : Admissible N h := by
    simpa only [nextWidth, hc0, if_true] using
      NormalizationBridge.admissible_next e N ea
  have ka : Admissible N k := by
    simpa only [nextWidth, hc1, if_true] using
      NormalizationBridge.admissible_next h N ha'
  have qb := carry_bounded q L ha.2.2.1
  have gb := carry_bounded g W ga.2.2.1
  have eb := carry_bounded e N ea.2.2.1
  have hb := carry_bounded h N ha'.2.2.1
  have kb := carry_bounded k N ka.2.2.1
  have qlo5 : carry q 5 = 1 := (qp 5 (by decide) (by decide)).1
  have qhi5 : carry q (L-5) = 0 := (qp 5 (by decide) (by decide)).2
  have glo5 : carry g 5 = 0 := (gp 5 (by decide) (by decide)).1
  have ghi5 : carry g (W-5) = 1 := (gp 5 (by decide) (by decide)).2
  have qlo6 : carry q 6 = 0 := by
    change (q 5 + carry q 5) / 10 = 0
    rw [qlo5]
    omega
  have glo6 : carry g 6 = 1 := by
    change (g 5 + carry g 5) / 10 = 1
    rw [glo5, hg5]
    omega
  have qlo7 : carry q 7 = q 6 / 10 := by
    change (q 6 + carry q 6) / 10 = q 6 / 10
    rw [qlo6, Nat.add_zero]
  have glo7 : carry g 7 = (g 6+1)/10 := by
    change (g 6 + carry g 6) / 10 = (g 6+1)/10
    rw [glo6]
  have qback6 : carry q (L-6) = (q 6+carry q (L-7))/10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition q L 6 (by omega) ha.2.2.2.1).2
  have gback6 : carry g (W-6) = (g 6+carry g (W-7))/10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition g W 6 (by omega) ga.2.2.2.1).2
  have gback7 : carry g (W-7) = (g 7+carry g (W-8))/10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition g W 7 (by omega) ga.2.2.2.1).2
  have eqG : g 6+10*carry q 7 = q 6+q 5+carry q (L-6) := by
    have hh := next_column_overflow_interior q L 6 (by decide) (by omega)
      ha.2.2.2.1 hcq
    have hi : L-6+1 = L-5 := by omega
    simpa only [hi, qhi5, qlo6, Nat.add_zero] using hh
  have eqV : g 7+10*(carry q 8+carry q (L-6)) =
      q 7+q 6+carry q 7+carry q (L-7) := by
    have hi : L-7+1 = L-6 := by omega
    simpa only [hi] using
      next_column_overflow_interior q L 7 (by decide) (by omega) ha.2.2.2.1 hcq
  have eqE : e 6+10*carry g 7 = g 6+q 5+1+carry g (W-6) := by
    have hh := next_column_overflow_interior g W 6 (by decide) (by omega)
      ga.2.2.2.1 hcg
    change e 6+10*(carry g 7+carry g (W-6+1)) =
      g 6+g 5+carry g 6+carry g (W-6) at hh
    have hi : W-6+1 = W-5 := by omega
    rw [hi, ghi5, glo6, hg5] at hh
    omega
  have eqF : e 7+10*(carry g 8+carry g (W-6)) =
      g 7+g 6+carry g 7+carry g (W-7) := by
    have hi : W-7+1 = W-6 := by omega
    simpa only [hi] using
      next_column_overflow_interior g W 7 (by decide) (by omega) ga.2.2.2.1 hcg
  have elo5 : carry e 5 = 1 := by simp [carry, he0, he1, he2, he3, he4]
  have elo6 : carry e 6 = 0 := by
    change (e 5+carry e 5)/10 = 0
    rw [elo5, he5]
    omega
  have ehi5 : carry e (N-5) = 0 := by
    have hh := (folded_carry_transition e N 5 (by omega) ea.2.2.2.1).2
    have hbit := eb (N-6) (by omega)
    have hh' : carry e (N-5) = (e 5+carry e (N-6))/10 := by
      simpa only [Nat.sub_sub] using hh
    rw [he5] at hh'
    omega
  obtain ⟨hlo5, klo5⟩ :=
    actual_tail_low_ports e N (by omega) ea.2.2.1 ea.2.2.2.1
      hc0 hc1 hc2 hlow he0 he1 he2 he3 he4
  have elo7 : carry e 7 = e 6/10 := by
    change (e 6+carry e 6)/10 = e 6/10
    rw [elo6, Nat.add_zero]
  have hlo6 : carry h 6 = h 5/10 := by
    change (h 5+carry h 5)/10 = h 5/10
    rw [hlo5, Nat.add_zero]
  have klo6 : carry k 6 = k 5/10 := by
    change (k 5+carry k 5)/10 = k 5/10
    rw [klo5, Nat.add_zero]
  have eback6 : carry e (N-6) =
      (e 6+carry e (N-7))/10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition e N 6 (by omega) ea.2.2.2.1).2
  have eback7 : carry e (N-7) =
      (e 7+carry e (N-8))/10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition e N 7 (by omega) ea.2.2.2.1).2
  have hback5 : carry h (N-5) =
      (h 5+carry h (N-6))/10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition h N 5 (by omega) ha'.2.2.2.1).2
  have hback6 : carry h (N-6) =
      (h 6+carry h (N-7))/10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition h N 6 (by omega) ha'.2.2.2.1).2
  have hback7 : carry h (N-7) =
      (h 7+carry h (N-8))/10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition h N 7 (by omega) ha'.2.2.2.1).2
  have kback5 : carry k (N-5) =
      (k 5+carry k (N-6))/10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition k N 5 (by omega) ka.2.2.2.1).2
  have kback6 : carry k (N-6) =
      (k 6+carry k (N-7))/10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition k N 6 (by omega) ka.2.2.2.1).2
  have kback7 : carry k (N-7) =
      (k 7+carry k (N-8))/10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition k N 7 (by omega) ka.2.2.2.1).2
  have emitH : h 5 = 2*q 5+1+carry e (N-6) := by
    have hh := next_column_no_overflow e N 5 (by omega) ea.2.2.2.1 hc0
    have hh' : h 5+10*(carry e 6+carry e (N-5)) =
        2*e 5+carry e 5+carry e (N-6) := by
      simpa only [Nat.sub_sub] using hh
    rw [elo6, ehi5, elo5, he5] at hh'
    omega
  have emitH6 : h 6+10*(carry e 7+carry e (N-6)) =
      2*e 6+carry e (N-7) := by
    simpa only [Nat.sub_sub, elo6, Nat.add_zero] using
      next_column_no_overflow e N 6 (by omega) ea.2.2.2.1 hc0
  have emitH7 : h 7+10*(carry e 8+carry e (N-7)) =
      2*e 7+carry e 7+carry e (N-8) := by
    simpa only [Nat.sub_sub] using
      next_column_no_overflow e N 7 (by omega) ea.2.2.2.1 hc0
  have emitK : k 5+10*(carry h 6+(h 5+carry h (N-6))/10) =
      2*h 5+carry h (N-6) := by
    have hh := next_column_no_overflow h N 5 (by omega) ha'.2.2.2.1 hc1
    simp only [Nat.sub_sub] at hh
    change k 5+10*(carry h 6+carry h (N-5)) =
      2*h 5+carry h 5+carry h (N-6) at hh
    change carry h 5 = 0 at hlo5
    rw [hback5, hlo5, Nat.add_zero] at hh
    exact hh
  have emitK6 : k 6+10*(carry h 7+carry h (N-6)) =
      2*h 6+carry h 6+carry h (N-7) := by
    simpa only [Nat.sub_sub] using
      next_column_no_overflow h N 6 (by omega) ha'.2.2.2.1 hc1
  have emitK7 : k 7+10*(carry h 8+carry h (N-7)) =
      2*h 7+carry h 7+carry h (N-8) := by
    simpa only [Nat.sub_sub] using
      next_column_no_overflow h N 7 (by omega) ha'.2.2.2.1 hc1
  have emitM : m 5+10*(carry k 6+(k 5+carry k (N-6))/10) =
      2*k 5+carry k (N-6) := by
    have hh := next_column_no_overflow k N 5 (by omega) ka.2.2.2.1 hc2
    simp only [Nat.sub_sub] at hh
    change m 5+10*(carry k 6+carry k (N-5)) =
      2*k 5+carry k 5+carry k (N-6) at hh
    change carry k 5 = 0 at klo5
    rw [kback5, klo5, Nat.add_zero] at hh
    exact hh
  have emitM6 : m 6+10*(carry k 7+carry k (N-6)) =
      2*k 6+carry k 6+carry k (N-7) := by
    simpa only [Nat.sub_sub] using
      next_column_no_overflow k N 6 (by omega) ka.2.2.2.1 hc2
  have emitM7 : m 7+10*(carry k 8+carry k (N-7)) =
      2*k 7+carry k 7+carry k (N-8) := by
    simpa only [Nat.sub_sub] using
      next_column_no_overflow k N 7 (by omega) ka.2.2.2.1 hc2
  obtain ⟨halpha1, hbeta1, hgamma1, hH4, hK9, hM9⟩ :=
    marker_one_ports (h 5) (k 5) (m 5)
      (carry e (N-6)) (carry h (N-6)) (carry k (N-6))
      (eb (N-6) (by omega)) (hb (N-6) (by omega)) (kb (N-6) (by omega))
      (by simpa only [hx1] using emitH)
      (by simpa only [hlo6] using emitK)
      (by simpa only [klo6] using emitM)
      (hlow 5 (by omega))
  have hlo60 : carry h 6 = 0 := by simpa only [hH4] using hlo6
  have klo60 : carry k 6 = 0 := by simpa only [hK9] using klo6
  have hE11 : e 6 ≤ 11 :=
    second_growth_one_upper (e 6) (g 6) (carry g (W-6)) (carry g 7)
      (gb (W-6) (by omega)) glo7
      (by simpa only [hx1] using eqE)
  obtain ⟨hE9, hH69, hK69, hM69, hdelta1, hepsilon1, hzeta1,
      elo70, hlo70, klo70⟩ :=
    one_neighbour_tail (e 6) (h 6) (k 6) (m 6)
      (carry e 7) (carry h 7) (carry k 7)
      (carry e (N-7)) (carry h (N-7)) (carry k (N-7))
      hE11 (eb (N-7) (by omega)) (hb (N-7) (by omega)) (kb (N-7) (by omega))
      elo7
      (by simpa only [halpha1] using eback6.symm)
      (by simpa only [halpha1] using emitH6)
      (by
        change (h 6+carry h 6)/10 = h 6/10
        rw [hlo60, Nat.add_zero])
      (by simpa only [hbeta1] using hback6.symm)
      (by simpa only [hbeta1, hlo60, Nat.add_zero] using emitK6)
      (by
        change (k 6+carry k 6)/10 = k 6/10
        rw [klo60, Nat.add_zero])
      (by simpa only [hgamma1] using kback6.symm)
      (by simpa only [hgamma1, klo60, Nat.add_zero] using emitM6)
  obtain ⟨hG7, hgback0, hgforward0, hsource⟩ :=
    coupled_one_source (q 6) (g 6) (carry q 7) (carry q (L-6))
      (carry q (L-7)) (carry g (W-7)) (carry g (W-6)) (carry g 7)
      (ha.2.2.1 6 (by omega)) (qb (L-6) (by omega))
      (qb (L-7) (by omega)) (gb (W-7) (by omega)) (gb (W-6) (by omega))
      qlo7 qback6
      (by simpa only [hx1] using eqG)
      glo7 gback6
      (by simpa only [hE9, hx1] using eqE)
  have gforward8 : carry g 8 = g 7/10 := by
    change (g 7+carry g 7)/10 = g 7/10
    rw [hgforward0, Nat.add_zero]
  have hF17 : e 7 ≤ 17 :=
    following_column_upper (e 7) (g 7) (carry g (W-7)) (carry g 8)
      (gb (W-7) (by omega)) gforward8
      (by simpa only [hG7, hgforward0, hgback0, Nat.add_zero] using eqF)
  have elo8 : carry e 8 = e 7/10 := by
    change (e 7+carry e 7)/10 = e 7/10
    rw [elo70, Nat.add_zero]
  have hlo8 : carry h 8 = h 7/10 := by
    change (h 7+carry h 7)/10 = h 7/10
    rw [hlo70, Nat.add_zero]
  have hFcases : e 7 = 9 ∨ e 7 = 14 ∨ e 7 = 17 :=
    one_tail_small (e 7) (h 7) (k 7) (carry e 8) (carry h 8)
      (carry e (N-8)) (carry h (N-8)) (carry k (N-8))
      hF17 (eb (N-8) (by omega)) (hb (N-8) (by omega)) (kb (N-8) (by omega))
      elo8
      (by simpa only [hdelta1] using eback7.symm)
      (by simpa only [hdelta1, elo70, Nat.add_zero] using emitH7)
      hlo8
      (by simpa only [hepsilon1] using hback7.symm)
      (by simpa only [hepsilon1, hlo70, Nat.add_zero] using emitK7)
      (by simpa only [hzeta1] using kback7.symm)
  exact ⟨hcq, hW, hcg, hNN, hE9, hFcases, halpha1, hbeta1, hgamma1,
    hH4, hK9, hM9, hH69, hK69, hM69, hdelta1, hepsilon1, hzeta1,
    hG7, hgforward0, hgback0, hsource⟩

#print axioms physical_empty_collar_one_joint_relation
end P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarOneJointRelation
