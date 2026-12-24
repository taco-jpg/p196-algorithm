import P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth
import P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar
import P196.Direct196Nongrowth.TripleProductProfiles

/-!
Physical coupling excludes markers 3, 6, and 8 at the empty collar.
All three nongrowth layers are literal successors of the same two-growth
source. No actual-196 reachability or graph converse is used.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification
open DecimalDigits FoldedDecimal
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem coupled_neighbours
    (x A B G V E F p t u r v w b c d : Nat)
    (hx : x ≤ 8) (hA : A ≤ 18) (hB : B ≤ 18)
    (hG : G ≤ 18) (hV : V ≤ 18)
    (hbits : p ≤ 1 ∧ t ≤ 1 ∧ u ≤ 1 ∧ r ≤ 1 ∧
      v ≤ 1 ∧ w ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1)
    (hp : p = A / 10) (ht : t = (B+p)/10)
    (hu : u = (A+r)/10)
    (hg : G+10*p = A+x+u)
    (hv : V+10*(t+u) = B+A+p+r)
    (hc : c = (G+1)/10) (hd : d = (V+c)/10)
    (hb : b = (G+v)/10) (hvv : v = (V+w)/10)
    (he : E+10*c = G+x+1+b)
    (hf : F+10*(d+b) = V+G+c+v) :
    x ≤ E ∧ (x = 6 → E ≤ 15) ∧
      (x = 3 → E = 3 → F = 9 ∨ 15 ≤ F) := by
  rcases hbits with ⟨hpb, htb, hub, hrb, hvb, hwb, hbb, hcb, hdb⟩
  clear hx hB hG hV hpb htb hwb hbb hcb hdb
  have hGx : G ≤ x+10 := by
    clear hA hrb hvb ht hu hv hc hd hb hvv he hf
    omega
  refine ⟨?_, ?_, ?_⟩
  · clear hA hub hrb hvb hp ht hu hg hv hd hb hvv hf hGx
    omega
  · intro hx6
    have hg16 : G ≤ 16 := by
      clear hA hub hrb hvb hp ht hu hg hv hc hd hb hvv he hf
      omega
    clear hA hub hrb hp ht hu hg hv hd hvv hf hGx
    omega
  · intro hx3 he3
    have hg13 : G ≤ 13 := by
      clear hA hub hrb hvb hp ht hu hg hv hc hd hb hvv he hf he3
      omega
    have hports : G = 9 ∧ b = 0 ∧ v = 0 := by
      clear hA hub hrb hp ht hu hg hv hd hvv hf hGx
      have finite_ports :
          ∀ (g : Fin 14) (v' : Fin 2),
            3+10*((g.val+1)/10) = g.val+3+1+(g.val+v'.val)/10 →
              g.val = 9 ∧ (g.val+v'.val)/10 = 0 ∧ v'.val = 0 := by
        decide
      have hh := finite_ports
        ⟨G, Nat.lt_succ_iff.mpr hg13⟩ ⟨v, Nat.lt_succ_iff.mpr hvb⟩
        (by simpa only [he3, hx3, hc, hb] using he)
      exact ⟨hh.1, hb.trans hh.2.1, hh.2.2⟩
    rcases hports with ⟨hg9, hb0, hv0⟩
    have hA' : A = 6 ∨ A = 15 := by
      clear hub hvb ht hv hc hd hb hvv he hf hGx he3 hg13 hb0 hv0
      have finite_source :
          ∀ (a : Fin 19) (r' : Fin 2),
            9+10*(a.val/10) = a.val+3+(a.val+r'.val)/10 →
              a.val = 6 ∨ a.val = 15 := by
        decide
      exact finite_source
        ⟨A, Nat.lt_succ_iff.mpr hA⟩ ⟨r, Nat.lt_succ_iff.mpr hrb⟩
        (by simpa only [hg9, hx3, hp, hu] using hg)
    have hvlo : 5 ≤ V := by
      clear hA hub hvb hg hc hd hb hvv he hf hGx hx3 he3 hg13 hg9 hb0 hv0
      rcases hA' with ha | ha <;> omega
    have hvhi : V ≤ 9 := by
      clear hA hub hrb hvb hp ht hu hg hv hc hd hb he hf hGx hx3 he3 hg13 hg9 hb0 hA' hvlo
      omega
    clear hA hub hrb hvb hp ht hu hg hv hb hvv he hGx hx3 he3 hg13 hA'
    by_cases hV9 : V = 9
    · left
      omega
    · right
      omega

private theorem scalar_emission_mod (v a b y : Nat)
    (h : y + 10*((v+a)/10 + (v+b)/10) = 2*v+a+b) :
    y = (v+a)%10 + (v+b)%10 := by
  omega

/-- Only 72 marker/bit instances; no neighbour variables occur here. -/
private theorem marker_ports_finite :
    ∀ x : Fin 9, ∀ alpha beta gamma : Fin 2,
      let H := 2*x.val+1+alpha.val
      let K := H%10+(H+beta.val)%10
      K%10+(K+gamma.val)%10 ≤ 9 →
        (x.val = 3 → alpha.val = 0 ∧ beta.val = 0) ∧
        (x.val = 6 → alpha.val = 1 ∧ beta.val = 1 ∧ gamma.val = 1) ∧
        (x.val = 8 → alpha.val = 0 ∧ beta.val = 0) := by
  decide

private theorem marker_ports_small
    (x H K M alpha beta gamma : Nat)
    (hx : x ≤ 8) (ha : alpha ≤ 1) (hb : beta ≤ 1) (hc : gamma ≤ 1)
    (hH : H = 2*x+1+alpha)
    (hK : K+10*(H/10+(H+beta)/10) = 2*H+beta)
    (hM : M+10*(K/10+(K+gamma)/10) = 2*K+gamma)
    (hm : M ≤ 9) :
    (x = 3 → alpha = 0 ∧ beta = 0) ∧
      (x = 6 → alpha = 1 ∧ beta = 1 ∧ gamma = 1) ∧
      (x = 8 → alpha = 0 ∧ beta = 0) := by
  have hk : K = H%10+(H+beta)%10 := by
    simpa only [Nat.add_zero] using scalar_emission_mod H 0 beta K
      (by simpa only [Nat.add_zero] using hK)
  have hm' : M = K%10+(K+gamma)%10 := by
    simpa only [Nat.add_zero] using scalar_emission_mod K 0 gamma M
      (by simpa only [Nat.add_zero] using hM)
  have ht := marker_ports_finite
    ⟨x, Nat.lt_succ_iff.mpr hx⟩ ⟨alpha, Nat.lt_succ_iff.mpr ha⟩
    ⟨beta, Nat.lt_succ_iff.mpr hb⟩ ⟨gamma, Nat.lt_succ_iff.mpr hc⟩
  dsimp only at ht
  simp only [← hH, ← hk, ← hm'] at ht
  exact ht hm

private theorem zero_ports_neighbour_bound
    (E H6 a0 delta epsilon : Nat)
    (ha0 : a0 = E/10)
    (ha : (E+delta)/10 = 0)
    (hb : (H6+epsilon)/10 = 0)
    (hH6 : H6+10*a0 = 2*E+delta) :
    E ≤ 4 := by
  omega

/-- Forty bounded cases for the next column after marker 3. -/
private theorem marker_three_neighbour_finite :
    ∀ E : Fin 5, ∀ delta epsilon zeta : Fin 2,
      let H6 := 2*E.val+delta.val
      let K6 := 2*H6+epsilon.val
      3 ≤ E.val →
      (H6+epsilon.val)/10 = 0 →
      (K6+1)%10+(K6+zeta.val)%10 ≤ 9 →
        E.val = 3 ∧ (K6+1)/10 = 1 ∧
          (delta.val = 1 → epsilon.val = 0 ∧ zeta.val = 0) := by
  decide

private theorem zero_quotient_lt_left (a b : Nat)
    (h : (a+b)/10 = 0) : a < 10 := by
  omega

private theorem marker_three_neighbour_small
    (E H6 K6 M6 a0 b1 c1 delta epsilon gamma zeta : Nat)
    (hElo : 3 ≤ E) (hEhi : E ≤ 4)
    (hd : delta ≤ 1) (he : epsilon ≤ 1) (hz : zeta ≤ 1)
    (ha0 : a0 = E/10)
    (hH6 : H6+10*a0 = 2*E+delta)
    (hbeta : (H6+epsilon)/10 = 0)
    (hb1 : b1 = H6/10)
    (hK6 : K6+10*b1 = 2*H6+epsilon)
    (hc1 : c1 = (K6+1)/10)
    (hgamma : gamma = (K6+zeta)/10)
    (hM6 : M6+10*(c1+gamma) = 2*K6+1+zeta)
    (hsmall : M6 ≤ 9) :
    E = 3 ∧ a0 = 0 ∧ b1 = 0 ∧ c1 = 1 ∧
      (delta = 1 → epsilon = 0 ∧ zeta = 0) := by
  have ha00 : a0 = 0 :=
    ha0.trans (Nat.div_eq_of_lt (Nat.lt_of_le_of_lt hEhi (by decide)))
  have hH : H6 = 2*E+delta := by
    simpa only [ha00, Nat.mul_zero, Nat.add_zero] using hH6
  have hHlt : H6 < 10 := zero_quotient_lt_left H6 epsilon hbeta
  have hb10 : b1 = 0 := hb1.trans (Nat.div_eq_of_lt hHlt)
  have hK : K6 = 2*(2*E+delta)+epsilon := by
    simpa only [hb10, Nat.mul_zero, Nat.add_zero, hH] using hK6
  have hM : M6 = (K6+1)%10+(K6+zeta)%10 :=
    scalar_emission_mod K6 1 zeta M6
      (by simpa only [hc1, hgamma] using hM6)
  have ht := marker_three_neighbour_finite
    ⟨E, Nat.lt_succ_iff.mpr hEhi⟩ ⟨delta, Nat.lt_succ_iff.mpr hd⟩
    ⟨epsilon, Nat.lt_succ_iff.mpr he⟩ ⟨zeta, Nat.lt_succ_iff.mpr hz⟩
  dsimp only at ht
  have hh := ht hElo
    (by simpa only [hH] using hbeta)
    (by simpa only [← hK, ← hM] using hsmall)
  have hc11 : c1 = 1 :=
    hc1.trans (by simpa only [hK] using hh.2.1)
  exact ⟨hh.1, ha00, hb10, hc11, hh.2.2⟩

/-- The two possible physical next-column ranges for marker 3. -/
private theorem marker_three_tail_finite :
    ∀ F : Fin 19, ∀ eta theta iota : Fin 2,
      let H7 := F.val%10+(F.val+eta.val)%10
      let K7 := H7%10+(H7+theta.val)%10
      (F.val = 9 ∨ 15 ≤ F.val) →
      ((F.val+eta.val)/10 = 1 →
        (H7+theta.val)/10 = 0 ∧ (K7+iota.val)/10 = 0) →
      (K7+1)%10+(K7+iota.val)%10 ≤ 9 →
      False := by
  decide

private theorem marker_three_tail_small
    (F H7 K7 M7 a1 b2 c2 delta eta epsilon theta zeta iota : Nat)
    (hF : F ≤ 18) (heta : eta ≤ 1) (htheta : theta ≤ 1) (hiota : iota ≤ 1)
    (ha1 : a1 = F/10) (hdelta : delta = (F+eta)/10)
    (hH7 : H7+10*(a1+delta) = 2*F+eta)
    (hb2 : b2 = H7/10) (hepsilon : epsilon = (H7+theta)/10)
    (hK7 : K7+10*(b2+epsilon) = 2*H7+theta)
    (hc2 : c2 = (K7+1)/10) (hzeta : zeta = (K7+iota)/10)
    (hM7 : M7+10*(c2+zeta) = 2*K7+1+iota)
    (hnext : F = 9 ∨ 15 ≤ F)
    (hports : delta = 1 → epsilon = 0 ∧ zeta = 0)
    (hsmall : M7 ≤ 9) : False := by
  have hH : H7 = F%10+(F+eta)%10 := by
    simpa only [Nat.add_zero] using scalar_emission_mod F 0 eta H7
      (by simpa only [ha1, hdelta, Nat.add_zero] using hH7)
  have hK : K7 = H7%10+(H7+theta)%10 := by
    simpa only [Nat.add_zero] using scalar_emission_mod H7 0 theta K7
      (by simpa only [hb2, hepsilon, Nat.add_zero] using hK7)
  have hM : M7 = (K7+1)%10+(K7+iota)%10 :=
    scalar_emission_mod K7 1 iota M7
      (by simpa only [hc2, hzeta] using hM7)
  have ht := marker_three_tail_finite
    ⟨F, Nat.lt_succ_iff.mpr hF⟩ ⟨eta, Nat.lt_succ_iff.mpr heta⟩
    ⟨theta, Nat.lt_succ_iff.mpr htheta⟩ ⟨iota, Nat.lt_succ_iff.mpr hiota⟩
  dsimp only at ht
  simp only [← hH, ← hK, ← hM] at ht
  apply ht hnext
  · intro hd
    have hh := hports (hdelta.trans hd)
    exact ⟨hepsilon.symm.trans hh.1, hzeta.symm.trans hh.2⟩
  · exact hsmall

/-- A marker-6 continuation would need E above the physical bound 15. -/
private theorem marker_six_neighbour_finite :
    ∀ E : Fin 16, ∀ delta epsilon zeta : Fin 2,
      let H6 := E.val%10+(E.val+delta.val)%10
      let K6 := (H6+1)%10+(H6+epsilon.val)%10
      (E.val+delta.val)/10 = 1 →
      (H6+epsilon.val)/10 = 1 →
      (K6+zeta.val)/10 = 1 →
      False := by
  decide

private theorem marker_six_neighbour_small
    (E H6 K6 a0 b1 delta epsilon zeta : Nat)
    (hE : E ≤ 15) (hd : delta ≤ 1) (he : epsilon ≤ 1) (hz : zeta ≤ 1)
    (ha0 : a0 = E/10) (halpha : (E+delta)/10 = 1)
    (hH6 : H6+10*(a0+1) = 2*E+delta)
    (hb1 : b1 = (H6+1)/10) (hbeta : (H6+epsilon)/10 = 1)
    (hK6 : K6+10*(b1+1) = 2*H6+1+epsilon)
    (hgamma : (K6+zeta)/10 = 1) : False := by
  have hH : H6 = E%10+(E+delta)%10 := by
    simpa only [Nat.add_zero] using scalar_emission_mod E 0 delta H6
      (by simpa only [ha0, halpha, Nat.add_zero] using hH6)
  have hK : K6 = (H6+1)%10+(H6+epsilon)%10 :=
    scalar_emission_mod H6 1 epsilon K6
      (by simpa only [hb1, hbeta] using hK6)
  have ht := marker_six_neighbour_finite
    ⟨E, Nat.lt_succ_iff.mpr hE⟩ ⟨delta, Nat.lt_succ_iff.mpr hd⟩
    ⟨epsilon, Nat.lt_succ_iff.mpr he⟩ ⟨zeta, Nat.lt_succ_iff.mpr hz⟩
  dsimp only at ht
  simp only [← hH, ← hK] at ht
  exact ht halpha hbeta hgamma

theorem three_low_columns_exclude
    (x E F H H6 H7 K K6 K7 M M6 M7 : Nat)
    (a0 a1 b0 b1 b2 c0 c1 c2 alpha delta eta beta epsilon theta gamma zeta iota : Nat)
    (hx : x ≤ 8) (hE : E ≤ 18) (hF : F ≤ 18)
    (hbits : a0 ≤ 1 ∧ a1 ≤ 1 ∧ b0 ≤ 1 ∧ b1 ≤ 1 ∧ b2 ≤ 1 ∧
      c0 ≤ 1 ∧ c1 ≤ 1 ∧ c2 ≤ 1 ∧ alpha ≤ 1 ∧ delta ≤ 1 ∧ eta ≤ 1 ∧
      beta ≤ 1 ∧ epsilon ≤ 1 ∧ theta ≤ 1 ∧ gamma ≤ 1 ∧ zeta ≤ 1 ∧ iota ≤ 1)
    (hforward : a0 = E/10 ∧ a1 = (F+a0)/10 ∧
      b0 = H/10 ∧ b1 = (H6+b0)/10 ∧ b2 = (H7+b1)/10 ∧
      c0 = K/10 ∧ c1 = (K6+c0)/10 ∧ c2 = (K7+c1)/10)
    (hback : alpha = (E+delta)/10 ∧ delta = (F+eta)/10 ∧
      beta = (H6+epsilon)/10 ∧ epsilon = (H7+theta)/10 ∧
      gamma = (K6+zeta)/10 ∧ zeta = (K7+iota)/10)
    (hemissions : H = 2*x+1+alpha ∧
      H6+10*(a0+alpha) = 2*E+delta ∧
      H7+10*(a1+delta) = 2*F+a0+eta ∧
      K+10*(b0+(H+beta)/10) = 2*H+beta ∧
      K6+10*(b1+beta) = 2*H6+b0+epsilon ∧
      K7+10*(b2+epsilon) = 2*H7+b1+theta ∧
      M+10*(c0+(K+gamma)/10) = 2*K+gamma ∧
      M6+10*(c1+gamma) = 2*K6+c0+zeta ∧
      M7+10*(c2+zeta) = 2*K7+c1+iota)
    (hsmall : M ≤ 9 ∧ M6 ≤ 9 ∧ M7 ≤ 9)
    (hphysical : x ≤ E ∧ (x = 6 → E ≤ 15) ∧
      (x = 3 → E = 3 → F = 9 ∨ 15 ≤ F)) :
    x ≠ 3 ∧ x ≠ 6 ∧ x ≠ 8 := by
  rcases hbits with ⟨ha0, ha1, hb0, hb1, hb2, hc0, hc1, hc2,
    halpha, hdelta, heta, hbeta, hepsilon, htheta, hgamma, hzeta, hiota⟩
  rcases hforward with ⟨hfa0, hfa1, hfb0, hfb1, hfb2, hfc0, hfc1, hfc2⟩
  rcases hback with ⟨hba, hbd, hbb, hbe, hbg, hbz⟩
  rcases hemissions with ⟨hemH, hemH6, hemH7, hemK, hemK6, hemK7,
    hemM, hemM6, hemM7⟩
  rcases hsmall with ⟨hm, hm6, hm7⟩
  rcases hphysical with ⟨hlo, hupper, hnext⟩
  have hp := marker_ports_small x H K M alpha beta gamma
    hx halpha hbeta hgamma hemH
    (by simpa only [hfb0] using hemK)
    (by simpa only [hfc0] using hemM) hm
  refine ⟨?_, ?_, ?_⟩
  · intro hx3
    obtain ⟨ha, hb⟩ := hp.1 hx3
    have hH : H = 7 := by simpa only [hx3, ha] using hemH
    have hb00 : b0 = 0 := by simpa only [hH] using hfb0
    have hK : K = 14 := by simpa only [hb00, hH, hb] using hemK
    have hc01 : c0 = 1 := by simpa only [hK] using hfc0
    have hE4 := zero_ports_neighbour_bound E H6 a0 delta epsilon hfa0
      (by simpa only [ha] using hba.symm)
      (by simpa only [hb] using hbb.symm)
      (by simpa only [ha, Nat.add_zero] using hemH6)
    obtain ⟨he3, ha00, hb10, hc11, htail⟩ :=
      marker_three_neighbour_small E H6 K6 M6 a0 b1 c1 delta epsilon gamma zeta
        (by simpa only [hx3] using hlo) hE4 hdelta hepsilon hzeta hfa0
        (by simpa only [ha, Nat.add_zero] using hemH6)
        (by simpa only [hb] using hbb.symm)
        (by simpa only [hb00, Nat.add_zero] using hfb1)
        (by simpa only [hb, hb00, Nat.add_zero] using hemK6)
        (by simpa only [hc01] using hfc1) hbg
        (by simpa only [hc01] using hemM6) hm6
    exact marker_three_tail_small F H7 K7 M7 a1 b2 c2
      delta eta epsilon theta zeta iota hF heta htheta hiota
      (by simpa only [ha00, Nat.add_zero] using hfa1) hbd
      (by simpa only [ha00, Nat.add_zero] using hemH7)
      (by simpa only [hb10, Nat.add_zero] using hfb2) hbe
      (by simpa only [hb10, Nat.add_zero] using hemK7)
      (by simpa only [hc11] using hfc2) hbz
      (by simpa only [hc11] using hemM7) (hnext hx3 he3) htail hm7
  · intro hx6
    obtain ⟨ha, hb, hc⟩ := hp.2.1 hx6
    have hH : H = 14 := by simpa only [hx6, ha] using hemH
    have hb01 : b0 = 1 := by simpa only [hH] using hfb0
    exact marker_six_neighbour_small E H6 K6 a0 b1 delta epsilon zeta
      (hupper hx6) hdelta hepsilon hzeta hfa0
      (by simpa only [ha] using hba.symm)
      (by simpa only [ha] using hemH6)
      (by simpa only [hb01] using hfb1)
      (by simpa only [hb] using hbb.symm)
      (by simpa only [hb, hb01] using hemK6)
      (by simpa only [hc] using hbg.symm)
  · intro hx8
    obtain ⟨ha, hb⟩ := hp.2.2 hx8
    have hE4 := zero_ports_neighbour_bound E H6 a0 delta epsilon hfa0
      (by simpa only [ha] using hba.symm)
      (by simpa only [hb] using hbb.symm)
      (by simpa only [ha, Nat.add_zero] using hemH6)
    have hE8 : 8 ≤ E := by simpa only [hx8] using hlo
    exact (by decide : ¬ (8 ≤ 4)) (Nat.le_trans hE8 hE4)

/-- Decode the accepted prefix on the original physical state construction. -/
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

/-- A complete source with an empty j=5 collar, two actual growths, and
three actual nongrowths cannot have marker 3, 6, or 8 when its entire
fifth image is low. The width assumption is explicit. -/
theorem physical_empty_collar_marker_restriction
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 12 ≤ L)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10)
    (h3 : q 3 = 9) (h4 : q 4 = 9) (hx : q 5 ≤ 8) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    q 5 = 0 ∨ q 5 = 1 ∨ q 5 = 2 ∨ q 5 = 4 ∨ q 5 = 5 ∨ q 5 = 7 := by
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
  have hphysical := coupled_neighbours
    (q 5) (q 6) (q 7) (g 6) (g 7) (e 6) (e 7)
    (carry q 7) (carry q 8) (carry q (L-6)) (carry q (L-7))
    (carry g (W-7)) (carry g (W-8)) (carry g (W-6)) (carry g 7) (carry g 8)
    hx (ha.2.2.1 6 (by omega)) (ha.2.2.1 7 (by omega))
    (ga.2.2.1 6 (by omega)) (ga.2.2.1 7 (by omega))
    ⟨qb 7 (by omega), qb 8 (by omega), qb (L-6) (by omega), qb (L-7) (by omega),
      gb (W-7) (by omega), gb (W-8) (by omega), gb (W-6) (by omega),
      gb 7 (by omega), gb 8 (by omega)⟩
    qlo7 rfl qback6 eqG eqV glo7 rfl gback6 gback7 eqE eqF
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
  have hn := three_low_columns_exclude
    (q 5) (e 6) (e 7) (h 5) (h 6) (h 7) (k 5) (k 6) (k 7) (m 5) (m 6) (m 7)
    (carry e 7) (carry e 8) (carry h 6) (carry h 7) (carry h 8)
    (carry k 6) (carry k 7) (carry k 8)
    (carry e (N-6)) (carry e (N-7)) (carry e (N-8))
    (carry h (N-6)) (carry h (N-7)) (carry h (N-8))
    (carry k (N-6)) (carry k (N-7)) (carry k (N-8))
    hx (ea.2.2.1 6 (by omega)) (ea.2.2.1 7 (by omega))
    ⟨eb 7 (by omega), eb 8 (by omega),
      hb 6 (by omega), hb 7 (by omega), hb 8 (by omega),
      kb 6 (by omega), kb 7 (by omega), kb 8 (by omega),
      eb (N-6) (by omega), eb (N-7) (by omega), eb (N-8) (by omega),
      hb (N-6) (by omega), hb (N-7) (by omega), hb (N-8) (by omega),
      kb (N-6) (by omega), kb (N-7) (by omega), kb (N-8) (by omega)⟩
    ⟨elo7, rfl, hlo6, rfl, rfl, klo6, rfl, rfl⟩
    ⟨eback6, eback7, hback6, hback7, kback6, kback7⟩
    ⟨emitH, emitH6, emitH7, emitK, emitK6, emitK7, emitM, emitM6, emitM7⟩
    ⟨hlow 5 (by omega), hlow 6 (by omega), hlow 7 (by omega)⟩
    hphysical
  omega

#print axioms coupled_neighbours
#print axioms three_low_columns_exclude
#print axioms physical_empty_collar_marker_restriction
end P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification
