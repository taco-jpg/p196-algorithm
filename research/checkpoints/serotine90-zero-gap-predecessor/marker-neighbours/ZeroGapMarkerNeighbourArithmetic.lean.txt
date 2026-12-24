import P196.Foundations.LychrelDigitSums

/-!
Two adjacent nongrowth columns refine the surviving marker 4/7 cases.
All ports name the same actual low/high carry boundaries. The physical
caller supplies x <= E <= 16 from its two preceding growths. The two
source-high equalities retain the full state-22 information.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Necessary next-coefficient restrictions from two consecutive actual
columns in each of the three nongrowth layers. In the marker-four case,
the target high ports and all three marker outputs are forced. -/
theorem marker_neighbour_restrictions
    (x E H H1 K K1 M M1 : Nat)
    (a0 b0 b1 c0 c1 alpha delta beta epsilon gamma zeta : Nat)
    (hx : x = 4 ∨ x = 7) (hElo : x ≤ E) (hEhi : E ≤ 16)
    (hbits : a0 ≤ 1 ∧ b0 ≤ 1 ∧ b1 ≤ 1 ∧ c0 ≤ 1 ∧ c1 ≤ 1 ∧
      alpha ≤ 1 ∧ delta ≤ 1 ∧ beta ≤ 1 ∧ epsilon ≤ 1 ∧ gamma ≤ 1 ∧ zeta ≤ 1)
    (hforward : a0 = E/10 ∧ b0 = H/10 ∧ b1 = (H1+b0)/10 ∧
      c0 = K/10 ∧ c1 = (K1+c0)/10)
    (hback : alpha = (E+delta)/10 ∧ beta = (H1+epsilon)/10 ∧
      gamma = (K1+zeta)/10)
    (hsource_high : (H+beta)/10 = 1 ∧ (K+gamma)/10 = 1)
    (hemissions : H = 2*x+1+alpha ∧
      H1+10*(a0+alpha) = 2*E+delta ∧
      K+10*(b0+1) = 2*H+beta ∧
      K1+10*(b1+beta) = 2*H1+b0+epsilon ∧
      M+10*(c0+1) = 2*K+gamma ∧
      M1+10*(c1+gamma) = 2*K1+c0+zeta)
    (hsmall : M ≤ 9 ∧ M1 ≤ 9) :
    (x = 4 →
      alpha = 0 ∧ beta = 1 ∧ gamma = 1 ∧ H = 9 ∧ K = 9 ∧ M = 9 ∧
      (E = 4 ∨ E = 7 ∨ E = 8)) ∧
    (x = 7 →
      E = 7 ∨ E = 8 ∨ E = 9 ∨ E = 10 ∨
      E = 12 ∨ E = 13 ∨ E = 14 ∨ E = 15) := by
  rcases hbits with ⟨ha0, hb0, hb1, hc0, hc1,
    halpha, hdelta, hbeta, hepsilon, hgamma, hzeta⟩
  rcases hforward with ⟨hfa0, hfb0, hfb1, hfc0, hfc1⟩
  rcases hback with ⟨hba, hbb, hbg⟩
  rcases hsource_high with ⟨hsourceH, hsourceK⟩
  rcases hemissions with ⟨hH, hH1, hK, hK1, hM, hM1⟩
  rcases hsmall with ⟨hm, hm1⟩
  constructor
  · intro hx4
    have hforced :
        alpha = 0 ∧ beta = 1 ∧ gamma = 1 ∧ H = 9 ∧ K = 9 ∧ M = 9 := by
      omega
    have hnext : E = 4 ∨ E = 7 ∨ E = 8 := by
      omega
    rcases hforced with ⟨ha, hb, hc, hH9, hK9, hM9⟩
    exact ⟨ha, hb, hc, hH9, hK9, hM9, hnext⟩
  · intro hx7
    have hne11 : E ≠ 11 := by
      intro he
      omega
    have hne16 : E ≠ 16 := by
      intro he
      omega
    omega

#print axioms marker_neighbour_restrictions

/-- Three bounded scalar variables isolate the first inward high carry. -/
private theorem first_neighbour_nine
    (A d e : Nat) (hd : d ≤ 1) (he : e ≤ 1)
    (hA : A = 8+d) (hquot : (A+e)/10 = 1) :
    A = 9 ∧ d = 1 ∧ e = 1 := by
  omega

/-- When the marker and its next two-growth coefficient are both four,
the next column is nine in all three nongrowth layers, with all three
inward high carry bits equal to one. The same scalar history is retained. -/
theorem four_marker_next_four
    (x E H H1 K K1 M M1 : Nat)
    (a0 b0 b1 c0 c1 alpha delta beta epsilon gamma zeta : Nat)
    (hx : x = 4 ∨ x = 7) (hElo : x ≤ E) (hEhi : E ≤ 16)
    (hbits : a0 ≤ 1 ∧ b0 ≤ 1 ∧ b1 ≤ 1 ∧ c0 ≤ 1 ∧ c1 ≤ 1 ∧
      alpha ≤ 1 ∧ delta ≤ 1 ∧ beta ≤ 1 ∧ epsilon ≤ 1 ∧ gamma ≤ 1 ∧ zeta ≤ 1)
    (hforward : a0 = E/10 ∧ b0 = H/10 ∧ b1 = (H1+b0)/10 ∧
      c0 = K/10 ∧ c1 = (K1+c0)/10)
    (hback : alpha = (E+delta)/10 ∧ beta = (H1+epsilon)/10 ∧
      gamma = (K1+zeta)/10)
    (hsource_high : (H+beta)/10 = 1 ∧ (K+gamma)/10 = 1)
    (hemissions : H = 2*x+1+alpha ∧
      H1+10*(a0+alpha) = 2*E+delta ∧
      K+10*(b0+1) = 2*H+beta ∧
      K1+10*(b1+beta) = 2*H1+b0+epsilon ∧
      M+10*(c0+1) = 2*K+gamma ∧
      M1+10*(c1+gamma) = 2*K1+c0+zeta)
    (hsmall : M ≤ 9 ∧ M1 ≤ 9)
    (hx4 : x = 4) (hE4 : E = 4) :
    H1 = 9 ∧ K1 = 9 ∧ M1 = 9 ∧
      delta = 1 ∧ epsilon = 1 ∧ zeta = 1 := by
  have hfour := (marker_neighbour_restrictions
    x E H H1 K K1 M M1 a0 b0 b1 c0 c1
    alpha delta beta epsilon gamma zeta
    hx hElo hEhi hbits hforward hback hsource_high hemissions hsmall).1 hx4
  rcases hfour with ⟨halpha, hbeta, hgamma, hH, hK, _, _⟩
  rcases hbits with ⟨_, _, _, _, _, _, hdelta, _, hepsilon, _, hzeta⟩
  have ha0 : a0 = 0 := by
    simpa only [hE4] using hforward.1
  have hb0 : b0 = 0 := by
    simpa only [hH] using hforward.2.1
  have hc0 : c0 = 0 := by
    simpa only [hK] using hforward.2.2.2.1
  have hH1eq : H1 = 8+delta := by
    simpa only [ha0, halpha, hE4, Nat.zero_add, Nat.add_zero,
      Nat.mul_zero] using hemissions.2.1
  have hH1high : (H1+epsilon)/10 = 1 := by
    simpa only [hbeta] using hback.2.1.symm
  rcases first_neighbour_nine H1 delta epsilon
    hdelta hepsilon hH1eq hH1high with ⟨hH1, hd1, he1⟩
  have hb1 : b1 = 0 := by
    simpa only [hH1, hb0] using hforward.2.2.1
  have hK1 : K1 = 9 := Nat.add_right_cancel
    (show K1+10 = 9+10 from by
      simpa only [hb1, hbeta, hH1, hb0, he1] using hemissions.2.2.2.1)
  have hK1high : (9+zeta)/10 = 1 := by
    simpa only [hK1, hgamma] using hback.2.2.symm
  have hz1 : zeta = 1 :=
    (first_neighbour_nine 9 1 zeta (by decide) hzeta (by decide) hK1high).2.2
  have hc1 : c1 = 0 := by
    simpa only [hK1, hc0] using hforward.2.2.2.2
  have hM1 : M1 = 9 := Nat.add_right_cancel
    (show M1+10 = 9+10 from by
      simpa only [hc1, hgamma, hK1, hc0, hz1] using hemissions.2.2.2.2.2)
  exact ⟨hH1, hK1, hM1, hd1, he1, hz1⟩

#print axioms four_marker_next_four

end P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic
