import P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions

/-!
Joint actual carry/output support for source marker four followed by
second-growth coefficient seven or eight. Necessary support only:
no graph census, actual-orbit assertion, or independent carry choice.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Six actual carries at cut j+2, followed by the three outputs at j+1.
The high carries are at the reflected cut N-(j+2). -/
def NextSevenEightSupport
    (E a b c delta epsilon zeta H1 K1 M1 : Nat) : Prop :=
  a = 0 ∧ b = 1 ∧ delta ≤ 1 ∧ epsilon ≤ 1 ∧ zeta ≤ 1 ∧
  ((E = 7 ∧
    ((delta = 0 ∧ c = 0 ∧ epsilon = 1 ∧ zeta = 1 ∧
        H1 = 14 ∧ K1 = 9 ∧ M1 = 9) ∨
      (delta = 1 ∧ c = 1 ∧ H1 = 15 ∧
        K1 = 10+epsilon ∧ M1 = 2*epsilon+zeta))) ∨
   (E = 8 ∧ c = 1 ∧
    ((delta = 0 ∧ H1 = 16 ∧
        K1 = 12+epsilon ∧ M1 = 4+2*epsilon+zeta) ∨
      (delta = 1 ∧ epsilon = 0 ∧ H1 = 17 ∧
        K1 = 14 ∧ M1 = 8+zeta))))

private theorem bit_cases (a : Nat) (ha : a ≤ 1) :
    a = 0 ∨ a = 1 := by
  omega

private theorem seven_eight_quotient_zero (E : Nat) (hE : E = 7 ∨ E = 8) :
    E/10 = 0 := by
  omega

private theorem neighbour_low_one (E H1 b delta : Nat)
    (hE : E = 7 ∨ E = 8) (hd : delta ≤ 1)
    (hH : H1 = 2*E+delta) (hb : b = H1/10) :
    b = 1 := by
  have hlow : 10 ≤ H1 := by omega
  have hhigh : H1 < 20 := by omega
  omega

/-- Four algebraic families from the already restricted marker-four
equations. The only case split is E=7/8 and the one actual delta bit. -/
private theorem reduced_joint_support
    (E H1 K1 M1 b c delta epsilon zeta : Nat)
    (hE : E = 7 ∨ E = 8)
    (hd : delta ≤ 1) (he : epsilon ≤ 1) (hz : zeta ≤ 1)
    (hb : b = H1/10) (hc : c = K1/10)
    (hH : H1 = 2*E+delta)
    (hK : K1+10*(b+1) = 2*H1+epsilon)
    (hM : M1+10*(c+1) = 2*K1+zeta)
    (hhigh : (K1+zeta)/10 = 1) (hsmall : M1 ≤ 9) :
    NextSevenEightSupport E 0 b c delta epsilon zeta H1 K1 M1 := by
  have hb1 := neighbour_low_one E H1 b delta hE hd hH hb
  rw [hb1] at hK ⊢
  clear hb hb1 b
  refine ⟨rfl, rfl, hd, he, hz, ?_⟩
  rcases hE with h7 | h8
  · subst E
    rcases bit_cases delta hd with hd0 | hd1
    · subst delta
      exact Or.inl ⟨rfl, Or.inl (by omega)⟩
    · subst delta
      exact Or.inl ⟨rfl, Or.inr (by omega)⟩
  · subst E
    rcases bit_cases delta hd with hd0 | hd1
    · subst delta
      exact Or.inr ⟨rfl, by omega, Or.inl (by omega)⟩
    · subst delta
      exact Or.inr ⟨rfl, by omega, Or.inr (by omega)⟩

/-- Joint support derived from the accepted marker-neighbour theorem. -/
theorem four_marker_next_seven_eight_support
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
    (hx4 : x = 4) (hE78 : E = 7 ∨ E = 8) :
    NextSevenEightSupport E a0 b1 c1 delta epsilon zeta H1 K1 M1 := by
  have hbase := ZeroGapMarkerNeighbourArithmetic.marker_neighbour_restrictions
    x E H H1 K K1 M M1 a0 b0 b1 c0 c1 alpha delta beta epsilon gamma zeta
    hx hElo hEhi hbits hforward hback hsource_high hemissions hsmall
  obtain ⟨halpha, hbeta, hgamma, hH, hK, _, _⟩ := hbase.1 hx4
  have ha0 : a0 = 0 := hforward.1.trans (seven_eight_quotient_zero E hE78)
  have hb0 : b0 = 0 := by simpa only [hH] using hforward.2.1
  have hc0 : c0 = 0 := by simpa only [hK] using hforward.2.2.2.1
  have hb1 : b1 = H1/10 := by
    simpa only [hb0, Nat.add_zero] using hforward.2.2.1
  have hc1 : c1 = K1/10 := by
    simpa only [hc0, Nat.add_zero] using hforward.2.2.2.2
  have hH1 : H1 = 2*E+delta := by
    simpa only [ha0, halpha, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
      using hemissions.2.1
  have hK1 : K1+10*(b1+1) = 2*H1+epsilon := by
    simpa only [hbeta, hb0, Nat.add_zero] using hemissions.2.2.2.1
  have hM1 : M1+10*(c1+1) = 2*K1+zeta := by
    simpa only [hgamma, hc0, Nat.add_zero] using hemissions.2.2.2.2.2
  have hhigh : (K1+zeta)/10 = 1 := hback.2.2.symm.trans hgamma
  obtain ⟨_, _, _, _, _, _, hd, _, he, _, hz⟩ := hbits
  have hs := reduced_joint_support E H1 K1 M1 b1 c1 delta epsilon zeta
    hE78 hd he hz hb1 hc1 hH1 hK1 hM1 hhigh hsmall.2
  simpa only [ha0] using hs

private theorem two_column_indices (N j : Nat) (hj : j+1 < N) :
    j < N ∧ j+2 ≤ N ∧ N-1-j = N-(j+1) ∧
      N-1-(j+1) = N-(j+2) := by
  omega

private theorem seven_eight_range (E : Nat) (hE : E = 7 ∨ E = 8) :
    4 ≤ E ∧ E ≤ 16 := by
  omega

/-- Bind the scalar support to literal rows, with the actual marker ports.
No incoming or outgoing bit is chosen independently. -/
private theorem physical_support_from_ports
    (e : Nat → Nat) (N j : Nat) (ha : Admissible N e)
    (hj : j+1 < N)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (he4 : e j = 4) (hE78 : e (j+1) = 7 ∨ e (j+1) = 8)
    (hp : carry e j = 1 ∧ carry e (N-j) = 0 ∧
      carry (nextColumns e N) j = 0 ∧
      carry (nextColumns e N) (N-j) = 1 ∧
      carry (nextColumns (nextColumns e N) N) j = 0 ∧
      carry (nextColumns (nextColumns e N) N) (N-j) = 1) :
    NextSevenEightSupport (e (j+1))
      (carry e (j+2))
      (carry (nextColumns e N) (j+2))
      (carry (nextColumns (nextColumns e N) N) (j+2))
      (carry e (N-(j+2)))
      (carry (nextColumns e N) (N-(j+2)))
      (carry (nextColumns (nextColumns e N) N) (N-(j+2)))
      (nextColumns e N (j+1))
      (nextColumns (nextColumns e N) N (j+1))
      (nextColumns (nextColumns (nextColumns e N) N) N (j+1)) := by
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  change carry e j = 1 ∧ carry e (N-j) = 0 ∧ carry h j = 0 ∧
    carry h (N-j) = 1 ∧ carry k j = 0 ∧ carry k (N-j) = 1 at hp
  obtain ⟨elo, ehi, hlo, hhi, klo, khi⟩ := hp
  obtain ⟨jN, j2N, index0, index1⟩ := two_column_indices N j hj
  have hcH : carry h N = 0 := hc1
  have hcK : carry k N = 0 := hc2
  have haH : Admissible N h := by
    simpa only [nextWidth, hc0, if_true] using
      NormalizationBridge.admissible_next e N ha
  have haK : Admissible N k := by
    simpa only [nextWidth, hcH, if_true] using
      NormalizationBridge.admissible_next h N haH
  have eb := carry_bounded e N ha.2.2.1
  have hb := carry_bounded h N haH.2.2.1
  have kb := carry_bounded k N haK.2.2.1
  have elo1 : carry e (j+1) = 0 := by
    simpa only [he4, elo] using
      (folded_carry_transition e N j jN ha.2.2.2.1).1
  have elo2 : carry e (j+2) = e (j+1)/10 := by
    have hh := (folded_carry_transition e N (j+1) hj ha.2.2.2.1).1
    change carry e (j+2) = (e (j+1)+carry e (j+1))/10 at hh
    simpa only [elo1, Nat.add_zero] using hh
  have hlo1 : carry h (j+1) = h j/10 := by
    simpa only [hlo, Nat.add_zero] using
      (folded_carry_transition h N j jN haH.2.2.2.1).1
  have klo1 : carry k (j+1) = k j/10 := by
    simpa only [klo, Nat.add_zero] using
      (folded_carry_transition k N j jN haK.2.2.2.1).1
  have eback1 : carry e (N-(j+1)) =
      (e (j+1)+carry e (N-(j+2)))/10 := by
    simpa only [index1] using
      (folded_carry_transition e N (j+1) hj ha.2.2.2.1).2
  have hback1 : carry h (N-(j+1)) =
      (h (j+1)+carry h (N-(j+2)))/10 := by
    simpa only [index1] using
      (folded_carry_transition h N (j+1) hj haH.2.2.2.1).2
  have kback1 : carry k (N-(j+1)) =
      (k (j+1)+carry k (N-(j+2)))/10 := by
    simpa only [index1] using
      (folded_carry_transition k N (j+1) hj haK.2.2.2.1).2
  have hhigh : (h j+carry h (N-(j+1)))/10 = 1 := by
    simpa only [index0, hhi] using
      (folded_carry_transition h N j jN haH.2.2.2.1).2.symm
  have khigh : (k j+carry k (N-(j+1)))/10 = 1 := by
    simpa only [index0, khi] using
      (folded_carry_transition k N j jN haK.2.2.2.1).2.symm
  have emitH : h j = 2*4+1+carry e (N-(j+1)) := by
    have hh := next_column_no_overflow e N j jN ha.2.2.2.1 hc0
    change h j+10*(carry e (j+1)+carry e (N-j)) =
      2*e j+carry e j+carry e (N-1-j) at hh
    simpa only [elo1, ehi, he4, elo, index0,
      Nat.zero_add, Nat.mul_zero, Nat.add_zero] using hh
  have emitH1 : h (j+1)+10*(carry e (j+2)+carry e (N-(j+1))) =
      2*e (j+1)+carry e (N-(j+2)) := by
    have hh := next_column_no_overflow e N (j+1) hj ha.2.2.2.1 hc0
    change h (j+1)+10*(carry e (j+2)+carry e (N-(j+1))) =
      2*e (j+1)+carry e (j+1)+carry e (N-1-(j+1)) at hh
    simpa only [elo1, index1, Nat.add_zero] using hh
  have emitK : k j+10*(carry h (j+1)+1) =
      2*h j+carry h (N-(j+1)) := by
    have hh := next_column_no_overflow h N j jN haH.2.2.2.1 hcH
    change k j+10*(carry h (j+1)+carry h (N-j)) =
      2*h j+carry h j+carry h (N-1-j) at hh
    simpa only [hhi, hlo, index0, Nat.add_zero] using hh
  have emitK1 : k (j+1)+10*(carry h (j+2)+carry h (N-(j+1))) =
      2*h (j+1)+carry h (j+1)+carry h (N-(j+2)) := by
    have hh := next_column_no_overflow h N (j+1) hj haH.2.2.2.1 hcH
    change k (j+1)+10*(carry h (j+2)+carry h (N-(j+1))) =
      2*h (j+1)+carry h (j+1)+carry h (N-1-(j+1)) at hh
    simpa only [index1] using hh
  have emitM : m j+10*(carry k (j+1)+1) =
      2*k j+carry k (N-(j+1)) := by
    have hh := next_column_no_overflow k N j jN haK.2.2.2.1 hcK
    change m j+10*(carry k (j+1)+carry k (N-j)) =
      2*k j+carry k j+carry k (N-1-j) at hh
    simpa only [khi, klo, index0, Nat.add_zero] using hh
  have emitM1 : m (j+1)+10*(carry k (j+2)+carry k (N-(j+1))) =
      2*k (j+1)+carry k (j+1)+carry k (N-(j+2)) := by
    have hh := next_column_no_overflow k N (j+1) hj haK.2.2.2.1 hcK
    change m (j+1)+10*(carry k (j+2)+carry k (N-(j+1))) =
      2*k (j+1)+carry k (j+1)+carry k (N-1-(j+1)) at hh
    simpa only [index1] using hh
  have hErange := seven_eight_range (e (j+1)) hE78
  exact four_marker_next_seven_eight_support
    4 (e (j+1)) (h j) (h (j+1)) (k j) (k (j+1)) (m j) (m (j+1))
    (carry e (j+2)) (carry h (j+1)) (carry h (j+2))
    (carry k (j+1)) (carry k (j+2))
    (carry e (N-(j+1))) (carry e (N-(j+2)))
    (carry h (N-(j+1))) (carry h (N-(j+2)))
    (carry k (N-(j+1))) (carry k (N-(j+2)))
    (Or.inl rfl) hErange.1 hErange.2
    ⟨eb (j+2) j2N, hb (j+1) (Nat.le_of_lt hj), hb (j+2) j2N,
      kb (j+1) (Nat.le_of_lt hj), kb (j+2) j2N,
      eb (N-(j+1)) (Nat.sub_le _ _), eb (N-(j+2)) (Nat.sub_le _ _),
      hb (N-(j+1)) (Nat.sub_le _ _), hb (N-(j+2)) (Nat.sub_le _ _),
      kb (N-(j+1)) (Nat.sub_le _ _), kb (N-(j+2)) (Nat.sub_le _ _)⟩
    ⟨elo2, hlo1, rfl, klo1, rfl⟩
    ⟨eback1, hback1, kback1⟩ ⟨hhigh, khigh⟩
    ⟨emitH, emitH1, emitK, emitK1, emitM, emitM1⟩
    ⟨hsmall j jN, hsmall (j+1) hj⟩ rfl hE78

private theorem source_marker_next_in_range (L N j : Nat)
    (hN : N = L+2) (hj : j < L-4) :
    j+1 < N := by
  omega

/-- Joint support for the SAME original source-four branch and its
literal three nongrowth images. The original two growth widths remain
explicit; no state-21 premise or new source-neighbour selector is used. -/
theorem physical_four_marker_next_seven_eight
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
    (e (j+1) = 7 ∨ e (j+1) = 8) →
    carry q L = 1 ∧ W = L+1 ∧ carry g W = 1 ∧ N = L+2 ∧
    NextSevenEightSupport (e (j+1))
      (carry e (j+2))
      (carry (nextColumns e N) (j+2))
      (carry (nextColumns (nextColumns e N) N) (j+2))
      (carry e (N-(j+2)))
      (carry (nextColumns e N) (N-(j+2)))
      (carry (nextColumns (nextColumns e N) N) (N-(j+2)))
      (nextColumns e N (j+1))
      (nextColumns (nextColumns e N) N (j+1))
      (nextColumns (nextColumns (nextColumns e N) N) N (j+1)) := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  change carry e N = 0 → carry h N = 0 → carry k N = 0 →
    (∀ i, i < N → m i ≤ 9) → (e (j+1) = 7 ∨ e (j+1) = 8) → _
  intro hc0 hc1 hc2 hsmall hE78
  have hj5 : 5 ≤ j := Nat.le_trans (by decide : (5 : Nat) ≤ 6) hj0
  obtain ⟨hcq, hW, _, hcg, hN, _, he0, he1, he2, he3, heHead4, estrip, hej⟩ :=
    ZeroGapMarkerSecondGrowth.first_marker_two_step_output
      q L j ha h0 h1 h2 h3 hj5 hj hx hpre
  change W = L+1 at hW
  change carry g W = 1 at hcg
  change N = L+2 at hN
  change e 0 = 1 at he0
  change e 1 = 0 at he1
  change e 2 = 10 at he2
  change e 3 = 0 at he3
  change e 4 = 10 at heHead4
  change e j = q j at hej
  change ∀ i, 5 ≤ i → i < j → e i = 9 at estrip
  have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
  have ea : Admissible N e := NormalizationBridge.admissible_next g W ga
  have j1N : j+1 < N := source_marker_next_in_range L N j hN hj
  have jN : j < N := (two_column_indices N j j1N).1
  have heMarker4 : e j = 4 := hej.trans hfour
  have heSmall : e j ≤ 8 := by
    simpa only [heMarker4] using (by decide : (4 : Nat) ≤ 8)
  obtain ⟨elo, ehi, hlo, hhi, klo, khi, _⟩ :=
    ZeroGapNonemptyMarkerFourSeven.physical_marker_ports
      e N j hj0 jN ea.2.2.1 ea.2.2.2.1 hc0 hc1 hc2 hsmall
      he0 he1 he2 he3 heHead4 estrip heSmall
  have hsupport := physical_support_from_ports e N j ea j1N hc0 hc1 hc2 hsmall
    heMarker4 hE78 ⟨elo, ehi, hlo, hhi, klo, khi⟩
  exact ⟨hcq, hW, hcg, hN, hsupport⟩

#print axioms four_marker_next_seven_eight_support
#print axioms physical_four_marker_next_seven_eight

end P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight
