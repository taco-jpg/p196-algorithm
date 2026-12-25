import P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight

/-!
A literal actual nine with E-low zero and H-low one transports one of two
correlated carry families. The source-four / next-seven-or-eight wrapper
retains its original support and the E7 transient. 
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine

open DecimalDigits FoldedDecimal ZeroGapFourMarkerNextSevenEight

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Joint outputs and next-cut carries of the SAME three nongrowth rows.
The current K-low carry is retained literally, including zero. -/
def NextNineTransfer (e : Nat → Nat) (N u : Nat) : Prop :=
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  carry e u = 0 ∧ carry h u = 1 ∧ carry e (N-u) = 1 ∧ h u = 9 ∧
  carry e (u+1) = 0 ∧ carry h (u+1) = 1 ∧
  carry e (N-(u+1)) = 1 ∧
  ((carry h (N-u) = 0 ∧ k u = 9 ∧
      m u = 9*(1-carry k u)+9*(1-carry k (N-u)) ∧
      carry k (u+1) = carry k u ∧
      carry h (N-(u+1)) = 0 ∧
      carry k (N-(u+1)) = carry k (N-u) ∧
      1 ≤ carry k u+carry k (N-u)) ∨
   (carry h (N-u) = 1 ∧ carry k (N-u) = 0 ∧
      k u = 0 ∧ m u = carry k u+carry k (N-(u+1)) ∧
      carry k (u+1) = 0 ∧ carry h (N-(u+1)) = 1))

private theorem bit_cases (a : Nat) (ha : a ≤ 1) : a = 0 ∨ a = 1 := by
  omega

private theorem nine_carry_reset (d t : Nat) (ht : t ≤ 1)
    (hd : d = (9+t)/10) : d = t := by
  omega

private theorem eighteen_output_cases (K t : Nat) (ht : t ≤ 1)
    (hK : K = (18+1)%10+(18+t)%10) : K = 17 ∨ K = 18 := by
  omega

private theorem large_output (K c t : Nat) (hK : K = 17 ∨ K = 18)
    (hc : c ≤ 1) (ht : t ≤ 1) :
    9 < (K+c)%10+(K+t)%10 := by
  omega

private theorem nine_bit_output (c z : Nat) (hc : c ≤ 1) (hz : z ≤ 1) :
    (9+c)%10+(9+z)%10 = 9*(1-c)+9*(1-z) := by
  omega

private theorem zero_bit_output (c z : Nat) (hc : c ≤ 1) (hz : z ≤ 1) :
    (0+c)%10+(0+z)%10 = c+z := by
  omega

private theorem bit_div_ten (t : Nat) (ht : t ≤ 1) : t/10 = 0 := by
  omega

private theorem nine_small_ports (c z : Nat) (hc : c ≤ 1) (hz : z ≤ 1)
    (hsmall : 9*(1-c)+9*(1-z) ≤ 9) : 1 ≤ c+z := by
  omega

private theorem next_nine_scalar
    (c delta epsilon zeta H K M d t z : Nat)
    (hc : c ≤ 1) (hdelta : delta ≤ 1)
    (hepsilon : epsilon ≤ 1) (hzeta : zeta ≤ 1)
    (hd : d ≤ 1) (ht : t ≤ 1) (hz : z ≤ 1)
    (hbackE : delta = (9+d)/10)
    (hbackH : epsilon = (H+t)/10)
    (hbackK : zeta = (K+z)/10)
    (hH : H = 9+(9+d)%10)
    (hK : K = (H+1)%10+(H+t)%10)
    (hM : M = (K+c)%10+(K+z)%10) (hsmall : M ≤ 9) :
    delta = 1 ∧ d = 1 ∧ H = 9 ∧
    ((epsilon = 0 ∧ t = 0 ∧ z = zeta ∧ K = 9 ∧
        M = 9*(1-c)+9*(1-zeta) ∧ 1 ≤ c+zeta) ∨
     (epsilon = 1 ∧ t = 1 ∧ zeta = 0 ∧ K = 0 ∧ M = c+z)) := by
  have hreset : delta = d := nine_carry_reset delta d hd hbackE
  have hdelta1 : delta = 1 := by
    rcases bit_cases delta hdelta with hd0 | hd1
    · have hd0' : d = 0 := hreset.symm.trans hd0
      have hH18 : H = 18 := by simpa only [hd0'] using hH
      have hKlarge : K = 17 ∨ K = 18 :=
        eighteen_output_cases K t ht (by simpa only [hH18] using hK)
      have hbad : 9 < M := by
        rw [hM]
        exact large_output K c z hKlarge hc hz
      exact False.elim (Nat.not_lt_of_ge hsmall hbad)
    · exact hd1
  have hd1 : d = 1 := hreset.symm.trans hdelta1
  have hH9 : H = 9 := by simpa only [hd1] using hH
  have he_reset : epsilon = t :=
    nine_carry_reset epsilon t ht (by simpa only [hH9] using hbackH)
  refine ⟨hdelta1, hd1, hH9, ?_⟩
  rcases bit_cases epsilon hepsilon with he0 | he1
  · have ht0 : t = 0 := he_reset.symm.trans he0
    have hK9 : K = 9 := by simpa only [hH9, ht0] using hK
    have hz_reset : zeta = z :=
      nine_carry_reset zeta z hz (by simpa only [hK9] using hbackK)
    have hM9 : M = 9*(1-c)+9*(1-zeta) := by
      have hh : M = (9+c)%10+(9+zeta)%10 := by
        simpa only [hK9, hz_reset.symm] using hM
      exact hh.trans (nine_bit_output c zeta hc hzeta)
    have hports : 1 ≤ c+zeta :=
      nine_small_ports c zeta hc hzeta (by simpa only [← hM9] using hsmall)
    exact Or.inl ⟨he0, ht0, hz_reset.symm, hK9, hM9, hports⟩
  · have ht1 : t = 1 := he_reset.symm.trans he1
    have hK0 : K = 0 := by simpa only [hH9, ht1] using hK
    have hz0 : zeta = 0 := by
      have hh : zeta = z/10 := by
        simpa only [hK0, Nat.zero_add] using hbackK
      exact hh.trans (bit_div_ten z hz)
    have hM0 : M = c+z := by
      have hh : M = (0+c)%10+(0+z)%10 := by
        simpa only [hK0] using hM
      exact hh.trans (zero_bit_output c z hc hz)
    exact Or.inr ⟨he1, ht1, hz0, hK0, hM0⟩

private theorem reflected_next_index (N u : Nat) :
    N-1-u = N-(u+1) := by
  omega

/-- A literal nine transports the actual E-low-zero / H-low-one family.
The K-low carry remains a physical input bit, not a freely chosen edge. -/
theorem physical_seven_eight_next_nine_transfer
    (e : Nat → Nat) (N u : Nat) (ha : Admissible N e) (hu : u < N)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (he0 : carry e u = 0) (hh1 : carry (nextColumns e N) u = 1)
    (hF : e u = 9) :
    NextNineTransfer e N u := by
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  have hcH : carry h N = 0 := hc1
  have hcK : carry k N = 0 := hc2
  change carry h u = 1 at hh1
  change ∀ i, i < N → m i ≤ 9 at hsmall
  have haH : Admissible N h := by
    simpa only [nextWidth, hc0, if_true] using
      NormalizationBridge.admissible_next e N ha
  have haK : Admissible N k := by
    simpa only [nextWidth, hcH, if_true] using
      NormalizationBridge.admissible_next h N haH
  have eb := carry_bounded e N ha.2.2.1
  have hb := carry_bounded h N haH.2.2.1
  have kb := carry_bounded k N haK.2.2.1
  have hcbit : carry k u ≤ 1 := kb u (Nat.le_of_lt hu)
  have hi := reflected_next_index N u
  have eback : carry e (N-u) = (9+carry e (N-(u+1)))/10 := by
    simpa only [hi, hF] using
      (folded_carry_transition e N u hu ha.2.2.2.1).2
  have hback : carry h (N-u) = (h u+carry h (N-(u+1)))/10 := by
    simpa only [hi] using
      (folded_carry_transition h N u hu haH.2.2.2.1).2
  have kback : carry k (N-u) = (k u+carry k (N-(u+1)))/10 := by
    simpa only [hi] using
      (folded_carry_transition k N u hu haK.2.2.2.1).2
  have emitH : h u = 9+(9+carry e (N-(u+1)))%10 := by
    have hh := folded_emission_no_overflow e N u hu ha.2.2.2.1 hc0
    change h u =
      (e u+carry e u)%10+(e u+carry e (N-1-u))%10 at hh
    simpa only [hi, hF, he0, Nat.add_zero, Nat.reduceMod] using hh
  have emitK : k u = (h u+1)%10+(h u+carry h (N-(u+1)))%10 := by
    have hh := folded_emission_no_overflow h N u hu haH.2.2.2.1 hcH
    change k u =
      (h u+carry h u)%10+(h u+carry h (N-1-u))%10 at hh
    simpa only [hi, hh1] using hh
  have emitM : m u =
      (k u+carry k u)%10+(k u+carry k (N-(u+1)))%10 := by
    have hh := folded_emission_no_overflow k N u hu haK.2.2.2.1 hcK
    change m u =
      (k u+carry k u)%10+(k u+carry k (N-1-u))%10 at hh
    simpa only [hi] using hh
  obtain ⟨ehigh1, enextHigh1, hNine, hcases⟩ := next_nine_scalar
    (carry k u) (carry e (N-u)) (carry h (N-u)) (carry k (N-u))
    (h u) (k u) (m u)
    (carry e (N-(u+1))) (carry h (N-(u+1))) (carry k (N-(u+1)))
    hcbit (eb (N-u) (Nat.sub_le _ _))
    (hb (N-u) (Nat.sub_le _ _)) (kb (N-u) (Nat.sub_le _ _))
    (eb (N-(u+1)) (Nat.sub_le _ _))
    (hb (N-(u+1)) (Nat.sub_le _ _))
    (kb (N-(u+1)) (Nat.sub_le _ _))
    eback hback kback emitH emitK emitM (hsmall u hu)
  have enextLow0 : carry e (u+1) = 0 := by
    change (e u+carry e u)/10 = 0
    simpa only [hF, he0] using (show (9+0)/10 = (0 : Nat) by decide)
  have hnextLow1 : carry h (u+1) = 1 := by
    change (h u+carry h u)/10 = 1
    simpa only [hNine, hh1] using (show (9+1)/10 = (1 : Nat) by decide)
  dsimp only [NextNineTransfer]
  refine ⟨he0, hh1, ehigh1, hNine, enextLow0, hnextLow1, enextHigh1, ?_⟩
  rcases hcases with ⟨hh0, hin0, kinEq, kNine, mform, hports⟩ |
      ⟨hhHigh1, hin1, khigh0, kZero, mform⟩
  · have knextLow : carry k (u+1) = carry k u := by
      change (k u+carry k u)/10 = carry k u
      rw [kNine]
      exact nine_carry_reset ((9+carry k u)/10) (carry k u) hcbit rfl
    exact Or.inl ⟨hh0, kNine, mform, knextLow, hin0, kinEq, hports⟩
  · have knextLow : carry k (u+1) = 0 := by
      change (k u+carry k u)/10 = 0
      simpa only [kZero, Nat.zero_add] using bit_div_ten (carry k u) hcbit
    exact Or.inr ⟨hhHigh1, khigh0, kZero, mform, knextLow, hin1⟩

private theorem support_after_delta_one
    (E a b c delta epsilon zeta P Q R : Nat)
    (hs : NextSevenEightSupport E a b c delta epsilon zeta P Q R)
    (hd : delta = 1) :
    c = 1 ∧ (epsilon = 1 → E = 7) := by
  obtain ⟨_, _, _, _, _, hrows⟩ := hs
  rcases hrows with ⟨hE, hseven⟩ | ⟨hE, hc, height⟩
  · rcases hseven with ⟨hd0, hc0, he1, hz1, hP, hQ, hR⟩ |
        ⟨hd1, hc1, hP, hQ, hR⟩ <;> omega
  · rcases height with ⟨hd0, hP, hQ, hR⟩ |
        ⟨hd1, he0, hP, hQ, hR⟩ <;> omega

private theorem source_next_nine_in_range (L N j : Nat)
    (hj : j < L-4) (hN : N = L+2) : j+2 < N := by
  omega

/-- Preserve the accepted SAME-q two-growth facts and joint support, then
transport its first following nine. The source-specific current K-low is
one; the H-high-one transient belongs only to the E7 branch. -/
theorem physical_four_marker_seven_eight_next_nine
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
    e (j+2) = 9 →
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
      (nextColumns (nextColumns (nextColumns e N) N) N (j+1)) ∧
    NextNineTransfer e N (j+2) ∧
    carry (nextColumns (nextColumns e N) N) (j+2) = 1 ∧
    (carry (nextColumns e N) (N-(j+2)) = 1 → e (j+1) = 7) := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  change carry e N = 0 → carry h N = 0 → carry k N = 0 →
    (∀ i, i < N → m i ≤ 9) → (e (j+1) = 7 ∨ e (j+1) = 8) →
    e (j+2) = 9 → _
  intro hc0 hc1 hc2 hsmall hE78 hF
  obtain ⟨hcq, hW, hcg, hN, hs⟩ :=
    physical_four_marker_next_seven_eight
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour
      hc0 hc1 hc2 hsmall hE78
  change W = L+1 at hW
  change carry g W = 1 at hcg
  change N = L+2 at hN
  change NextSevenEightSupport (e (j+1))
    (carry e (j+2)) (carry h (j+2)) (carry k (j+2))
    (carry e (N-(j+2))) (carry h (N-(j+2))) (carry k (N-(j+2)))
    (h (j+1)) (k (j+1)) (m (j+1)) at hs
  have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
  have ea : Admissible N e := NormalizationBridge.admissible_next g W ga
  have hu : j+2 < N := source_next_nine_in_range L N j hj hN
  have htransfer : NextNineTransfer e N (j+2) :=
    physical_seven_eight_next_nine_transfer e N (j+2) ea hu
      hc0 hc1 hc2 hsmall hs.1 hs.2.1 hF
  have hd : carry e (N-(j+2)) = 1 := htransfer.2.2.1
  have hsource := support_after_delta_one
    (e (j+1)) (carry e (j+2)) (carry h (j+2)) (carry k (j+2))
    (carry e (N-(j+2))) (carry h (N-(j+2))) (carry k (N-(j+2)))
    (h (j+1)) (k (j+1)) (m (j+1)) hs hd
  exact ⟨hcq, hW, hcg, hN, hs, htransfer, hsource.1, hsource.2⟩

#print axioms physical_seven_eight_next_nine_transfer
#print axioms physical_four_marker_seven_eight_next_nine

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine
