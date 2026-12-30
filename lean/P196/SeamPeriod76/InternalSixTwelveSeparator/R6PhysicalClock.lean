import P196.SeamPeriod76.PhysicalNormalizationBridge.Ports
import P196.SeamPeriod76.InternalSixTwelveSeparator.R6ClockAlgebra

/-! A finite scalar-clock implication extracted from original accepted N76
edges. The historical column label c is read at actual junction index c-22.
All carries are the two actual normalizations, and all index bounds are proved.
No model rows, independent carry assignments or infinite scalar trace are assumed. -/
namespace N76Construction.R6Separator

open Agent120.Neutral MovingWall N76AssemblyMod11 N76PhysicalBridge

set_option Elab.async false
set_option maxHeartbeats 2000000

private theorem displacement_mono {t u : Nat} (h : t ≤ u) :
    displacement t ≤ displacement u := by
  unfold displacement
  omega

private theorem physical_index (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (t c : Nat) (ht : t < 76) (hc : 22 ≤ c) (hci : c < 40 + displacement t) :
    c - 22 < (edge Q t).J.length := by
  rw [source_length Q t ht (hQ t ht)]
  omega

private theorem low_bit (Q : Nat → List Nat) (t c : Nat)
    (h : mwedgeOK 10 (edge Q t) = true) :
    0 ≤ A Q t c ∧ A Q t c ≤ 1 := by
  have hb := lowCarry_le h (c - 22)
  unfold A
  omega

private theorem high_bit (Q : Nat → List Nat) (t c : Nat)
    (h : mwedgeOK 10 (edge Q t) = true) :
    0 ≤ B Q t c ∧ B Q t c ≤ 1 := by
  have hb := highCarry_le h (c - 22)
  unfold B
  omega

/-- A growth edge whose same historical column changes 6 to 12 restricts
its predecessor coefficient and the predecessor's actual low digit. -/
theorem even_predecessor (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true)
    (t c : Nat) (ht : t + 1 < 76) (he : t % 2 = 0)
    (hc : 24 ≤ c) (hci : c < 40 + displacement t)
    (h0 : P Q t c = 6) (h1 : P Q (t + 1) c = 12) :
    (P Q t (c - 1) = 6 ∨ P Q t (c - 1) = 15) ∧
      P Q t (c - 1) + A Q t (c - 1) - 10 * A Q t c ≤ 7 := by
  have hc0 := physical_index Q hQ t c (by omega) (by omega) hci
  have hc1 := physical_index Q hQ (t + 1) c ht (by omega)
    (by have hm := displacement_mono (show t ≤ t + 1 by omega); omega)
  have hl0 := physical_index Q hQ t (c - 1) (by omega) (by omega) (by omega)
  have a0 := low_bit Q t c (hE t (by omega))
  have a1 := low_bit Q t (c + 1) (hE t (by omega))
  have al := low_bit Q t (c - 1) (hE t (by omega))
  have b0 := high_bit Q t c (hE t (by omega))
  have b1 := high_bit Q t (c + 1) (hE t (by omega))
  have bl := high_bit Q t (c - 1) (hE t (by omega))
  have lc := physical_low_interval Q t c (by omega) hc0
  have hc' := physical_high_interval Q t c (by omega) hc0
  have ll := physical_low_interval Q t (c - 1) (by omega) hl0
  have hl := physical_high_interval Q t (c - 1) (by omega) hl0
  have hs := physical_transition Q t c (by omega) (by omega)
    (hE t (by omega)) hc0 hc1
  have hg : growth t = 1 := by simp only [growth, he]
  have hcsub : c - 1 + 1 = c := by omega
  rw [hg] at hs
  simp only [hcsub] at ll hl hs
  have ha : A Q t (c + 1) = 0 := by omega
  have hb : B Q t c = 0 := by omega
  apply R6ClockAlgebra.decimal_predecessor
    (P Q t (c - 1)) (A Q t (c - 1)) (A Q t c) (B Q t (c - 1))
  all_goals omega

/-- Four consecutive values 6,12,6,12 force the two middle values of the
preceding historical column. This is a finite implication of actual edges. -/
theorem clock_left_step (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true)
    (t c : Nat) (ht : t + 3 < 76) (he : t % 2 = 0)
    (hc : 24 ≤ c) (hci : c < 40 + displacement t)
    (h0 : P Q t c = 6) (h1 : P Q (t + 1) c = 12)
    (h2 : P Q (t + 2) c = 6) (h3 : P Q (t + 3) c = 12) :
    P Q (t + 1) (c - 1) = 12 ∧ P Q (t + 2) (c - 1) = 6 := by
  have he2 : (t + 2) % 2 = 0 := by omega
  have hm := displacement_mono (show t ≤ t + 2 by omega)
  have hx := even_predecessor Q hQ hE t c (by omega) he hc hci h0 h1
  have hz := even_predecessor Q hQ hE (t + 2) c (by omega) he2 hc
    (by omega) h2 (by simpa only [Nat.add_assoc] using h3)
  have ix (s d : Nat) (hs : t ≤ s ∧ s ≤ t + 3) (hd : 22 ≤ d ∧ d ≤ c) :
      d - 22 < (edge Q s).J.length := by
    apply physical_index Q hQ s d (by omega) hd.1
    have hm := displacement_mono hs.1
    omega
  have hg0 : growth t = 1 := by simp only [growth, he]
  have hg1 : growth (t + 1) = 0 := by
    have ho : (t + 1) % 2 = 1 := by omega
    simp only [growth, ho]
  have hlstep := physical_transition Q t (c - 1) (by omega) (by omega)
    (hE t (by omega)) (ix t (c - 1) (by omega) (by omega))
      (ix (t + 1) (c - 1) (by omega) (by omega))
  have hprev := physical_high_interval Q t (c - 2) (by omega)
    (ix t (c - 2) (by omega) (by omega))
  have c1 : c - 1 + 1 = c := by omega
  have c2 : c - 1 - 1 = c - 2 := by omega
  have c3 : c - 2 + 1 = c - 1 := by omega
  rw [hg0] at hlstep
  simp only [c1, c2, c3] at hlstep hprev
  have hy : P Q (t + 1) (c - 1) ≤ 16 := by omega
  have ac := low_bit Q (t + 1) c (hE (t + 1) (by omega))
  have an := low_bit Q (t + 1) (c + 1) (hE (t + 1) (by omega))
  have al := low_bit Q (t + 1) (c - 1) (hE (t + 1) (by omega))
  have bc := high_bit Q (t + 1) c (hE (t + 1) (by omega))
  have bn := high_bit Q (t + 1) (c + 1) (hE (t + 1) (by omega))
  have bl := high_bit Q (t + 1) (c - 1) (hE (t + 1) (by omega))
  have lc := physical_low_interval Q (t + 1) c (by omega)
    (ix (t + 1) c (by omega) (by omega))
  have hc' := physical_high_interval Q (t + 1) c (by omega)
    (ix (t + 1) c (by omega) (by omega))
  have sc := physical_transition Q (t + 1) c (by omega) (by omega)
    (hE (t + 1) (by omega)) (ix (t + 1) c (by omega) (by omega))
    (ix (t + 2) c (by omega) (by omega))
  have ll := physical_low_interval Q (t + 1) (c - 1) (by omega)
    (ix (t + 1) (c - 1) (by omega) (by omega))
  have hl := physical_high_interval Q (t + 1) (c - 1) (by omega)
    (ix (t + 1) (c - 1) (by omega) (by omega))
  have sl := physical_transition Q (t + 1) (c - 1) (by omega) (by omega)
    (hE (t + 1) (by omega)) (ix (t + 1) (c - 1) (by omega) (by omega))
    (ix (t + 2) (c - 1) (by omega) (by omega))
  rw [hg1] at sc sl
  have t2 : t + 1 + 1 = t + 2 := by omega
  simp only [Nat.sub_zero, c1, t2] at sc sl ll hl
  have ha : A Q (t + 1) (c + 1) = 1 := by omega
  have hb : B Q (t + 1) c = 1 := by omega
  have hai : A Q (t + 1) c = 1 := by omega
  apply R6ClockAlgebra.odd_fold
    (P Q (t + 1) (c - 1)) (P Q (t + 2) (c - 1))
    (A Q (t + 1) (c - 1)) (B Q (t + 1) (c - 1))
  all_goals omega

#print axioms even_predecessor
#print axioms clock_left_step

end N76Construction.R6Separator
