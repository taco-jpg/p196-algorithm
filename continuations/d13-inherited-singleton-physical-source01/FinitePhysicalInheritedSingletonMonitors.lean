import P196.UniformSixRelaxationProbe.FiniteSingletonPrefixCodec
import P196.UniformSixRelaxationProbe.EvenEightSharedDepth
import P196.UniformSixRelaxationProbe.EvenEightSixteenTurn
import P196.UniformSixRelaxationProbe.EvenEightTwelveHidden

/-! Physical nonoccurrence for the three original singleton-prefix components.
All tokens use the same E and fixed column k. The original margins are4/4/6
at k, throughout the observation horizon. The accepted physical theorems
are applied at c=k+1 without a replacement witness or hidden period.
Terminal inlets have no fixed value. Stored tuples and Entry remain open. -/
namespace UniformSixRelaxationProbe.FinitePhysicalInheritedSingletonMonitors
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

abbrev Token := FiniteSingletonPrefixCodec.Token

theorem fields_first_noWord {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s k n : Nat)
    (ht : s+n≤T) (hk : k+3<M)
    (ho : ∀ u, s≤u → u<s+n → origin u+4≤k)
    (xs : Nat → Token)
    (hphase : ∀ j, j<n → (xs j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → (xs j).value.val=Fields.column E (s+j) k)
    (hinlet : ∀ j, j<n → (xs j).low.val=Fields.inlet E (s+j) k) :
    FinitePrefixMonitor.NoWord 8 FiniteSingletonPrefixCodec.firstPredicate xs n := by
  intro a ha hm
  have h0 := hm 0 (by decide)
  have h1 := hm 1 (by decide)
  have h2 := hm 2 (by decide)
  have h3 := hm 3 (by decide)
  have h4 := hm 4 (by decide)
  have h5 := hm 5 (by decide)
  have h6 := hm 6 (by decide)
  have h7 := hm 7 (by decide)
  simp [FiniteSingletonPrefixCodec.firstPredicate] at h0 h1 h2 h3 h4 h5 h6 h7
  have hv : ∀ j, j<8 →
      (xs (a+j)).value.val=Fields.column E (s+a+j) k := by
    intro j hj
    simpa only [Nat.add_assoc] using hcolumn (a+j) (by omega)
  have hl : ∀ j, j<8 →
      (xs (a+j)).low.val=Fields.inlet E (s+a+j) k := by
    intro j hj
    simpa only [Nat.add_assoc] using hinlet (a+j) (by omega)
  have heven : (s+a)%2=0 := by
    have hp := hphase a (by omega)
    have hz := h0.1
    omega
  have hmargin : ∀ u, s+a≤u → u≤s+a+7 → origin u+5≤k+1 := by
    intro u hu hu'
    have hh := ho u (by omega) (by omega)
    omega
  have hb : 7≤Fields.column E (s+a+7) k ∧
      Fields.column E (s+a+7) k≤9 :=
    EvenEightSharedDepth.even_eleven_two_four_six_fourteen_nine_zero_next_bounds
      E h (s+a) (k+1) (by omega) (by omega) heven hmargin
      ((hv 0 (by decide)).symm.trans h0.2.1)
      ((hv 1 (by decide)).symm.trans h1.2.1)
      ((hv 2 (by decide)).symm.trans h2.2.1)
      ((hv 3 (by decide)).symm.trans h3.2.1)
      ((hv 4 (by decide)).symm.trans h4.2.1)
      ((hv 5 (by decide)).symm.trans h5.2.1)
      ((hv 6 (by decide)).symm.trans h6.2.1)
      ((hl 0 (by decide)).symm.trans h0.2.2)
      ((hl 1 (by decide)).symm.trans h1.2.2)
      ((hl 2 (by decide)).symm.trans h2.2.2)
      ((hl 3 (by decide)).symm.trans h3.2.2)
      ((hl 4 (by decide)).symm.trans h4.2.2)
      ((hl 5 (by decide)).symm.trans h5.2.2)
      ((hl 6 (by decide)).symm.trans h6.2.2)
  have hlast := hv 7 (by decide)
  rcases h7.2 with hbad | hbad <;> omega

theorem fields_second_noWord {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s k n : Nat)
    (ht : s+n≤T) (hk : k+3<M)
    (ho : ∀ u, s≤u → u<s+n → origin u+4≤k)
    (xs : Nat → Token)
    (hphase : ∀ j, j<n → (xs j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → (xs j).value.val=Fields.column E (s+j) k)
    (hinlet : ∀ j, j<n → (xs j).low.val=Fields.inlet E (s+j) k) :
    FinitePrefixMonitor.NoWord 8 FiniteSingletonPrefixCodec.secondPredicate xs n := by
  intro a ha hm
  have h0 := hm 0 (by decide)
  have h1 := hm 1 (by decide)
  have h2 := hm 2 (by decide)
  have h3 := hm 3 (by decide)
  have h4 := hm 4 (by decide)
  have h5 := hm 5 (by decide)
  have h6 := hm 6 (by decide)
  have h7 := hm 7 (by decide)
  simp [FiniteSingletonPrefixCodec.secondPredicate] at h0 h1 h2 h3 h4 h5 h6 h7
  have hv : ∀ j, j<8 →
      (xs (a+j)).value.val=Fields.column E (s+a+j) k := by
    intro j hj
    simpa only [Nat.add_assoc] using hcolumn (a+j) (by omega)
  have hl : ∀ j, j<8 →
      (xs (a+j)).low.val=Fields.inlet E (s+a+j) k := by
    intro j hj
    simpa only [Nat.add_assoc] using hinlet (a+j) (by omega)
  have heven : (s+a)%2=0 := by
    have hp := hphase a (by omega)
    have hz := h0.1
    omega
  have hmargin : ∀ u, s+a≤u → u≤s+a+7 → origin u+5≤k+1 := by
    intro u hu hu'
    have hh := ho u (by omega) (by omega)
    omega
  have hb : 2≤Fields.column E (s+a+7) k ∧
      Fields.column E (s+a+7) k≤6 :=
    EvenEightSixteenTurn.even_eight_sixteen_fourteen_nine_zero_zero_zero_next_bounds
      E h (s+a) (k+1) (by omega) (by omega) heven hmargin
      ((hv 0 (by decide)).symm.trans h0.2.1)
      ((hv 1 (by decide)).symm.trans h1.2.1)
      ((hv 2 (by decide)).symm.trans h2.2.1)
      ((hv 3 (by decide)).symm.trans h3.2.1)
      ((hv 4 (by decide)).symm.trans h4.2.1)
      ((hv 5 (by decide)).symm.trans h5.2.1)
      ((hv 6 (by decide)).symm.trans h6.2.1)
      ((hl 0 (by decide)).symm.trans h0.2.2)
      ((hl 1 (by decide)).symm.trans h1.2.2)
      ((hl 2 (by decide)).symm.trans h2.2.2)
      ((hl 3 (by decide)).symm.trans h3.2.2)
      ((hl 4 (by decide)).symm.trans h4.2.2)
      ((hl 5 (by decide)).symm.trans h5.2.2)
      ((hl 6 (by decide)).symm.trans h6.2.2)
  have hlast := hv 7 (by decide)
  rcases h7.2 with hbad | hbad <;> omega

theorem fields_twelve_noWord {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s k n : Nat)
    (ht : s+n≤T) (hk : k+3<M)
    (ho : ∀ u, s≤u → u<s+n → origin u+6≤k)
    (xs : Nat → Token)
    (hphase : ∀ j, j<n → (xs j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → (xs j).value.val=Fields.column E (s+j) k)
    (hinlet : ∀ j, j<n → (xs j).low.val=Fields.inlet E (s+j) k) :
    FinitePrefixMonitor.NoWord 12 FiniteSingletonPrefixCodec.twelvePredicate xs n := by
  intro a ha hm
  have h0 := hm 0 (by decide)
  have h1 := hm 1 (by decide)
  have h2 := hm 2 (by decide)
  have h3 := hm 3 (by decide)
  have h4 := hm 4 (by decide)
  have h5 := hm 5 (by decide)
  have h6 := hm 6 (by decide)
  have h7 := hm 7 (by decide)
  have h8 := hm 8 (by decide)
  have h9 := hm 9 (by decide)
  have h10 := hm 10 (by decide)
  have h11 := hm 11 (by decide)
  simp [FiniteSingletonPrefixCodec.twelvePredicate] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have hv : ∀ j, j<12 →
      (xs (a+j)).value.val=Fields.column E (s+a+j) k := by
    intro j hj
    simpa only [Nat.add_assoc] using hcolumn (a+j) (by omega)
  have hl : ∀ j, j<12 →
      (xs (a+j)).low.val=Fields.inlet E (s+a+j) k := by
    intro j hj
    simpa only [Nat.add_assoc] using hinlet (a+j) (by omega)
  have heven : (s+a)%2=0 := by
    have hp := hphase a (by omega)
    have hz := h0.1
    omega
  have hmargin : ∀ u, s+a≤u → u≤s+a+11 → origin u+7≤k+1 := by
    intro u hu hu'
    have hh := ho u (by omega) (by omega)
    omega
  exact EvenEightTwelveHidden.no_even_eight_twelve_successor_trace
    E h (s+a) (k+1) (by omega) (by omega) heven hmargin
    ((hv 0 (by decide)).symm.trans h0.2.1)
    ((hv 1 (by decide)).symm.trans h1.2.1)
    ((hv 2 (by decide)).symm.trans h2.2.1)
    ((hv 3 (by decide)).symm.trans h3.2.1)
    ((hv 4 (by decide)).symm.trans h4.2.1)
    ((hv 5 (by decide)).symm.trans h5.2.1)
    ((hv 6 (by decide)).symm.trans h6.2.1)
    ((hv 7 (by decide)).symm.trans h7.2.1)
    ((hv 8 (by decide)).symm.trans h8.2.1)
    ((hv 9 (by decide)).symm.trans h9.2.1)
    ((hv 10 (by decide)).symm.trans h10.2.1)
    ((hv 11 (by decide)).symm.trans h11.2)
    ((hl 0 (by decide)).symm.trans h0.2.2)
    ((hl 1 (by decide)).symm.trans h1.2.2)
    ((hl 2 (by decide)).symm.trans h2.2.2)
    ((hl 3 (by decide)).symm.trans h3.2.2)
    ((hl 4 (by decide)).symm.trans h4.2.2)
    ((hl 5 (by decide)).symm.trans h5.2.2)
    ((hl 6 (by decide)).symm.trans h6.2.2)
    ((hl 7 (by decide)).symm.trans h7.2.2)
    ((hl 8 (by decide)).symm.trans h8.2.2)
    ((hl 9 (by decide)).symm.trans h9.2.2)
    ((hl 10 (by decide)).symm.trans h10.2.2)

#print axioms fields_first_noWord
#print axioms fields_second_noWord
#print axioms fields_twelve_noWord
end UniformSixRelaxationProbe.FinitePhysicalInheritedSingletonMonitors
