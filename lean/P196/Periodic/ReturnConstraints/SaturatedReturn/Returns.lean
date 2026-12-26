import P196.Periodic.ReturnConstraints.SaturatedReturn.Bounds

namespace PaperSaturatedReturn

open DecimalDigits Lychrel196 DecimalQuantitativeMass

theorem saturated_step (n K c : Nat) (hn : 0 < n)
    (hs : Saturated n K c) (hc : Extreme c)
    (hw : 2*(K+1) < decimalLength (step n)) : Saturated (step n) (K+1) c := by
  obtain ⟨d,L,hd,hs⟩ := hs
  have hn' : 0 < step n := by change 0 < n+reverse10 n; omega
  obtain ⟨e,J,he⟩ := canonical_exists (step n) hn'
  rw [decimalLength_of_canonical (step n) e J he] at hw
  exact ⟨e,J,he,center_step n d e L J K c hd he hs hc hw⟩

theorem saturated_widen (n K H c : Nat) (hs : Saturated n K c)
    (hKH : K ≤ H) (hw : 2*H < decimalLength n) : Saturated n H c := by
  obtain ⟨d,L,hd,hs⟩ := hs
  rw [decimalLength_of_canonical n d L hd] at hw
  exact ⟨d,L,hd,center_widen d L K H c hs hKH hw⟩

theorem saturated_propagate (n K H c s : Nat) (hn : 0 < n)
    (hs : Saturated n K c) (hc : Extreme c) (hH : K+s ≤ H)
    (hw : ∀ i, i ≤ s → 2*H < decimalLength (orbit n i)) :
    Saturated (orbit n s) (K+s) c := by
  induction s with
  | zero => simpa only [orbit, Nat.add_zero] using hs
  | succ s ih =>
    have hprev := ih (by omega) (fun i hi => hw i (by omega))
    have hwide := hw (s+1) (by omega)
    have hstep := saturated_step (orbit n s) (K+s) c (orbit_positive n hn s)
      hprev hc (by change 2*(K+s+1) < decimalLength (orbit n (s+1)); omega)
    simpa only [orbit, Nat.add_assoc] using hstep

/-- An explicit late-time threshold derived from the existing actual
canonical width-growth theorem, not an assumed unboundedness hypothesis. -/
theorem late_width (n H t : Nat) (hn : 0 < n) (ht : 4*(2*H+3) ≤ t) :
    2*H+2 < decimalLength (orbit n t) := by
  obtain ⟨d,L,hd⟩ := canonical_exists n hn
  obtain ⟨e,J,he,hlo,_⟩ := DecimalWidthGrowth.numeric_width_bounds n d L t hd
  rw [decimalLength_of_canonical (orbit n t) e J he]
  have hp := hd.1
  omega

theorem bounded_gap_cover (times : Nat → Nat) (G t : Nat)
    (hstrict : ∀ j, times j < times (j+1))
    (hgap : ∀ j, times (j+1) ≤ times j+G) (hstart : times 0 ≤ t) :
    ∃ j, times j ≤ t ∧ t < times (j+1) ∧ t-times j < G := by
  have cover : ∀ u, times 0 ≤ u → ∃ j, times j ≤ u ∧ u < times (j+1) := by
    intro u
    induction u with
    | zero =>
      intro h
      exact ⟨0,h,by have := hstrict 0; omega⟩
    | succ u ih =>
      intro h
      by_cases hprev : times 0 ≤ u
      · obtain ⟨j,hj,hnext⟩ := ih hprev
        by_cases hlt : u+1 < times (j+1)
        · exact ⟨j,by omega,hlt⟩
        · exact ⟨j+1,by omega,by have := hstrict (j+1); omega⟩
      · exact ⟨0,h,by have := hstrict 0; omega⟩
  obtain ⟨j,hj,hn⟩ := cover t hstart
  exact ⟨j,hj,hn,by have := hgap j; omega⟩

/-- Bounded-gap returns force every sufficiently late state into the
larger saturated class. No condition on intermediate phases is supplied. -/
theorem bounded_gap_eventually (n K G : Nat) (times : Nat → Nat)
    (hn : 0 < n) (hstrict : ∀ j, times j < times (j+1))
    (hgap : ∀ j, times (j+1)-times j ≤ G)
    (hs : ∀ j, Saturated (orbit n (times j)) K 0 ∨ Saturated (orbit n (times j)) K 9) :
    ∃ T, ∀ t, (Saturated (orbit n (T+t)) (K+G) 0 ∨
      Saturated (orbit n (T+t)) (K+G) 9) ∧
      2*(K+G)+2 ≤ decimalLength (orbit n (T+t)) := by
  let H := K+G
  let W := 4*(2*H+3)
  let T := times 0+W+G
  have hg : ∀ j, times (j+1) ≤ times j+G := by
    intro j
    have h1 := hstrict j
    have h2 := hgap j
    omega
  refine ⟨T,?_⟩
  intro t
  obtain ⟨j,hj,hnext,hdiff⟩ := bounded_gap_cover times G (T+t) hstrict hg
    (by dsimp [T]; omega)
  have hjwide : W ≤ times j := by dsimp [T] at *; omega
  have hsplit : times j+(T+t-times j) = T+t := by omega
  have hW : 2*H+2 < decimalLength (orbit n (T+t)) :=
    late_width n H (T+t) hn (by dsimp [T,W]; omega)
  have transfer : ∀ c, Extreme c → Saturated (orbit n (times j)) K c →
      Saturated (orbit n (T+t)) H c := by
    intro c hc hsource
    have hp := saturated_propagate (orbit n (times j)) K H c (T+t-times j)
      (orbit_positive n hn (times j)) hsource hc (by dsimp [H]; omega) (by
        intro i _
        rw [←LychrelCertificates.orbit_add]
        have hwide := late_width n H (times j+i) hn (by change W ≤ times j+i; omega)
        omega)
    rw [←LychrelCertificates.orbit_add, hsplit] at hp
    exact saturated_widen (orbit n (T+t)) (K+(T+t-times j)) H c hp
      (by dsimp [H]; omega) (by omega)
  refine ⟨?_,by dsimp [H] at hW; omega⟩
  rcases hs j with hz | hnine
  · exact Or.inl (transfer 0 (Or.inl rfl) hz)
  · exact Or.inr (transfer 9 (Or.inr rfl) hnine)

/-- REPORT_219 Section4: no positive ordinary decimal orbit returns with
bounded gaps to a saturated zero/nine center with bounded end blocks. -/
theorem no_bounded_gap_returns (n K G : Nat) (times : Nat → Nat)
    (hn : 0 < n) (hK : 0 < K) (hG : 0 < G)
    (hstrict : ∀ j, times j < times (j+1))
    (hgap : ∀ j, times (j+1)-times j ≤ G)
    (hs : ∀ j, Saturated (orbit n (times j)) K 0 ∨ Saturated (orbit n (times j)) K 9) :
    False := by
  obtain ⟨T,ht⟩ := bounded_gap_eventually n K G times hn hstrict hgap hs
  apply no_persistent_union (orbit n T) (K+G) (by omega)
  · intro t
    rw [←LychrelCertificates.orbit_add]
    exact (ht t).1
  · intro t
    rw [←LychrelCertificates.orbit_add]
    exact (ht t).2

/-- The fixed-period template consequence, allowing either saturated
digit at each return and leaving every intermediate phase unrestricted. -/
theorem no_fixed_period_returns (n K start period : Nat)
    (hn : 0 < n) (hK : 0 < K) (hp : 0 < period)
    (hs : ∀ j, Saturated (orbit n (start+period*j)) K 0 ∨
      Saturated (orbit n (start+period*j)) K 9) : False := by
  apply no_bounded_gap_returns n K period (fun j => start+period*j) hn hK hp
  · intro j
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  · intro j
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  · exact hs

end PaperSaturatedReturn
