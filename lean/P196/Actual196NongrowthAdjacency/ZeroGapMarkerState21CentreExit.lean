import P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip

/-!
Finite termination of a physical state-21 nine strip started in the left half.
The starting inequality 2*u <= N is explicit. The proof uses the even-centre
carry collision or the admissible odd-centre parity, followed by the existing
physical first-non-nine endpoint. No automaton or finite graph census is used.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit

open DecimalDigits FoldedDecimal
open ZeroGapMarkerState21NineStrip
  (State21Ports physical_state21_nine_strip physical_state21_first_non_nine)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Constructive finite interval selection; it does not assume an exit exists. -/
private theorem interval_nines_or_first_exit
    (e : Nat → Nat) (u d : Nat) :
    (∀ i, u ≤ i → i < u+d → e i = 9) ∨
    ∃ v, u ≤ v ∧ v < u+d ∧ e v ≠ 9 ∧
      ∀ i, u ≤ i → i < v → e i = 9 := by
  induction d with
  | zero =>
      left
      intro i hui hi
      exact False.elim ((Nat.not_lt_of_ge hui) hi)
  | succ d ih =>
      rcases ih with hall | hfirst
      · by_cases hlast : e (u+d) = 9
        · left
          intro i hui hi
          by_cases hbefore : i < u+d
          · exact hall i hui hbefore
          · have heq : i = u+d := by omega
            simpa only [heq] using hlast
        · right
          exact ⟨u+d, by omega, Nat.lt_succ_self (u+d), hlast, hall⟩
      · right
        obtain ⟨v, huv, hv, hnine, hstrip⟩ := hfirst
        exact ⟨v, huv, Nat.lt_trans hv (Nat.lt_succ_self (u+d)), hnine, hstrip⟩

/-- All arithmetic in the centre split is confined to these two Nat inputs. -/
private theorem centre_cut_data
    (N u : Nat) (hN : 0 < N) (hu : 2*u ≤ N) :
    u ≤ (N+1)/2 ∧ (N+1)/2 ≤ N ∧
    ((N%2 = 0 ∧ N-(N+1)/2 = (N+1)/2) ∨
      (N%2 = 1 ∧ u ≤ N/2 ∧ N/2 < (N+1)/2 ∧ N/2 < N ∧
        N/2 = N-1-N/2)) := by
  have hr := Nat.mod_lt N (by decide : 0 < 2)
  have hd := Nat.mod_add_div N 2
  have hr' := Nat.mod_lt (N+1) (by decide : 0 < 2)
  have hd' := Nat.mod_add_div (N+1) 2
  have huc : u ≤ (N+1)/2 := by omega
  have hcN : (N+1)/2 ≤ N := by omega
  refine ⟨huc, hcN, ?_⟩
  by_cases heven : N%2 = 0
  · left
    exact ⟨heven, by omega⟩
  · right
    have hodd : N%2 = 1 := by omega
    exact ⟨hodd, by omega, by omega, by omega, by omega⟩

private theorem offset_reaches_cut (u c : Nat) (h : u ≤ c) :
    u+(c-u) = c := by omega

private theorem before_centre_cut (N v : Nat) (h : v < (N+1)/2) :
    2*v < N := by omega

private theorem centre_position_inside (N v : Nat) (h : 2*v < N) :
    v < N := by omega

/-- A state-21 strip started at a left-half cut has a first non-nine column
strictly before an even centre cut, or at/before the odd centre column. -/
theorem physical_state21_first_non_nine_before_centre
    (e : Nat → Nat) (N u : Nat) (ha : Admissible N e)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hu : 2*u ≤ N) (hp : State21Ports e N u) :
    ∃ v, u ≤ v ∧ 2*v < N ∧ e v ≠ 9 ∧
      ∀ i, u ≤ i → i < v → e i = 9 := by
  let c := (N+1)/2
  obtain ⟨huc, hcN, hparity⟩ := centre_cut_data N u ha.1 hu
  change u ≤ c at huc
  change c ≤ N at hcN
  have hcover := offset_reaches_cut u c huc
  rcases interval_nines_or_first_exit e u (c-u) with hall | hfirst
  · have hstrip : ∀ i, u ≤ i → i < c → e i = 9 := by
      simpa only [hcover] using hall
    rcases hparity with heven | hodd
    · obtain ⟨_, hcollision⟩ := heven
      change N-c = c at hcollision
      have hports : State21Ports e N c :=
        (physical_state21_nine_strip e N u c ha hc0 hc1 hc2 huc hcN hp hstrip).1
          c huc (Nat.le_refl c)
      have hlo : carry e c = 0 := hports.1
      have hhi : carry e c = 1 := by
        simpa only [hcollision] using hports.2.2.2.1
      exact False.elim (Nat.zero_ne_one (hlo.symm.trans hhi))
    · obtain ⟨_, hucentre, hbefore, hinside, hmirror⟩ := hodd
      have hnine : e (N/2) = 9 := hstrip (N/2) hucentre hbefore
      have heven := ha.2.2.2.2 (N/2) hinside hmirror
      rw [hnine] at heven
      exact False.elim ((by decide : ¬ 9%2 = 0) heven)
  · obtain ⟨v, huv, hv, hnine, hstrip⟩ := hfirst
    have hvcut : v < (N+1)/2 := by simpa only [hcover] using hv
    exact ⟨v, huv, before_centre_cut N v hvcut, hnine, hstrip⟩

/-- The same finite first exit carries all six physical ports and the
three output-nine rows, with exit label 14, 17, or 18. -/
theorem physical_state21_centre_exit
    (e : Nat → Nat) (N u : Nat) (ha : Admissible N e)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (hu : 2*u ≤ N) (hp : State21Ports e N u) :
    ∃ v, u ≤ v ∧ 2*v < N ∧ e v ≠ 9 ∧
      (∀ i, u ≤ i → i < v → e i = 9) ∧
      (∀ i, u ≤ i → i ≤ v → State21Ports e N i) ∧
      (∀ i, u ≤ i → i < v →
        nextColumns e N i = 9 ∧
        nextColumns (nextColumns e N) N i = 9 ∧
        nextColumns (nextColumns (nextColumns e N) N) N i = 9) ∧
      (e v = 14 ∨ e v = 17 ∨ e v = 18) := by
  obtain ⟨v, huv, hcentre, hnine, hstrip⟩ :=
    physical_state21_first_non_nine_before_centre e N u ha hc0 hc1 hc2 hu hp
  have hv := centre_position_inside N v hcentre
  obtain ⟨hports, hout, hlabels⟩ := physical_state21_first_non_nine
    e N u v ha hc0 hc1 hc2 hsmall huv hv hp hstrip hnine
  exact ⟨v, huv, hcentre, hnine, hstrip, hports, hout, hlabels⟩


private theorem odd_centre_index (N v : Nat) (h : N = 2*v+1) :
    v < N ∧ N-1-v = v := by omega

/-- If the physical exit is exactly the odd centre, the same centre
equations remove 14, while admissibility removes 17; the label is 18. -/
theorem physical_state21_odd_centre_exit_is_eighteen
    (e : Nat → Nat) (N v : Nat) (ha : Admissible N e)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (hp : State21Ports e N v) (hcentre : N = 2*v+1) :
    e v = 18 := by
  let h := nextColumns e N
  obtain ⟨hi, hmirror⟩ := odd_centre_index N v hcentre
  have heven := ha.2.2.2.2 v hi hmirror.symm
  have hnine : e v ≠ 9 := by
    intro h9
    rw [h9] at heven
    exact (by decide : ¬ 9%2 = 0) heven
  have hempty : ∀ i, v ≤ i → i < v → e i = 9 := by
    intro i hvi hiv
    exact False.elim ((Nat.not_lt_of_ge hvi) hiv)
  obtain ⟨_, _, hlabels⟩ := physical_state21_first_non_nine
    e N v v ha hc0 hc1 hc2 hsmall (Nat.le_refl v) hi hp hempty hnine
  rcases hlabels with h14 | h17 | h18
  · have elo : carry e v = 0 := hp.1
    have hlo : carry h v = 0 := hp.2.1
    have hhi : carry h (N-v) = 1 := hp.2.2.2.2.1
    have haH : Admissible N h := by
      simpa only [nextWidth, hc0, if_true] using
        NormalizationBridge.admissible_next e N ha
    have hH : h v = 8 := by
      have hout := folded_emission_no_overflow e N v hi ha.2.2.2.1 hc0
      simpa only [h14, hmirror, elo] using hout
    have hback := (folded_carry_transition h N v hi haH.2.2.2.1).2
    rw [hhi, hH, hmirror, hlo] at hback
    exact False.elim ((by decide : ¬ (1 : Nat) = (8+0)/10) hback)
  · rw [h17] at heven
    exact False.elim ((by decide : ¬ 17%2 = 0) heven)
  · exact h18

#print axioms physical_state21_first_non_nine_before_centre
#print axioms physical_state21_centre_exit
#print axioms physical_state21_odd_centre_exit_is_eighteen

end P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit
