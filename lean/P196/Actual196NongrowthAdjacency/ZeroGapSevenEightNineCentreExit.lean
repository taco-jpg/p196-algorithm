import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip
import P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre

/-!
A literal nine in the E-low-zero / H-low-one family has a first non-nine
before the centre. Every exit label is constrained by the same three
actual nongrowth rows. The final K-high carry is never chosen independently.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit

open DecimalDigits FoldedDecimal
open ZeroGapSevenEightNextNine ZeroGapSevenEightNineStrip
  ZeroGapFourMarkerNextSevenEight

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem exit_source_lower (E d : Nat)
    (hd : d ≤ 1) (hback : (E+d)/10 = 1) (hne : E ≠ 9) :
    10 ≤ E := by
  omega

private theorem exit_emission_balance (E H d : Nat)
    (hlo : 10 ≤ E) (hhi : E ≤ 18) (hd : d ≤ 1)
    (hH : H = E%10+(E+d)%10) : H+20 = 2*E+d := by
  omega

private theorem bad_exit_middle_range (H K d t : Nat)
    (hd : d ≤ 1) (ht : t ≤ 1)
    (hH : H = 2+d ∨ H = 12+d)
    (hK : K = (H+1)%10+(H+t)%10) : 5 ≤ K ∧ K ≤ 8 := by
  rcases hH with hH | hH <;> constructor <;> omega

private theorem medium_final_output_large (K c z : Nat)
    (hlo : 5 ≤ K) (hhi : K ≤ 8) (hc : c ≤ 1) (hz : z ≤ 1) :
    9 < (K+c)%10+(K+z)%10 := by
  omega

private theorem balance_eleven (H d : Nat) (h : H+20 = 22+d) :
    H = 2+d := by
  omega

private theorem balance_sixteen (H d : Nat) (h : H+20 = 32+d) :
    H = 12+d := by
  omega

private theorem zero_high_exit_upper (E H d t : Nat)
    (hbalance : H+20 = 2*E+d) (ht : t ≤ 1)
    (hhigh : (H+t)/10 = 0) : E ≤ 14 := by
  omega

private theorem one_high_exit_lower (E H d t : Nat)
    (hbalance : H+20 = 2*E+d) (hd : d ≤ 1)
    (hhigh : (H+t)/10 = 1) (ht : t ≤ 1) : 14 ≤ E := by
  omega

private theorem zero_high_exit_set (E : Nat)
    (hlo : 10 ≤ E) (hhi : E ≤ 14) (hne : E ≠ 11) :
    E = 10 ∨ E = 12 ∨ E = 13 ∨ E = 14 := by
  omega

private theorem one_high_exit_set (E : Nat)
    (hlo : 14 ≤ E) (hhi : E ≤ 18) (hne : E ≠ 16) :
    E = 14 ∨ E = 15 ∨ E = 17 ∨ E = 18 := by
  omega

private theorem scalar_exit_labels
    (E H K M d t z c epsilon : Nat)
    (hE : E ≤ 18) (hd : d ≤ 1) (ht : t ≤ 1)
    (hz : z ≤ 1) (hc : c ≤ 1)
    (hbackE : (E+d)/10 = 1)
    (hbackH : epsilon = (H+t)/10)
    (hH : H = E%10+(E+d)%10)
    (hK : K = (H+1)%10+(H+t)%10)
    (hM : M = (K+c)%10+(K+z)%10)
    (hsmall : M ≤ 9) (hne : E ≠ 9) :
    (epsilon = 0 → E = 10 ∨ E = 12 ∨ E = 13 ∨ E = 14) ∧
    (epsilon = 1 → E = 14 ∨ E = 15 ∨ E = 17 ∨ E = 18) := by
  have hElow := exit_source_lower E d hd hbackE hne
  have hbalance := exit_emission_balance E H d hElow hE hd hH
  have hne11 : E ≠ 11 := by
    intro h11
    have hHH : H = 2+d :=
      balance_eleven H d (by simpa only [h11] using hbalance)
    obtain ⟨hKlo, hKhi⟩ :=
      bad_exit_middle_range H K d t hd ht (Or.inl hHH) hK
    have hlarge : 9 < M := by
      rw [hM]
      exact medium_final_output_large K c z hKlo hKhi hc hz
    exact Nat.not_lt_of_ge hsmall hlarge
  have hne16 : E ≠ 16 := by
    intro h16
    have hHH : H = 12+d :=
      balance_sixteen H d (by simpa only [h16] using hbalance)
    obtain ⟨hKlo, hKhi⟩ :=
      bad_exit_middle_range H K d t hd ht (Or.inr hHH) hK
    have hlarge : 9 < M := by
      rw [hM]
      exact medium_final_output_large K c z hKlo hKhi hc hz
    exact Nat.not_lt_of_ge hsmall hlarge
  constructor
  · intro he0
    have hquot : (H+t)/10 = 0 := hbackH.symm.trans he0
    exact zero_high_exit_set E hElow
      (zero_high_exit_upper E H d t hbalance ht hquot) hne11
  · intro he1
    have hquot : (H+t)/10 = 1 := hbackH.symm.trans he1
    exact one_high_exit_set E
      (one_high_exit_lower E H d t hbalance hd hquot ht) hE hne16

private theorem reflected_next_index (N i : Nat) :
    N-1-i = N-(i+1) := by
  omega

private theorem actual_exit_labels
    (e : Nat → Nat) (N v : Nat) (ha : Admissible N e) (hv : v < N)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (he0 : carry e v = 0) (hh1 : carry (nextColumns e N) v = 1)
    (hehigh : carry e (N-v) = 1) (hne : e v ≠ 9) :
    (carry (nextColumns e N) (N-v) = 0 →
      e v = 10 ∨ e v = 12 ∨ e v = 13 ∨ e v = 14) ∧
    (carry (nextColumns e N) (N-v) = 1 →
      e v = 14 ∨ e v = 15 ∨ e v = 17 ∨ e v = 18) := by
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  have hcH : carry h N = 0 := hc1
  have hcK : carry k N = 0 := hc2
  change carry h v = 1 at hh1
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
  have hi := reflected_next_index N v
  have eback : (e v+carry e (N-(v+1)))/10 = 1 := by
    have he := (folded_carry_transition e N v hv ha.2.2.2.1).2
    simpa only [hi, hehigh] using he.symm
  have hback : carry h (N-v) = (h v+carry h (N-(v+1)))/10 := by
    simpa only [hi] using
      (folded_carry_transition h N v hv haH.2.2.2.1).2
  have emitH : h v = e v%10+(e v+carry e (N-(v+1)))%10 := by
    have he := folded_emission_no_overflow e N v hv ha.2.2.2.1 hc0
    change h v =
      (e v+carry e v)%10+(e v+carry e (N-1-v))%10 at he
    simpa only [hi, he0, Nat.add_zero] using he
  have emitK : k v = (h v+1)%10+(h v+carry h (N-(v+1)))%10 := by
    have he := folded_emission_no_overflow h N v hv haH.2.2.2.1 hcH
    change k v =
      (h v+carry h v)%10+(h v+carry h (N-1-v))%10 at he
    simpa only [hi, hh1] using he
  have emitM : m v =
      (k v+carry k v)%10+(k v+carry k (N-(v+1)))%10 := by
    have he := folded_emission_no_overflow k N v hv haK.2.2.2.1 hcK
    change m v =
      (k v+carry k v)%10+(k v+carry k (N-1-v))%10 at he
    simpa only [hi] using he
  exact scalar_exit_labels (e v) (h v) (k v) (m v)
    (carry e (N-(v+1))) (carry h (N-(v+1)))
    (carry k (N-(v+1))) (carry k v) (carry h (N-v))
    (ha.2.2.1 v hv)
    (eb (N-(v+1)) (Nat.sub_le _ _))
    (hb (N-(v+1)) (Nat.sub_le _ _))
    (kb (N-(v+1)) (Nat.sub_le _ _))
    (kb v (Nat.le_of_lt hv))
    eback hback emitH emitK emitM (hsmall v hv) hne

/-- Finite interval selection, with no assumed exit. -/
private theorem interval_nines_or_first_exit (e : Nat → Nat) (u d : Nat) :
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

private theorem centre_cut_data (N u : Nat) (hN : 0 < N) (hu : 2*u ≤ N) :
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

private theorem strict_of_le_ne (u v : Nat) (hle : u ≤ v) (hne : u ≠ v) :
    u < v := by omega

private theorem before_centre_cut (N v : Nat) (h : v < (N+1)/2) :
    2*v < N := by omega

private theorem centre_position_inside (N v : Nat) (h : 2*v < N) :
    v < N := by omega

private theorem half_start_inside (N u : Nat) (hN : 0 < N) (hu : 2*u ≤ N) :
    u < N := by omega

private theorem first_exit_from_closed_e_ports
    (e : Nat → Nat) (N u : Nat) (ha : Admissible N e)
    (hu : 2*u ≤ N) (hnine : e u = 9)
    (hinitial : carry e u = 0 ∧ carry e (N-u) = 1)
    (htransport : ∀ v, u < v → v ≤ N →
      (∀ i, u ≤ i → i < v → e i = 9) →
      carry e v = 0 ∧ carry e (N-v) = 1) :
    ∃ v, u < v ∧ 2*v < N ∧ e v ≠ 9 ∧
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
      have hports : carry e c = 0 ∧ carry e (N-c) = 1 := by
        by_cases heq : u = c
        · simpa only [heq] using hinitial
        · exact htransport c (strict_of_le_ne u c huc heq) hcN hstrip
      have hhi : carry e c = 1 := by
        simpa only [hcollision] using hports.2
      exact False.elim (Nat.zero_ne_one (hports.1.symm.trans hhi))
    · obtain ⟨_, hucentre, hbefore, hinside, hmirror⟩ := hodd
      have h9 : e (N/2) = 9 := hstrip (N/2) hucentre hbefore
      have heven := ha.2.2.2.2 (N/2) hinside hmirror
      rw [h9] at heven
      exact False.elim ((by decide : ¬ 9%2 = 0) heven)
  · obtain ⟨v, huv, hv, hnot, hstrip⟩ := hfirst
    have hvcut : v < (N+1)/2 := by simpa only [hcover] using hv
    have hne : u ≠ v := by
      intro heq
      exact hnot (by simpa only [heq] using hnine)
    exact ⟨v, strict_of_le_ne u v huv hne,
      before_centre_cut N v hvcut, hnot, hstrip⟩

/-- A starting nine has a first non-nine before the centre, with the
complete correlated strip and exit labels for its actual H-high family. -/
theorem physical_seven_eight_nine_centre_exit
    (e : Nat → Nat) (N u : Nat) (ha : Admissible N e)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (hu : 2*u ≤ N)
    (he0 : carry e u = 0) (hh1 : carry (nextColumns e N) u = 1)
    (hnine : e u = 9) :
    ∃ v, u < v ∧ 2*v < N ∧ e v ≠ 9 ∧
      (∀ i, u ≤ i → i < v → e i = 9) ∧
      NineStripTransfer e N u v ∧
      (carry (nextColumns e N) (N-u) = 0 →
        e v = 10 ∨ e v = 12 ∨ e v = 13 ∨ e v = 14) ∧
      (carry (nextColumns e N) (N-u) = 1 →
        e v = 14 ∨ e v = 15 ∨ e v = 17 ∨ e v = 18) := by
  have firstStep := physical_seven_eight_next_nine_transfer
    e N u ha (half_start_inside N u ha.1 hu)
    hc0 hc1 hc2 hsmall he0 hh1 hnine
  have htransport : ∀ v, u < v → v ≤ N →
      (∀ i, u ≤ i → i < v → e i = 9) →
      carry e v = 0 ∧ carry e (N-v) = 1 := by
    intro v huv hv hstrip
    have hs := physical_seven_eight_nine_strip
      e N u v ha huv hv hc0 hc1 hc2 hsmall he0 hh1 hstrip
    have hp := hs.1 v (Nat.le_of_lt huv) (Nat.le_refl v)
    exact ⟨hp.1, hp.2.2.1⟩
  obtain ⟨v, huv, hcentre, hne, hstrip⟩ :=
    first_exit_from_closed_e_ports e N u ha hu hnine
      ⟨he0, firstStep.2.2.1⟩ htransport
  have hv := centre_position_inside N v hcentre
  have hs := physical_seven_eight_nine_strip
    e N u v ha huv (Nat.le_of_lt hv) hc0 hc1 hc2 hsmall he0 hh1 hstrip
  have hp := hs.1 v (Nat.le_of_lt huv) (Nat.le_refl v)
  have hlabels := actual_exit_labels e N v ha hv hc0 hc1 hc2 hsmall
    hp.1 hp.2.1 hp.2.2.1 hne
  refine ⟨v, huv, hcentre, hne, hstrip, hs, ?_, ?_⟩
  · intro hzero
    exact hlabels.1 (hp.2.2.2.trans hzero)
  · intro hone
    exact hlabels.2 (hp.2.2.2.trans hone)

private theorem source_half_width (L N j : Nat)
    (hN : N = L+2) (hbound : 2*j+4 ≤ L) : 2*(j+2) ≤ N := by
  omega

/-- Retain all accepted SAME-q growth, support and first-nine facts.
The half-width premise comes from the accepted full physical centre bound;
the new exit uses the same literal e/h/k/m history. -/
theorem physical_four_marker_seven_eight_nine_centre_exit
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
    (carry (nextColumns e N) (N-(j+2)) = 1 → e (j+1) = 7) ∧
    ∃ v, j+2 < v ∧ 2*v < N ∧ e v ≠ 9 ∧
      (∀ i, j+2 ≤ i → i < v → e i = 9) ∧
      NineStripTransfer e N (j+2) v ∧
      (carry (nextColumns e N) (N-(j+2)) = 0 →
        e v = 10 ∨ e v = 12 ∨ e v = 13 ∨ e v = 14) ∧
      (carry (nextColumns e N) (N-(j+2)) = 1 →
        e v = 14 ∨ e v = 15 ∨ e v = 17 ∨ e v = 18) := by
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
  intro hc0 hc1 hc2 hsmall hE78 hnine
  obtain ⟨hcq, hW, hcg, hN, hs, hfirst, hk1, htransient⟩ :=
    physical_four_marker_seven_eight_next_nine
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour
      hc0 hc1 hc2 hsmall hE78 hnine
  change W = L+1 at hW
  change carry g W = 1 at hcg
  change N = L+2 at hN
  change NextNineTransfer e N (j+2) at hfirst
  have hbound :=
    ZeroGapFourMarkerNearestCentre.physical_four_marker_centre_bound
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour hc0 hc1 hc2 hsmall
  have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
  have ea : Admissible N e := NormalizationBridge.admissible_next g W ga
  have hexit := physical_seven_eight_nine_centre_exit e N (j+2) ea
    hc0 hc1 hc2 hsmall (source_half_width L N j hN hbound)
    hfirst.1 hfirst.2.1 hnine
  exact ⟨hcq, hW, hcg, hN, hs, hfirst, hk1, htransient, hexit⟩

private theorem odd_centre_indices (N v : Nat) (h : N = 2*v+1) :
    v < N ∧ N-1-v = v := by
  constructor <;> omega

private theorem eighteen_centre_output_large (c : Nat) (hc : c ≤ 1) :
    9 < (18+c)%10+(18+c)%10 := by
  omega

private theorem odd_filtered_exit_labels (E epsilon : Nat)
    (heven : E%2 = 0) (hepsilon : epsilon ≤ 1) (hne14 : E ≠ 14)
    (hzero : epsilon = 0 → E = 10 ∨ E = 12 ∨ E = 13 ∨ E = 14)
    (hone : epsilon = 1 → E = 14 ∨ E = 15 ∨ E = 17 ∨ E = 18) :
    (E = 10 ∨ E = 12 ∨ E = 18) ∧
    (epsilon = 0 → E = 10 ∨ E = 12) ∧
    (epsilon = 1 → E = 18) := by
  omega

/-- At an odd centre the same physical exit is 10, 12 or 18.
The H-high-zero family gives 10 or 12; H-high one gives 18.
The proof keeps the actual K-low free and excludes 14 through its
actual H=8, K=18, final-output-at-least-16 centre profile. -/
theorem physical_seven_eight_nine_odd_centre_exit_cases
    (e : Nat → Nat) (N v : Nat) (ha : Admissible N e)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (he0 : carry e v = 0) (hh1 : carry (nextColumns e N) v = 1)
    (hehigh : carry e (N-v) = 1) (hcentre : N = 2*v+1) :
    (e v = 10 ∨ e v = 12 ∨ e v = 18) ∧
    (carry (nextColumns e N) (N-v) = 0 → e v = 10 ∨ e v = 12) ∧
    (carry (nextColumns e N) (N-v) = 1 → e v = 18) := by
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  have hcH : carry h N = 0 := hc1
  have hcK : carry k N = 0 := hc2
  change carry h v = 1 at hh1
  change ∀ i, i < N → m i ≤ 9 at hsmall
  obtain ⟨hv, hmirror⟩ := odd_centre_indices N v hcentre
  have heven := ha.2.2.2.2 v hv hmirror.symm
  have hnine : e v ≠ 9 := by
    intro h9
    rw [h9] at heven
    exact (by decide : ¬ 9%2 = 0) heven
  have hlabels := actual_exit_labels
    e N v ha hv hc0 hc1 hc2 hsmall he0 hh1 hehigh hnine
  have haH : Admissible N h := by
    simpa only [nextWidth, hc0, if_true] using
      NormalizationBridge.admissible_next e N ha
  have haK : Admissible N k := by
    simpa only [nextWidth, hcH, if_true] using
      NormalizationBridge.admissible_next h N haH
  have hbit := carry_bounded h N haH.2.2.1 (N-v) (Nat.sub_le _ _)
  have kbit := carry_bounded k N haK.2.2.1 v (Nat.le_of_lt hv)
  have hnot14 : e v ≠ 14 := by
    intro h14
    have hH8 : h v = 8 := by
      have he := folded_emission_no_overflow e N v hv ha.2.2.2.1 hc0
      change h v =
        (e v+carry e v)%10+(e v+carry e (N-1-v))%10 at he
      simpa only [h14, hmirror, he0, Nat.add_zero, Nat.reduceMod] using he
    have hK18 : k v = 18 := by
      have he := folded_emission_no_overflow h N v hv haH.2.2.2.1 hcH
      change k v =
        (h v+carry h v)%10+(h v+carry h (N-1-v))%10 at he
      simpa only [hH8, hmirror, hh1] using he
    have hM : m v = (18+carry k v)%10+(18+carry k v)%10 := by
      have he := folded_emission_no_overflow k N v hv haK.2.2.2.1 hcK
      change m v =
        (k v+carry k v)%10+(k v+carry k (N-1-v))%10 at he
      simpa only [hK18, hmirror] using he
    have hlarge : 9 < m v := by
      rw [hM]
      exact eighteen_centre_output_large (carry k v) kbit
    exact Nat.not_lt_of_ge (hsmall v hv) hlarge
  exact odd_filtered_exit_labels (e v) (carry h (N-v))
    heven hbit hnot14 hlabels.1 hlabels.2

#print axioms physical_seven_eight_nine_centre_exit
#print axioms physical_four_marker_seven_eight_nine_centre_exit
#print axioms physical_seven_eight_nine_odd_centre_exit_cases

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit
