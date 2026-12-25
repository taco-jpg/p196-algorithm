import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine

/-!
Following-column support for the source-four / preceding-seven-or-eight family.
The original nine guard is not assumed. Every physical port is a carry of
the same q/g/e/h/k/m history. The conclusions are necessary conditions only.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightFollowingColumn

open DecimalDigits FoldedDecimal
open ZeroGapFourMarkerNextSevenEight ZeroGapSevenEightNextNine

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The following coefficient and its three actual outer carry ports remain
correlated with the preceding coefficient and the current K-low carry. -/
def FollowingColumnSupport
    (F X c delta epsilon zeta : Nat) : Prop :=
  (F = 7 ∧
    ((delta = 0 ∧ c = 0 ∧ epsilon = 1 ∧ zeta = 1 ∧
        (X = 7 ∨ X = 8)) ∨
     (delta = 1 ∧ c = 1 ∧
        (X = 9 ∨ (X = 10 ∧ epsilon = 0 ∧ zeta = 0))))) ∨
  (F = 8 ∧ c = 1 ∧
    ((delta = 0 ∧
        ((epsilon = 0 ∧ (X = 2 ∨ X = 3 ∨ X = 4)) ∨
         (epsilon = 1 ∧ (X = 4 ∨ X = 5 ∨ X = 7 ∨ X = 8)))) ∨
     (delta = 1 ∧ epsilon = 0 ∧ (X = 9 ∨ X = 10 ∨ X = 12))))

/-- Literal next-column equations, including all three reflected inlets
and all three outgoing low carries. No inlet is independently selected. -/
def FollowingColumnEquations (e : Nat → Nat) (N u : Nat) : Prop :=
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  let d := carry e (N-(u+1))
  let t := carry h (N-(u+1))
  let z := carry k (N-(u+1))
  carry e u = 0 ∧ carry h u = 1 ∧
  d ≤ 1 ∧ t ≤ 1 ∧ z ≤ 1 ∧ carry k u ≤ 1 ∧
  carry e (N-u) = (e u+d)/10 ∧
  carry h (N-u) = (h u+t)/10 ∧
  carry k (N-u) = (k u+z)/10 ∧
  h u = e u%10+(e u+d)%10 ∧
  k u = (h u+1)%10+(h u+t)%10 ∧
  m u = (k u+carry k u)%10+(k u+z)%10 ∧
  carry e (u+1) = e u/10 ∧
  carry h (u+1) = (h u+1)/10 ∧
  carry k (u+1) = (k u+carry k u)/10 ∧ m u ≤ 9

private theorem bit_cases (b : Nat) (hb : b ≤ 1) : b = 0 ∨ b = 1 := by
  omega

private theorem zero_cut_small (X d : Nat)
    (hback : (X+d)/10 = 0) (hne : X ≠ 9) : X ≤ 8 := by
  omega

private theorem one_cut_lower (X d : Nat) (hd : d ≤ 1)
    (hback : (X+d)/10 = 1) : 9 ≤ X := by
  omega

private theorem low_following_balance (X H d : Nat)
    (hX : X ≤ 8) (hd : d ≤ 1)
    (hH : H = X%10+(X+d)%10) : H = 2*X+d := by
  omega

private theorem low_one_high_lower (X H d t : Nat)
    (hd : d ≤ 1) (ht : t ≤ 1) (hH : H = 2*X+d)
    (hhigh : (H+t)/10 = 1) : 4 ≤ X := by
  omega

private theorem low_zero_high_upper (X H d t : Nat)
    (hH : H = 2*X+d) (hhigh : (H+t)/10 = 0) : X ≤ 4 := by
  omega

private theorem bad_label_first_row (X H d : Nat)
    (hx : X = 6 ∨ X = 11) (hd : d ≤ 1)
    (hH : H = X%10+(X+d)%10) :
    H = 12+d ∨ H = 2+d := by
  rcases hx with hx | hx
  · left
    rw [hx] at hH
    omega
  · right
    rw [hx] at hH
    omega

private theorem bad_label_second_row (H K d t : Nat)
    (hd : d ≤ 1) (ht : t ≤ 1)
    (hH : H = 12+d ∨ H = 2+d)
    (hK : K = (H+1)%10+(H+t)%10) : 5 ≤ K ∧ K ≤ 8 := by
  rcases hH with hH | hH <;> constructor <;> omega

private theorem medium_final_large (K c z : Nat)
    (hlo : 5 ≤ K) (hhi : K ≤ 8) (hc : c ≤ 1) (hz : z ≤ 1) :
    9 < (K+c)%10+(K+z)%10 := by
  omega

private theorem following_bad_labels
    (X H K M c d t z : Nat)
    (hc : c ≤ 1) (hd : d ≤ 1) (ht : t ≤ 1) (hz : z ≤ 1)
    (hH : H = X%10+(X+d)%10)
    (hK : K = (H+1)%10+(H+t)%10)
    (hM : M = (K+c)%10+(K+z)%10) (hsmall : M ≤ 9) :
    X ≠ 6 ∧ X ≠ 11 := by
  have impossible : X = 6 ∨ X = 11 → False := by
    intro hx
    have hfirst := bad_label_first_row X H d hx hd hH
    obtain ⟨hklo, hkhi⟩ := bad_label_second_row H K d t hd ht hfirst hK
    have hlarge : 9 < M := by
      rw [hM]
      exact medium_final_large K c z hklo hkhi hc hz
    exact Nat.not_lt_of_ge hsmall hlarge
  constructor
  · intro hx
    exact impossible (Or.inl hx)
  · intro hx
    exact impossible (Or.inr hx)

private theorem low_four_impossible (H K d t z : Nat)
    (hd : d ≤ 1) (ht : t ≤ 1) (hz : z ≤ 1)
    (hH : H = 8+d) (hhigh : (H+t)/10 = 1)
    (hK : K = (H+1)%10+(H+t)%10)
    (hKhigh : (K+z)/10 = 1) : False := by
  have hd1 : d = 1 := by omega
  have ht1 : t = 1 := by omega
  have hH9 : H = 9 := by omega
  have hK0 : K = 0 := by
    simpa only [hH9, ht1] using hK
  omega

private theorem low_five_second_bound (H K d t : Nat)
    (hd : d ≤ 1) (ht : t ≤ 1) (hH : H = 10+d)
    (hK : K = (H+1)%10+(H+t)%10) : K ≤ 4 := by
  omega

private theorem low_five_impossible (H K d t z : Nat)
    (hd : d ≤ 1) (ht : t ≤ 1) (hz : z ≤ 1)
    (hH : H = 10+d) (hK : K = (H+1)%10+(H+t)%10)
    (hKhigh : (K+z)/10 = 1) : False := by
  have hKbound := low_five_second_bound H K d t hd ht hH hK
  omega

private theorem low_seven_set (X : Nat)
    (hlo : 4 ≤ X) (hhi : X ≤ 8)
    (hne4 : X ≠ 4) (hne5 : X ≠ 5) (hne6 : X ≠ 6) :
    X = 7 ∨ X = 8 := by
  omega

private theorem high_seven_set (X : Nat)
    (hlo : 9 ≤ X) (hhi : X ≤ 11) (hne11 : X ≠ 11) :
    X = 9 ∨ X = 10 := by
  omega

private theorem low_eight_zero_set (X : Nat)
    (hlo : 2 ≤ X) (hhi : X ≤ 4) :
    X = 2 ∨ X = 3 ∨ X = 4 := by
  omega

private theorem low_eight_one_set (X : Nat)
    (hlo : 4 ≤ X) (hhi : X ≤ 8) (hne6 : X ≠ 6) :
    X = 4 ∨ X = 5 ∨ X = 7 ∨ X = 8 := by
  omega

private theorem high_eight_set (X : Nat)
    (hlo : 9 ≤ X) (hhi : X ≤ 12) (hne11 : X ≠ 11) :
    X = 9 ∨ X = 10 ∨ X = 12 := by
  omega

private theorem ten_first_bound (H d : Nat) (hd : d ≤ 1)
    (hH : H = 10%10+(10+d)%10) : H ≤ 1 := by
  omega

private theorem small_first_second_bound (H K t : Nat)
    (hH : H ≤ 1) (ht : t ≤ 1)
    (hK : K = (H+1)%10+(H+t)%10) : K ≤ 4 := by
  omega

private theorem ten_high_ports (H K d t z : Nat)
    (hd : d ≤ 1) (ht : t ≤ 1) (hz : z ≤ 1)
    (hH : H = 10%10+(10+d)%10)
    (hK : K = (H+1)%10+(H+t)%10) :
    (H+t)/10 = 0 ∧ (K+z)/10 = 0 := by
  have hHbound := ten_first_bound H d hd hH
  have hKbound := small_first_second_bound H K t hHbound ht hK
  constructor <;> omega

/-- Only the already accepted preceding support is projected here.
Its three predecessor outputs are never recomputed or independently chosen. -/
private theorem support_from_equations
    (F X c delta epsilon zeta P Q R H K M d t z : Nat)
    (hs : NextSevenEightSupport F 0 1 c delta epsilon zeta P Q R)
    (hc : c ≤ 1) (hd : d ≤ 1) (ht : t ≤ 1) (hz : z ≤ 1)
    (hbackE : delta = (X+d)/10)
    (hbackH : epsilon = (H+t)/10)
    (hbackK : zeta = (K+z)/10)
    (hH : H = X%10+(X+d)%10)
    (hK : K = (H+1)%10+(H+t)%10)
    (hM : M = (K+c)%10+(K+z)%10) (hsmall : M ≤ 9)
    (hzero : delta = 0 → X ≤ 8)
    (hseven : F = 7 → X ≤ 11)
    (height : F = 8 → 2 ≤ X ∧ X ≤ 12) :
    FollowingColumnSupport F X c delta epsilon zeta := by
  obtain ⟨hne6, hne11⟩ :=
    following_bad_labels X H K M c d t z hc hd ht hz hH hK hM hsmall
  obtain ⟨_, _, _, hepsilon, _, hrows⟩ := hs
  dsimp only [FollowingColumnSupport]
  rcases hrows with ⟨hF7, hsevenRows⟩ | ⟨hF8, hc1, heightRows⟩
  · left
    refine ⟨hF7, ?_⟩
    rcases hsevenRows with ⟨hd0, hc0, he1, hz1, _, _, _⟩ |
        ⟨hd1, hc1, _, _, _⟩
    · left
      have hXhi := hzero hd0
      have hbalance := low_following_balance X H d hXhi hd hH
      have hHhigh : (H+t)/10 = 1 := hbackH.symm.trans he1
      have hKhigh : (K+z)/10 = 1 := hbackK.symm.trans hz1
      have hXlo := low_one_high_lower X H d t hd ht hbalance hHhigh
      have hne4 : X ≠ 4 := by
        intro hx
        have hHH : H = 8+d := by simpa only [hx] using hbalance
        exact low_four_impossible H K d t z hd ht hz hHH hHhigh hK hKhigh
      have hne5 : X ≠ 5 := by
        intro hx
        have hHH : H = 10+d := by simpa only [hx] using hbalance
        exact low_five_impossible H K d t z hd ht hz hHH hK hKhigh
      exact ⟨hd0, hc0, he1, hz1,
        low_seven_set X hXlo hXhi hne4 hne5 hne6⟩
    · right
      have hXlo := one_cut_lower X d hd (hbackE.symm.trans hd1)
      have hcases := high_seven_set X hXlo (hseven hF7) hne11
      refine ⟨hd1, hc1, ?_⟩
      rcases hcases with hx9 | hx10
      · exact Or.inl hx9
      · have hp := ten_high_ports H K d t z hd ht hz
          (by simpa only [hx10] using hH) hK
        exact Or.inr ⟨hx10, hbackH.trans hp.1, hbackK.trans hp.2⟩
  · right
    refine ⟨hF8, hc1, ?_⟩
    rcases heightRows with ⟨hd0, _, _, _⟩ | ⟨hd1, he0, _, _, _⟩
    · left
      have hXhi := hzero hd0
      have hbalance := low_following_balance X H d hXhi hd hH
      refine ⟨hd0, ?_⟩
      rcases bit_cases epsilon hepsilon with he0 | he1
      · have hXupper := low_zero_high_upper X H d t hbalance
          (hbackH.symm.trans he0)
        exact Or.inl ⟨he0, low_eight_zero_set X (height hF8).1 hXupper⟩
      · have hXlower := low_one_high_lower X H d t hd ht hbalance
          (hbackH.symm.trans he1)
        exact Or.inr ⟨he1, low_eight_one_set X hXlower hXhi hne6⟩
    · right
      exact ⟨hd1, he0, high_eight_set X
        (one_cut_lower X d hd (hbackE.symm.trans hd1)) (height hF8).2 hne11⟩

private theorem reflected_next_index (N u : Nat) :
    N-1-u = N-(u+1) := by
  omega

private theorem physical_following_support
    (e : Nat → Nat) (N u F P Q R : Nat)
    (ha : Admissible N e) (hu : u < N)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (hs : NextSevenEightSupport F
      (carry e u) (carry (nextColumns e N) u)
      (carry (nextColumns (nextColumns e N) N) u)
      (carry e (N-u)) (carry (nextColumns e N) (N-u))
      (carry (nextColumns (nextColumns e N) N) (N-u)) P Q R)
    (hseven : F = 7 → e u ≤ 11)
    (height : F = 8 → 2 ≤ e u ∧ e u ≤ 12) :
    FollowingColumnSupport F (e u)
      (carry (nextColumns (nextColumns e N) N) u)
      (carry e (N-u)) (carry (nextColumns e N) (N-u))
      (carry (nextColumns (nextColumns e N) N) (N-u)) ∧
    FollowingColumnEquations e N u ∧
    (carry e (N-u) = 0 → e u ≤ 8) ∧
    (e u = 9 → NextNineTransfer e N u) := by
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  have hcH : carry h N = 0 := hc1
  have hcK : carry k N = 0 := hc2
  change ∀ i, i < N → m i ≤ 9 at hsmall
  change NextSevenEightSupport F
    (carry e u) (carry h u) (carry k u)
    (carry e (N-u)) (carry h (N-u)) (carry k (N-u)) P Q R at hs
  have he0 : carry e u = 0 := hs.1
  have hh1 : carry h u = 1 := hs.2.1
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
  have hd : carry e (N-(u+1)) ≤ 1 := eb (N-(u+1)) (Nat.sub_le _ _)
  have ht : carry h (N-(u+1)) ≤ 1 := hb (N-(u+1)) (Nat.sub_le _ _)
  have hz : carry k (N-(u+1)) ≤ 1 := kb (N-(u+1)) (Nat.sub_le _ _)
  have hi := reflected_next_index N u
  have eback : carry e (N-u) = (e u+carry e (N-(u+1)))/10 := by
    simpa only [hi] using
      (folded_carry_transition e N u hu ha.2.2.2.1).2
  have hback : carry h (N-u) = (h u+carry h (N-(u+1)))/10 := by
    simpa only [hi] using
      (folded_carry_transition h N u hu haH.2.2.2.1).2
  have kback : carry k (N-u) = (k u+carry k (N-(u+1)))/10 := by
    simpa only [hi] using
      (folded_carry_transition k N u hu haK.2.2.2.1).2
  have emitH : h u = e u%10+(e u+carry e (N-(u+1)))%10 := by
    have he := folded_emission_no_overflow e N u hu ha.2.2.2.1 hc0
    change h u =
      (e u+carry e u)%10+(e u+carry e (N-1-u))%10 at he
    simpa only [hi, he0, Nat.add_zero] using he
  have emitK : k u = (h u+1)%10+(h u+carry h (N-(u+1)))%10 := by
    have he := folded_emission_no_overflow h N u hu haH.2.2.2.1 hcH
    change k u =
      (h u+carry h u)%10+(h u+carry h (N-1-u))%10 at he
    simpa only [hi, hh1] using he
  have emitM : m u = (k u+carry k u)%10+(k u+carry k (N-(u+1)))%10 := by
    have he := folded_emission_no_overflow k N u hu haK.2.2.2.1 hcK
    change m u =
      (k u+carry k u)%10+(k u+carry k (N-1-u))%10 at he
    simpa only [hi] using he
  have hnine : e u = 9 → NextNineTransfer e N u := by
    intro hnine
    exact physical_seven_eight_next_nine_transfer
      e N u ha hu hc0 hc1 hc2 hsmall he0 hh1 hnine
  have hzero : carry e (N-u) = 0 → e u ≤ 8 := by
    intro hdelta
    by_cases hnineHere : e u = 9
    · have hdelta1 : carry e (N-u) = 1 := (hnine hnineHere).2.2.1
      exact False.elim ((by decide : ¬ (0 : Nat) = 1)
        (hdelta.symm.trans hdelta1))
    · exact zero_cut_small (e u) (carry e (N-(u+1)))
        (eback.symm.trans hdelta) hnineHere
  have hs0 : NextSevenEightSupport F 0 1
      (carry k u) (carry e (N-u)) (carry h (N-u)) (carry k (N-u)) P Q R := by
    simpa only [he0, hh1] using hs
  have hcases := support_from_equations F (e u)
    (carry k u) (carry e (N-u)) (carry h (N-u)) (carry k (N-u))
    P Q R (h u) (k u) (m u)
    (carry e (N-(u+1))) (carry h (N-(u+1))) (carry k (N-(u+1)))
    hs0 hcbit hd ht hz eback hback kback emitH emitK emitM
    (hsmall u hu) hzero hseven height
  have elo : carry e (u+1) = e u/10 := by
    change (e u+carry e u)/10 = e u/10
    rw [he0, Nat.add_zero]
  have hlo : carry h (u+1) = (h u+1)/10 := by
    change (h u+carry h u)/10 = (h u+1)/10
    rw [hh1]
  refine ⟨hcases, ?_, hzero, hnine⟩
  dsimp only [FollowingColumnEquations]
  exact ⟨he0, hh1, hd, ht, hz, hcbit, eback, hback, kback,
    emitH, emitK, emitM, elo, hlo, rfl, hsmall u hu⟩

private theorem first_source_cases (A G p r : Nat)
    (hA : A = 5 ∨ A = 7 ∨ A = 8 ∨ A = 14 ∨ A = 16 ∨ A = 17)
    (hr : r ≤ 1) (hp : p = A/10)
    (hG : G+10*p = A+4+(A+r)/10) :
    (((A = 5 ∨ A = 14) ∧ G = 9) ∨
     ((A = 7 ∨ A = 16) ∧ G = 11) ∨
     ((A = 8 ∨ A = 17) ∧ G = 12)) := by
  rcases hA with h5 | h7 | h8 | h14 | h16 | h17 <;> omega

private theorem first_growth_cases (F G R : Nat)
    (hF : F = 7 ∨ F = 8) (hG : G = 9 ∨ G = 11 ∨ G = 12)
    (hR : R ≤ 1)
    (hE : F+10*((G+1)/10) = G+5+(G+R)/10) :
    (G+1)/10 = 1 ∧ (G+R)/10 = 1 ∧
      ((F = 7 ∧ G = 11) ∨ (F = 8 ∧ G = 12)) := by
  rcases hG with h9 | h11 | h12 <;> omega

private theorem preceding_source_shape (F A G p : Nat)
    (hp : p = A/10)
    (hA : ((A = 5 ∨ A = 14) ∧ G = 9) ∨
      ((A = 7 ∨ A = 16) ∧ G = 11) ∨
      ((A = 8 ∨ A = 17) ∧ G = 12))
    (hF : (F = 7 ∧ G = 11) ∨ (F = 8 ∧ G = 12)) :
    A = F+9*p ∧ G = F+4 := by
  omega

private theorem following_growth_bounds (F X V D R : Nat)
    (hV : V ≤ 18) (hR : R ≤ 1)
    (hD : D = (V+1)/10)
    (hrow : X+10*(D+1) = V+(F+4)+1+R) :
    (F = 7 → X ≤ 11) ∧ (F = 8 → 2 ≤ X ∧ X ≤ 12) := by
  constructor
  · intro hF
    rw [hF] at hrow
    omega
  · intro hF
    rw [hF] at hrow
    constructor <;> omega

private theorem source_positions (L W N j : Nat)
    (hj : j < L-4) (hW : W = L+1) (hN : N = L+2) :
    j+1 < L ∧ j+2 ≤ L ∧ j+1 < W ∧ j+2 < W ∧
      j+3 ≤ W ∧ j+2 < N := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem outer_first_index (L j : Nat) (hi : j+1 < L) :
    L-(j+1)+1 = L-j := by omega

private theorem outer_second_index (L j : Nat) (hi : j+2 < L) :
    L-(j+2)+1 = L-(j+1) := by omega

private theorem previous_one (j : Nat) : j+1-1 = j := by omega
private theorem previous_two (j : Nat) : j+2-1 = j+1 := by omega

private theorem reflected_one (L j : Nat) :
    L-1-(j+1) = L-(j+2) := by omega

private theorem growth_first_emission_reduce (F G c b : Nat)
    (he : F+10*(c+1) = G+14+1+b) :
    F+10*c = G+5+b := by omega

/-- Classify the following column without assuming that it is nine.
The original source history, growth clocks and preceding joint support
are retained. The accepted nine transfer is used only after its equality
has been supplied in the final conditional clause. -/
theorem physical_four_marker_seven_eight_following_column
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
      (nextColumns (nextColumns (nextColumns e N) N) N (j+1)) ∧
    q (j+1) = e (j+1)+9*carry q (j+2) ∧
    g (j+1) = e (j+1)+4 ∧
    FollowingColumnSupport (e (j+1)) (e (j+2))
      (carry (nextColumns (nextColumns e N) N) (j+2))
      (carry e (N-(j+2)))
      (carry (nextColumns e N) (N-(j+2)))
      (carry (nextColumns (nextColumns e N) N) (N-(j+2))) ∧
    FollowingColumnEquations e N (j+2) ∧
    (carry e (N-(j+2)) = 0 → e (j+2) ≤ 8) ∧
    (e (j+2) = 9 → NextNineTransfer e N (j+2)) := by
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
  intro hc0 hc1 hc2 hsmall hF
  obtain ⟨hcq, hW, hcg, hN, hs⟩ :=
    physical_four_marker_next_seven_eight
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour
      hc0 hc1 hc2 hsmall hF
  change W = L+1 at hW
  change carry g W = 1 at hcg
  change N = L+2 at hN
  change NextSevenEightSupport (e (j+1))
    (carry e (j+2)) (carry h (j+2)) (carry k (j+2))
    (carry e (N-(j+2))) (carry h (N-(j+2))) (carry k (N-(j+2)))
    (h (j+1)) (k (j+1)) (m (j+1)) at hs
  have haG : Admissible W g := NormalizationBridge.admissible_next q L ha
  have haE : Admissible N e := NormalizationBridge.admissible_next g W haG
  obtain ⟨hiQ1, hiQ2, hiG1, hiG2, hiG3, hiE2⟩ :=
    source_positions L W N j hj hW hN
  have hj4 : 4 ≤ j := Nat.le_trans (by decide : (4 : Nat) ≤ 6) hj0
  have hj5 : 5 ≤ j := Nat.le_trans (by decide : (5 : Nat) ≤ 6) hj0
  have neighbours :=
    ZeroGapMarkerNeighbourRestrictions.physical_nonempty_marker_neighbour_restrictions
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hc0 hc1 hc2 hsmall
  have hAset :
      q (j+1) = 5 ∨ q (j+1) = 7 ∨ q (j+1) = 8 ∨
      q (j+1) = 14 ∨ q (j+1) = 16 ∨ q (j+1) = 17 := by
    rcases neighbours with hfourCase | hsevenCase
    · exact hfourCase.2.1
    · exact False.elim ((by decide : ¬ (4 : Nat) = 7)
        (hfour.symm.trans hsevenCase.1))
  obtain ⟨_, _, qp, _, _, gp, _⟩ :=
    ZeroGapMarkerSecondGrowth.first_marker_two_step_output
      q L j ha h0 h1 h2 h3 hj5 hj hx hpre
  change (∀ i, 4 ≤ i → i ≤ j →
    carry q i = 1 ∧ carry q (L-i) = 0) at qp
  change (∀ i, 4 ≤ i → i ≤ j →
    carry g i = 0 ∧ carry g (W-i) = 1) at gp
  obtain ⟨_, _, hgj⟩ := ZeroGapMarkerOutput.first_marker_output_strip
    q L j ha h0 h1 h2 h3 hj4 hj hx hpre
  change g j = q j+10 at hgj
  have hgj14 : g j = 14 := by simpa only [hfour] using hgj
  have qloj : carry q j = 1 := (qp j hj4 (Nat.le_refl j)).1
  have qhij : carry q (L-j) = 0 := (qp j hj4 (Nat.le_refl j)).2
  have gloj : carry g j = 0 := (gp j hj4 (Nat.le_refl j)).1
  have ghij : carry g (W-j) = 1 := (gp j hj4 (Nat.le_refl j)).2
  have qlo1 : carry q (j+1) = 0 := by
    change (q j+carry q j)/10 = 0
    simpa only [hfour, qloj] using (show (4+1)/10 = (0 : Nat) by decide)
  have glo1 : carry g (j+1) = 1 := by
    change (g j+carry g j)/10 = 1
    simpa only [hgj14, gloj] using (show (14+0)/10 = (1 : Nat) by decide)
  let F := e (j+1)
  let A := q (j+1)
  let G := g (j+1)
  let V := g (j+2)
  let p := carry q (j+2)
  let r := carry q (L-(j+2))
  let R := carry g (W-(j+2))
  let D := carry g (j+3)
  have qb := carry_bounded q L ha.2.2.1
  have gb := carry_bounded g W haG.2.2.1
  have hpEq : p = A/10 := by
    change (q (j+1)+carry q (j+1))/10 = q (j+1)/10
    rw [qlo1, Nat.add_zero]
  have qbackA : carry q (L-(j+1)) = (A+r)/10 := by
    change carry q (L-(j+1)) =
      (q (j+1)+carry q (L-(j+2)))/10
    simpa only [reflected_one L j] using
      (folded_carry_transition q L (j+1) hiQ1 ha.2.2.2.1).2
  have glo2 : carry g (j+2) = (G+1)/10 := by
    change (G+carry g (j+1))/10 = (G+1)/10
    rw [glo1]
  have hDactual : D = (V+(G+1)/10)/10 := by
    change (V+carry g (j+2))/10 = (V+(G+1)/10)/10
    rw [glo2]
  have gbackG : carry g (W-(j+1)) = (G+R)/10 := by
    change carry g (W-(j+1)) =
      (g (j+1)+carry g (W-(j+2)))/10
    simpa only [reflected_one W j] using
      (folded_carry_transition g W (j+1) hiG1 haG.2.2.2.1).2
  have eqG : G+10*p = A+4+(A+r)/10 := by
    have he := next_column_overflow_interior q L (j+1)
      (Nat.succ_pos j) hiQ1 ha.2.2.2.1 hcq
    change G+10*(p+carry q (L-(j+1)+1)) =
      A+q (j+1-1)+carry q (j+1)+carry q (L-(j+1)) at he
    rw [outer_first_index L j hiQ1, previous_one j, hfour, qlo1, qhij, qbackA] at he
    simpa only [Nat.add_zero] using he
  have eqF : F+10*((G+1)/10) = G+5+(G+R)/10 := by
    have he := next_column_overflow_interior g W (j+1)
      (Nat.succ_pos j) hiG1 haG.2.2.2.1 hcg
    change F+10*(carry g (j+2)+carry g (W-(j+1)+1)) =
      G+g (j+1-1)+carry g (j+1)+carry g (W-(j+1)) at he
    rw [outer_first_index W j hiG1, previous_one j, hgj14,
      glo1, ghij, glo2, gbackG] at he
    exact growth_first_emission_reduce F G ((G+1)/10) ((G+R)/10) he
  have hsourceCases := first_source_cases A G p r hAset
    (qb (L-(j+2)) (Nat.sub_le _ _)) hpEq eqG
  have hGset : G = 9 ∨ G = 11 ∨ G = 12 := by
    rcases hsourceCases with h9 | h11 | h12
    · exact Or.inl h9.2
    · exact Or.inr (Or.inl h11.2)
    · exact Or.inr (Or.inr h12.2)
  obtain ⟨gLowOne, gHighOne, hFG⟩ :=
    first_growth_cases F G R hF hGset
      (gb (W-(j+2)) (Nat.sub_le _ _)) eqF
  obtain ⟨hAform, hGform⟩ :=
    preceding_source_shape F A G p hpEq hsourceCases hFG
  have hD : D = (V+1)/10 := by
    simpa only [gLowOne] using hDactual
  have eqX : e (j+2)+10*(D+1) = V+(F+4)+1+R := by
    have he := next_column_overflow_interior g W (j+2)
      (Nat.succ_pos (j+1)) hiG2 haG.2.2.2.1 hcg
    change e (j+2)+10*(D+carry g (W-(j+2)+1)) =
      V+g (j+2-1)+carry g (j+2)+R at he
    rw [outer_second_index W j hiG2, previous_two j, glo2, gbackG] at he
    rw [gLowOne, gHighOne] at he
    change e (j+2)+10*(D+1) = V+G+1+R at he
    simpa only [hGform] using he
  have hXrange := following_growth_bounds F (e (j+2)) V D R
    (haG.2.2.1 (j+2) hiG2) (gb (W-(j+2)) (Nat.sub_le _ _)) hD eqX
  obtain ⟨hcases, hequations, hzero, hnine⟩ :=
    physical_following_support e N (j+2) (e (j+1))
      (h (j+1)) (k (j+1)) (m (j+1))
      haE hiE2 hc0 hc1 hc2 hsmall hs hXrange.1 hXrange.2
  exact ⟨hcq, hW, hcg, hN, hs, hAform, hGform, hcases, hequations, hzero, hnine⟩

#print axioms physical_four_marker_seven_eight_following_column

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightFollowingColumn
