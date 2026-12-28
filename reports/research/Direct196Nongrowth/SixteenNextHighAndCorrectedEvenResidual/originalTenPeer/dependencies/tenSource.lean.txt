import P196.Direct196Nongrowth.NongrowingReflectedZeroOneOneHighExit
import P196.Direct196Nongrowth.GrowingSeventeenNineFutureObstruction
import P196.Direct196Nongrowth.GrowingElevenTwoSevenHighPrefix

/-! SOURCE_ONLY_UNCOMPILED.
Necessary fourth-column profiles on the SAME rows and actual growing G.
The E/Q guard is literal; following G/E/Q reflected carries stay free.
No occurrence, realizability, selected r6, or global closure is claimed. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Direct196Nongrowth
namespace P196.Direct196Nongrowth.GrowingSeventeenFourthProfiles

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem column_constraints (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧
    backCarry q L i≤1 ∧ backCarry q L (i+1)≤1 ∧
    10*carry q (i+1)≤q i+carry q i ∧
    q i+carry q i≤10*carry q (i+1)+9 ∧
    10*backCarry q L i≤q i+backCarry q L (i+1) ∧
    q i+backCarry q L (i+1)≤10*backCarry q L i+9 := by
  have hBound := ha.2.2.1 i hi
  have hLow := carry_bounded q L ha.2.2.1 i (by omega)
  have hLowNext := carry_bounded q L ha.2.2.1 (i+1) (by omega)
  have hBack := back_bit q L i ha
  have hBackNext := back_bit q L (i+1) ha
  have hLEq := column_equation q i
  have hLBound := output_bounded q i
  have hBEq := back_column_equation q L i ha.2.2.2.1 hi
  have hBBound : backOutput q L i≤9 := output_bounded q (L-1-i)
  omega

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem low_growing_value
    (g e n b c : Nat) (hG : g ≤ 8) (hC : c ≤ 1)
    (hLow : 10 * n ≤ g + 1) (hBack : 10 * b ≤ g + c)
    (hBalance : e + 10 * (n + 1) = g + 18 + b) :
    n = 0 ∧ b = 0 ∧ e = g + 8 := by
  have hN : n = 0 := by omega
  have hB : b = 0 := by omega
  exact ⟨hN, hB, by omega⟩

private theorem high_growing_value
    (g e n b c : Nat) (hG : 10 ≤ g)
    (hN : n ≤ 1) (hB : b ≤ 1)
    (hLow : g + 1 ≤ 10 * n + 9) (hBack : g + c ≤ 10 * b + 9)
    (hBalance : e + 10 * (n + 1) = g + 18 + b) :
    n = 1 ∧ b = 1 ∧ e + 1 = g := by
  have hNOne : n = 1 := by omega
  have hBOne : b = 1 := by omega
  exact ⟨hNOne, hBOne, by omega⟩

private theorem lower_one_guard_excludes_eight_twelve_thirteen
    (x a b : Nat) (hGuard : DoubleLowGuard x (1 + a) b) :
    x ≠ 8 ∧ x ≠ 12 ∧ x ≠ 13 := by
  have hNotThree := double_guard_excludes_three x (1 + a) b hGuard
  refine ⟨?_, ?_, ?_⟩
  · intro hEight
    rw [hEight] at hNotThree
    exact hNotThree (by decide)
  · intro hTwelve
    rw [hTwelve] at hGuard
    unfold DoubleLowGuard at hGuard
    omega
  · intro hThirteen
    rw [hThirteen] at hNotThree
    exact hNotThree (by decide)

def FourthProfiles (u v r g e ua va ra gn gb : Nat) : Prop :=
  [u,v,r,g,e,ua,va,ra,gn,gb] = [7,15,10,1,9,0,0,1,0,0] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb] = [7,15,11,2,10,0,1,0,0,0] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb] = [7,15,11,3,11,0,1,1,0,0] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb] = [7,16,13,6,14,1,1,0,0,0] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb] = [7,16,13,7,15,1,1,1,0,0] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb] = [8,17,14,8,16,0,0,0,0,0] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb] = [8,17,15,10,9,0,1,0,1,1] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb] = [8,17,15,11,10,0,1,1,1,1] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb] = [8,18,16,12,11,1,0,0,1,1] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb] = [8,18,17,15,14,1,1,1,1,1]

private theorem profiles_of_three_balances
    (u v r g e ua va ra gn gb : Nat)
    (hU : u = 7 ∨ u = 8)
    (hUA : ua ≤ 1) (hVA : va ≤ 1) (hRA : ra ≤ 1)
    (hUV : v = 2 * u + 1 + ua)
    (hVR : r + 20 = 2 * v + va)
    (hRG : g + 20 = 2 * r + ra)
    (hSmall : g ≤ 8 → gn = 0 ∧ gb = 0 ∧ e = g + 8)
    (hLarge : 10 ≤ g → gn = 1 ∧ gb = 1 ∧ e + 1 = g)
    (hNotNine : g ≠ 9)
    (hNotEight : e ≠ 8) (hNotTwelve : e ≠ 12) (hNotThirteen : e ≠ 13) :
    FourthProfiles u v r g e ua va ra gn gb := by
  have hUACases : ua = 0 ∨ ua = 1 := by omega
  have hVACases : va = 0 ∨ va = 1 := by omega
  have hRACases : ra = 0 ∨ ra = 1 := by omega
  rcases hU with hUeq | hUeq
  · rcases hUACases with hUAeq | hUAeq
    · rcases hVACases with hVAeq | hVAeq
      · rcases hRACases with hRAeq | hRAeq
        · have hV : v = 15 := by simpa only [hUeq, hUAeq] using hUV
          have hR : r = 10 := Nat.add_right_cancel
            (show r + 20 = 10 + 20 by simpa only [hV, hVAeq] using hVR)
          have hG : g = 0 := Nat.add_right_cancel
            (show g + 20 = 0 + 20 by simpa only [hR, hRAeq] using hRG)
          have hPorts := hSmall (by rw [hG]; decide)
          have hE : e = 8 := by simpa only [hG] using hPorts.2.2
          exact False.elim (hNotEight hE)
        · have hV : v = 15 := by simpa only [hUeq, hUAeq] using hUV
          have hR : r = 10 := Nat.add_right_cancel
            (show r + 20 = 10 + 20 by simpa only [hV, hVAeq] using hVR)
          have hG : g = 1 := Nat.add_right_cancel
            (show g + 20 = 1 + 20 by simpa only [hR, hRAeq] using hRG)
          have hPorts := hSmall (by rw [hG]; decide)
          have hE : e = 9 := by simpa only [hG] using hPorts.2.2
          unfold FourthProfiles
          exact Or.inl (by simp only [hUeq, hV, hR, hG, hE, hUAeq, hVAeq, hRAeq, hPorts.1, hPorts.2.1])
      · rcases hRACases with hRAeq | hRAeq
        · have hV : v = 15 := by simpa only [hUeq, hUAeq] using hUV
          have hR : r = 11 := Nat.add_right_cancel
            (show r + 20 = 11 + 20 by simpa only [hV, hVAeq] using hVR)
          have hG : g = 2 := Nat.add_right_cancel
            (show g + 20 = 2 + 20 by simpa only [hR, hRAeq] using hRG)
          have hPorts := hSmall (by rw [hG]; decide)
          have hE : e = 10 := by simpa only [hG] using hPorts.2.2
          unfold FourthProfiles
          exact Or.inr (Or.inl (by simp only [hUeq, hV, hR, hG, hE, hUAeq, hVAeq, hRAeq, hPorts.1, hPorts.2.1]))
        · have hV : v = 15 := by simpa only [hUeq, hUAeq] using hUV
          have hR : r = 11 := Nat.add_right_cancel
            (show r + 20 = 11 + 20 by simpa only [hV, hVAeq] using hVR)
          have hG : g = 3 := Nat.add_right_cancel
            (show g + 20 = 3 + 20 by simpa only [hR, hRAeq] using hRG)
          have hPorts := hSmall (by rw [hG]; decide)
          have hE : e = 11 := by simpa only [hG] using hPorts.2.2
          unfold FourthProfiles
          exact Or.inr (Or.inr (Or.inl (by simp only [hUeq, hV, hR, hG, hE, hUAeq, hVAeq, hRAeq, hPorts.1, hPorts.2.1])))
    · rcases hVACases with hVAeq | hVAeq
      · rcases hRACases with hRAeq | hRAeq
        · have hV : v = 16 := by simpa only [hUeq, hUAeq] using hUV
          have hR : r = 12 := Nat.add_right_cancel
            (show r + 20 = 12 + 20 by simpa only [hV, hVAeq] using hVR)
          have hG : g = 4 := Nat.add_right_cancel
            (show g + 20 = 4 + 20 by simpa only [hR, hRAeq] using hRG)
          have hPorts := hSmall (by rw [hG]; decide)
          have hE : e = 12 := by simpa only [hG] using hPorts.2.2
          exact False.elim (hNotTwelve hE)
        · have hV : v = 16 := by simpa only [hUeq, hUAeq] using hUV
          have hR : r = 12 := Nat.add_right_cancel
            (show r + 20 = 12 + 20 by simpa only [hV, hVAeq] using hVR)
          have hG : g = 5 := Nat.add_right_cancel
            (show g + 20 = 5 + 20 by simpa only [hR, hRAeq] using hRG)
          have hPorts := hSmall (by rw [hG]; decide)
          have hE : e = 13 := by simpa only [hG] using hPorts.2.2
          exact False.elim (hNotThirteen hE)
      · rcases hRACases with hRAeq | hRAeq
        · have hV : v = 16 := by simpa only [hUeq, hUAeq] using hUV
          have hR : r = 13 := Nat.add_right_cancel
            (show r + 20 = 13 + 20 by simpa only [hV, hVAeq] using hVR)
          have hG : g = 6 := Nat.add_right_cancel
            (show g + 20 = 6 + 20 by simpa only [hR, hRAeq] using hRG)
          have hPorts := hSmall (by rw [hG]; decide)
          have hE : e = 14 := by simpa only [hG] using hPorts.2.2
          unfold FourthProfiles
          exact Or.inr (Or.inr (Or.inr (Or.inl (by simp only [hUeq, hV, hR, hG, hE, hUAeq, hVAeq, hRAeq, hPorts.1, hPorts.2.1]))))
        · have hV : v = 16 := by simpa only [hUeq, hUAeq] using hUV
          have hR : r = 13 := Nat.add_right_cancel
            (show r + 20 = 13 + 20 by simpa only [hV, hVAeq] using hVR)
          have hG : g = 7 := Nat.add_right_cancel
            (show g + 20 = 7 + 20 by simpa only [hR, hRAeq] using hRG)
          have hPorts := hSmall (by rw [hG]; decide)
          have hE : e = 15 := by simpa only [hG] using hPorts.2.2
          unfold FourthProfiles
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [hUeq, hV, hR, hG, hE, hUAeq, hVAeq, hRAeq, hPorts.1, hPorts.2.1])))))
  · rcases hUACases with hUAeq | hUAeq
    · rcases hVACases with hVAeq | hVAeq
      · rcases hRACases with hRAeq | hRAeq
        · have hV : v = 17 := by simpa only [hUeq, hUAeq] using hUV
          have hR : r = 14 := Nat.add_right_cancel
            (show r + 20 = 14 + 20 by simpa only [hV, hVAeq] using hVR)
          have hG : g = 8 := Nat.add_right_cancel
            (show g + 20 = 8 + 20 by simpa only [hR, hRAeq] using hRG)
          have hPorts := hSmall (by rw [hG]; decide)
          have hE : e = 16 := by simpa only [hG] using hPorts.2.2
          unfold FourthProfiles
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [hUeq, hV, hR, hG, hE, hUAeq, hVAeq, hRAeq, hPorts.1, hPorts.2.1]))))))
        · have hV : v = 17 := by simpa only [hUeq, hUAeq] using hUV
          have hR : r = 14 := Nat.add_right_cancel
            (show r + 20 = 14 + 20 by simpa only [hV, hVAeq] using hVR)
          have hG : g = 9 := Nat.add_right_cancel
            (show g + 20 = 9 + 20 by simpa only [hR, hRAeq] using hRG)
          exact False.elim (hNotNine hG)
      · rcases hRACases with hRAeq | hRAeq
        · have hV : v = 17 := by simpa only [hUeq, hUAeq] using hUV
          have hR : r = 15 := Nat.add_right_cancel
            (show r + 20 = 15 + 20 by simpa only [hV, hVAeq] using hVR)
          have hG : g = 10 := Nat.add_right_cancel
            (show g + 20 = 10 + 20 by simpa only [hR, hRAeq] using hRG)
          have hPorts := hLarge (by rw [hG]; decide)
          have hE : e = 9 := Nat.add_right_cancel
            (show e + 1 = 9 + 1 by simpa only [hG] using hPorts.2.2)
          unfold FourthProfiles
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [hUeq, hV, hR, hG, hE, hUAeq, hVAeq, hRAeq, hPorts.1, hPorts.2.1])))))))
        · have hV : v = 17 := by simpa only [hUeq, hUAeq] using hUV
          have hR : r = 15 := Nat.add_right_cancel
            (show r + 20 = 15 + 20 by simpa only [hV, hVAeq] using hVR)
          have hG : g = 11 := Nat.add_right_cancel
            (show g + 20 = 11 + 20 by simpa only [hR, hRAeq] using hRG)
          have hPorts := hLarge (by rw [hG]; decide)
          have hE : e = 10 := Nat.add_right_cancel
            (show e + 1 = 10 + 1 by simpa only [hG] using hPorts.2.2)
          unfold FourthProfiles
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [hUeq, hV, hR, hG, hE, hUAeq, hVAeq, hRAeq, hPorts.1, hPorts.2.1]))))))))
    · rcases hVACases with hVAeq | hVAeq
      · rcases hRACases with hRAeq | hRAeq
        · have hV : v = 18 := by simpa only [hUeq, hUAeq] using hUV
          have hR : r = 16 := Nat.add_right_cancel
            (show r + 20 = 16 + 20 by simpa only [hV, hVAeq] using hVR)
          have hG : g = 12 := Nat.add_right_cancel
            (show g + 20 = 12 + 20 by simpa only [hR, hRAeq] using hRG)
          have hPorts := hLarge (by rw [hG]; decide)
          have hE : e = 11 := Nat.add_right_cancel
            (show e + 1 = 11 + 1 by simpa only [hG] using hPorts.2.2)
          unfold FourthProfiles
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [hUeq, hV, hR, hG, hE, hUAeq, hVAeq, hRAeq, hPorts.1, hPorts.2.1])))))))))
        · have hV : v = 18 := by simpa only [hUeq, hUAeq] using hUV
          have hR : r = 16 := Nat.add_right_cancel
            (show r + 20 = 16 + 20 by simpa only [hV, hVAeq] using hVR)
          have hG : g = 13 := Nat.add_right_cancel
            (show g + 20 = 13 + 20 by simpa only [hR, hRAeq] using hRG)
          have hPorts := hLarge (by rw [hG]; decide)
          have hE : e = 12 := Nat.add_right_cancel
            (show e + 1 = 12 + 1 by simpa only [hG] using hPorts.2.2)
          exact False.elim (hNotTwelve hE)
      · rcases hRACases with hRAeq | hRAeq
        · have hV : v = 18 := by simpa only [hUeq, hUAeq] using hUV
          have hR : r = 17 := Nat.add_right_cancel
            (show r + 20 = 17 + 20 by simpa only [hV, hVAeq] using hVR)
          have hG : g = 14 := Nat.add_right_cancel
            (show g + 20 = 14 + 20 by simpa only [hR, hRAeq] using hRG)
          have hPorts := hLarge (by rw [hG]; decide)
          have hE : e = 13 := Nat.add_right_cancel
            (show e + 1 = 13 + 1 by simpa only [hG] using hPorts.2.2)
          exact False.elim (hNotThirteen hE)
        · have hV : v = 18 := by simpa only [hUeq, hUAeq] using hUV
          have hR : r = 17 := Nat.add_right_cancel
            (show r + 20 = 17 + 20 by simpa only [hV, hVAeq] using hVR)
          have hG : g = 15 := Nat.add_right_cancel
            (show g + 20 = 15 + 20 by simpa only [hR, hRAeq] using hRG)
          have hPorts := hLarge (by rw [hG]; decide)
          have hE : e = 14 := Nat.add_right_cancel
            (show e + 1 = 14 + 1 by simpa only [hG] using hPorts.2.2)
          unfold FourthProfiles
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by simp only [hUeq, hV, hR, hG, hE, hUAeq, hVAeq, hRAeq, hPorts.1, hPorts.2.1]))))))))))

theorem growing_seventeen_fourth_profiles
    (u v r : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hv : Admissible L v) (hr : Admissible L r)
    (hRoom : 4 < L)
    (hUNg : carry u L = 0) (hVNg : carry v L = 0) (hRNg : carry r L = 0)
    (hUV : v 4 = nextColumns u L 4) (hVR : r 4 = nextColumns v L 4)
    (hLow : carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 0)
    (hReflected : carry u (L - 4) = 0 ∧ carry v (L - 4) = 1 ∧ carry r (L - 4) = 1)
    (hGrowG : carry (nextColumns r L) L = 1)
    (hPrefixG : nextColumns r L 0 = 11 ∧ nextColumns r L 1 = 2 ∧
      nextColumns r L 2 = 7 ∧ nextColumns r L 3 = 17)
    (hGuard : DoubleLowGuard (nextColumns (nextColumns r L) L 4)
      (carry (nextColumns (nextColumns r L) L) 4 +
        carry (nextColumns (nextColumns r L) L) ((L + 1) - 5))
      (carry (nextColumns (nextColumns (nextColumns r L) L) (L + 1)) 4 +
        carry (nextColumns (nextColumns (nextColumns r L) L) (L + 1)) ((L + 1) - 5))) :
    carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
    carry (nextColumns r L) 4 = 1 ∧
    carry (nextColumns r L) (L - 3) = 1 ∧
    carry (nextColumns (nextColumns r L) L) 4 = 1 ∧
    nextColumns (nextColumns r L) L 4 +
      10 * (carry (nextColumns r L) 5 + 1) =
        nextColumns r L 4 + 18 + carry (nextColumns r L) (L - 4) ∧
    FourthProfiles (u 4) (v 4) (r 4) (nextColumns r L 4)
      (nextColumns (nextColumns r L) L 4)
      (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
      (carry (nextColumns r L) 5) (carry (nextColumns r L) (L - 4)) := by
  let g := nextColumns r L
  let e := nextColumns g L
  let q := nextColumns e (L + 1)
  have hAdmG : Admissible L g := by
    have hNext := NormalizationBridge.admissible_next r L hr
    simpa only [nextWidth, hRNg, if_true] using hNext
  have hGPrefix : g 0 = 11 ∧ g 1 = 2 ∧ g 2 = 7 :=
    ⟨hPrefixG.1, hPrefixG.2.1, hPrefixG.2.2.1⟩
  have hGSeventeen : g 3 = 17 := hPrefixG.2.2.2
  have hNotNine : g 4 ≠ 9 := by
    intro hNine
    exact GrowingSeventeenNineFutureObstruction.growing_seventeen_nine_future_guard_impossible
      g L hAdmG (by omega) hGrowG hGPrefix hGSeventeen hNine hGuard
  have hLocal :=
    NongrowingReflectedZeroOneOneHighExit.nongrowing_reflected_zero_one_one_high_exit
      u v r L 4 hu hv hr hRoom hUNg hVNg hRNg hUV hVR hLow hReflected hNotNine
  rcases hLocal with
    ⟨hUSeven, hUEight, hVFifteen, hRTen, hUNext, hVNext, hRNext,
      hUEq, hVEq, hREq⟩
  have hUChoices : u 4 = 7 ∨ u 4 = 8 := by omega
  have hUA : carry u (L - 5) ≤ 1 := back_bit u L 5 hu
  have hVA : carry v (L - 5) ≤ 1 := back_bit v L 5 hv
  have hRA : carry r (L - 5) ≤ 1 := back_bit r L 5 hr
  have hEPrefix :=
    GrowingElevenTwoSevenHighPrefix.growing_eleven_two_seven_high_prefix
      g L hAdmG (by omega) hGrowG hGPrefix (by omega)
  have hE0 : e 0 = 2 := hEPrefix.1
  have hE1 : e 1 = 4 := hEPrefix.2.1
  have hE2 : e 2 = 9 := hEPrefix.2.2.1
  have hE3 : e 3 = 15 := by
    have hBalance := hEPrefix.2.2.2
    change e 3 + 2 = g 3 at hBalance
    omega
  have hELow1 : carry e 1 = 0 := by
    change (e 0 + 0) / 10 = 0
    rw [hE0]
  have hELow2 : carry e 2 = 0 := by
    change (e 1 + carry e 1) / 10 = 0
    rw [hE1, hELow1]
  have hELow3 : carry e 3 = 0 := by
    change (e 2 + carry e 2) / 10 = 0
    rw [hE2, hELow2]
  have hELow4 : carry e 4 = 1 := by
    change (e 3 + carry e 3) / 10 = 1
    rw [hE3, hELow3]
  have hGLow1 : carry g 1 = 1 := by
    change (g 0 + 0) / 10 = 1
    rw [hGPrefix.1]
  have hGLow2 : carry g 2 = 0 := by
    change (g 1 + carry g 1) / 10 = 0
    rw [hGPrefix.2.1, hGLow1]
  have hGLow3 : carry g 3 = 0 := by
    change (g 2 + carry g 2) / 10 = 0
    rw [hGPrefix.2.2, hGLow2]
  have hGLow4 : carry g 4 = 1 := by
    change (g 3 + carry g 3) / 10 = 1
    rw [hGSeventeen, hGLow3]
  rcases column_constraints g L 4 hAdmG hRoom with
    ⟨hGBound, hGLBit, hGNBit, hGBBit, hGABit,
      hGLLo, hGLHi, hGBLo, hGBHi⟩
  have hInner : carry g (L - 4) ≤ 1 := hGBBit
  have hIndex3 : L - 1 - 3 = L - 4 := by omega
  have hGBack3raw :=
    (folded_carry_transition g L 3 (by omega) hAdmG.2.2.2.1).2
  rw [hIndex3, hGSeventeen] at hGBack3raw
  have hGBack3 : carry g (L - 3) = 1 := by omega
  have hGrowEq := growing_balance g L 4 hAdmG (by decide) hRoom hGrowG
  change e 4 + 10 * (carry g 5 + carry g (L - 3)) =
    g 4 + g 3 + carry g 4 + carry g (L - 4) at hGrowEq
  rw [hGBack3, hGSeventeen, hGLow4] at hGrowEq
  have hGrowFinal : e 4 + 10 * (carry g 5 + 1) =
      g 4 + 18 + carry g (L - 4) := by omega
  have hLowLo : 10 * carry g 5 ≤ g 4 + 1 := by
    simpa only [hGLow4] using hGLLo
  have hLowHi : g 4 + 1 ≤ 10 * carry g 5 + 9 := by
    simpa only [hGLow4] using hGLHi
  have hSmall : g 4 ≤ 8 →
      carry g 5 = 0 ∧ carry g (L - 4) = 0 ∧ e 4 = g 4 + 8 := by
    intro hSmallG
    exact low_growing_value (g 4) (e 4) (carry g 5)
      (carry g (L - 4)) (carry g (L - 5))
      hSmallG hGABit hLowLo hGBLo hGrowFinal
  have hLarge : 10 ≤ g 4 →
      carry g 5 = 1 ∧ carry g (L - 4) = 1 ∧ e 4 + 1 = g 4 := by
    intro hLargeG
    exact high_growing_value (g 4) (e 4) (carry g 5)
      (carry g (L - 4)) (carry g (L - 5))
      hLargeG hGNBit hGBBit hLowHi hGBHi hGrowFinal
  change DoubleLowGuard (e 4)
    (carry e 4 + carry e ((L + 1) - 5))
    (carry q 4 + carry q ((L + 1) - 5)) at hGuard
  rw [hELow4] at hGuard
  have hExcluded := lower_one_guard_excludes_eight_twelve_thirteen (e 4)
    (carry e ((L + 1) - 5))
    (carry q 4 + carry q ((L + 1) - 5)) hGuard
  have hProfiles := profiles_of_three_balances
    (u 4) (v 4) (r 4) (g 4) (e 4)
    (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
    (carry g 5) (carry g (L - 4))
    hUChoices hUA hVA hRA hUEq hVEq hREq hSmall hLarge hNotNine
    hExcluded.1 hExcluded.2.1 hExcluded.2.2
  exact ⟨hUNext, hVNext, hRNext, hGLow4, hGBack3, hELow4,
    hGrowFinal, hProfiles⟩

#print axioms growing_seventeen_fourth_profiles
end P196.Direct196Nongrowth.GrowingSeventeenFourthProfiles
