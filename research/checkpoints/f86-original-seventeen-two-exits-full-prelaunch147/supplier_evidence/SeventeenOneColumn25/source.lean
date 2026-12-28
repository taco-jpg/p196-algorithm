import SeventeenOneColumn24Scalar

namespace P196.Research.SeventeenOneColumn25
open P196.Research.SeventeenOneColumn24
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

theorem one_correlated25_rows
    (p v k n u t r q ai bi ci a b c lowR : Nat)
    (hRows :
      (p = 7 ∧ bi = 0 ∧ ci = 1 ∧ lowR = 0) ∨
      (p = 8 ∧ bi = 1 ∧ ci = 0 ∧ lowR = 1) ∨
      (p = 8 ∧ bi = 1 ∧ ci = 1 ∧ lowR = 1))
    (hvLo : p ≤ v + 7) (hvHi : v ≤ p + 4)
    (hk : k ≤ 1) (hn : n ≤ 1)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hAi : ai = 0)
    (hHighP : k = (v + n) / 10)
    (hu : u = v % 10 + p + k)
    (hHighU : ai = (u + a) / 10)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hHighT : bi = (t + b) / 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hHighR : ci = (r + c) / 10)
    (hq : q = (r + lowR) % 10 + (r + c) % 10) :
    (p = 7 ∧ (v = 2 ∨ v = 11) ∧
      u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
    (p = 8 ∧ (v = 1 ∨ v = 10) ∧
      u = 9 ∧ t = 9 ∧ r = 0 ∧ q = 1 + c ∧ a = 0 ∧ b = 1 ∧ ci = 0) := by
  have hp : p = 7 ∨ p = 8 := by
    rcases hRows with h | h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · exact Or.inr h.1
  have huUpper : u ≤ 9 := by
    rw [hAi] at hHighU
    omega
  have ports := one_low25_ports p v k n u hp hvLo hvHi hk hn hHighP hu huUpper
  have hu9 : u = 9 := by
    rcases hp with hp | hp
    · have hbi : bi = 0 := by
        rcases hRows with h | h | h <;> omega
      have htUpper : t ≤ 9 := by
        rw [hbi] at hHighT
        omega
      have huLower : 7 ≤ u := by omega
      have huCases : u = 7 ∨ u = 8 ∨ u = 9 := by omega
      have haCases : a = 0 ∨ a = 1 := by omega
      rcases huCases with huCase | huCase | huCase
      · rcases haCases with haCase | haCase <;> rw [huCase, haCase] at ht <;> omega
      · rcases haCases with haCase | haCase <;> rw [huCase, haCase] at ht <;> omega
      · exact huCase
    · have hvCases := ports.2 hp
      rcases hvCases with hv | hv <;> simp only [hp, hv] at hu hHighP <;> omega
  have ha0 : a = 0 := by
    rw [hAi, hu9] at hHighU
    omega
  have ht9 : t = 9 := by
    rw [hu9, ha0] at ht
    exact ht
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hRows with ⟨hp7, hbi0, hci1, hl0⟩ | ⟨hp8, hbi1, hci0, hl1⟩ | ⟨hp8, hbi1, hci1, hl1⟩
  · have hvCases := ports.1 hp7
    rcases hvCases with hv | hv | hv | hv | hv <;>
      rcases hbCases with hbCase | hbCase <;>
      rcases hcCases with hcCase | hcCase <;>
      subst p v b c bi ci lowR <;> rw [hu9] at hu <;> rw [ht9] at hr hHighT <;>
      subst r q <;> omega
  · have hvCases := ports.2 hp8
    rcases hvCases with hv | hv <;>
      rcases hbCases with hbCase | hbCase <;>
      rcases hcCases with hcCase | hcCase <;>
      subst p v b c bi ci lowR <;> rw [ht9] at hr hHighT <;>
      subst r q <;> omega
  · rcases hbCases with hbCase | hbCase <;>
      rcases hcCases with hcCase | hcCase <;>
      subst p b c bi ci lowR <;> rw [ht9] at hr hHighT <;>
      subst r q <;> omega

#print axioms one_correlated25_rows
end P196.Research.SeventeenOneColumn25
