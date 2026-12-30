import P196.Bands.MovingWall.NineWireCore
import P196.Bands.Absorbing.Absorb

/-!
Semantic proof for the safe left high-carry mask. A nonnine at j
resets B(j), not B(j+1). Equal source coefficients then propagate that
agreement toward smaller indices. The general absorption fact is reused.
-/

namespace MovingWall.LeftPort
open Agent120.Neutral MovingWall.NineWire

theorem high_ports_through_reset
    (P B C : Nat → Nat) (k : Nat)
    (hPk : P k ≤ 18) (hne : P k ≠ 9)
    (hBnext : B (k+1) ≤ 1) (hCnext : C (k+1) ≤ 1)
    (hB : ∀ c, c ≤ k → B c = (P c + B (c+1)) / 10)
    (hC : ∀ c, c ≤ k → C c = (P c + C (c+1)) / 10) :
    ∀ c, c ≤ k → B c = C c := by
  have reset : B k = C k := by
    rw [hB k (by omega), hC k (by omega)]
    rw [AbsorbingBand.div_absorb (by decide : 2 ≤ 10) (by simpa using hPk)
          (by simpa using hne) hBnext,
        AbsorbingBand.div_absorb (by decide : 2 ≤ 10) (by simpa using hPk)
          (by simpa using hne) hCnext]
  have descend : ∀ d c, c+d=k → B c = C c := by
    intro d
    induction d with
    | zero =>
      intro c hc
      have : c=k := by omega
      simpa [this] using reset
    | succ d ih =>
      intro c hc
      have next := ih (c+1) (by omega)
      rw [hB c (by omega), hC c (by omega), next]
  intro c hc
  exact descend (k-c) c (by omega)

theorem actual_ports_through_reset
    (P : List Nat) (R B : Nat → Nat) (k : Nat)
    (hrev : P.reverse = P) (hP : ∀ v ∈ P, v ≤ 18)
    (hk : k < P.length)
    (hmatch : ∀ c, c ≤ k → P[c]? = some (R c))
    (hne : R k ≠ 9) (hBnext : B (k+1) ≤ 1)
    (hB : ∀ c, c ≤ k → B c = (R c + B (c+1)) / 10) :
    ∀ c, c ≤ k → beAt P c = B c := by
  have value : ∀ c, (hc : c ≤ k) → P[c]'(by omega) = R c := by
    intro c hc
    have hcl : c < P.length := by omega
    have hm := hmatch c hc
    rw [List.getElem?_eq_getElem hcl] at hm
    exact Option.some.inj hm
  apply high_ports_through_reset R (beAt P) B k
  · rw [← value k (by omega)]
    exact hP _ (List.getElem_mem hk)
  · exact hne
  · exact beAt_le_one P hP (k+1) (by omega)
  · exact hBnext
  · intro c hc
    rw [beAt_step P hrev c (by omega), value c hc]
  · exact hB

/-- The loop may fix exactly c < L-sg from source-side certainty alone. -/
theorem actual_left_mask_range
    (P : List Nat) (R B : Nat → Nat) (L sg : Nat)
    (hrev : P.reverse = P) (hP : ∀ v ∈ P, v ≤ 18)
    (hwidth : L ≤ P.length) (hsg : sg < L)
    (hmatch : ∀ c, c < L → P[c]? = some (R c))
    (hne : R (L-sg-1) ≠ 9) (hBnext : B (L-sg) ≤ 1)
    (hB : ∀ c, c < L → B c = (R c + B (c+1)) / 10) :
    ∀ c, c < L-sg → beAt P c = B c := by
  have hindex : L-sg-1+1 = L-sg := by omega
  have prior := actual_ports_through_reset P R B (L-sg-1) hrev hP
    (by omega) (fun c hc => hmatch c (by omega)) hne
    (by simpa only [hindex] using hBnext)
    (fun c hc => hB c (by omega))
  intro c hc
  exact prior c (by omega)

end MovingWall.LeftPort

#print axioms MovingWall.LeftPort.high_ports_through_reset
#print axioms MovingWall.LeftPort.actual_ports_through_reset
#print axioms MovingWall.LeftPort.actual_left_mask_range
