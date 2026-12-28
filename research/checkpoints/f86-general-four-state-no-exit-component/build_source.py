from pathlib import Path
import re,json
root=Path(__file__).resolve().parent
ports=Path('/workspace/scratch/uniform-nine-matched-ancestor-ports-0001/NineMatchedAncestorPorts.lean').read_text()
four=Path('/workspace/scratch/uniform-future-nine-four-transition-0001/FutureNineFourTransition.lean').read_text()
helpers=ports[ports.index('private theorem row_bit'):ports.index('def Matched')]
head='''import FutureNineFourTransition

namespace P196.Research.FourReentryNoExit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineTwoTransition
open P196.Research.FutureNineFourTransition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

'''
scalar='''private theorem two_or_eleven_scalar (v low ell p k n u : Nat)
    (hv : v = 2 ∨ v = 11) (hell : ell ≤ 1) (hp : p ≤ 18) (hn : n ≤ 1)
    (hlow : low = (v + ell) / 10) (hk : k = (p + n) / 10)
    (hu : u = (p + low) % 10 + (v + k) % 10) :
    u ≤ 12 ∧ (u = 4 → p = 2 ∨ p = 11) := by
  have kb : k ≤ 1 := by omega
  rcases hv with v2 | v11
  · have low0 : low = 0 := by omega
    rw [v2, low0, Nat.add_zero] at hu
    have small : 2 + k < 10 := by omega
    rw [Nat.mod_eq_of_lt small] at hu
    by_cases ps : p < 10
    · rw [Nat.mod_eq_of_lt ps] at hu
      constructor
      · omega
      · intro u4
        exact Or.inl (by omega)
    · have pd : p / 10 = 1 := by omega
      have division := Nat.mod_add_div p 10
      rw [pd] at division
      constructor
      · omega
      · intro u4
        exact Or.inr (by omega)
  · have low1 : low = 1 := by omega
    rw [v11, low1] at hu
    have vm : (11 + k) % 10 = 1 + k := by omega
    rw [vm] at hu
    by_cases ps : p < 9
    · have small : p + 1 < 10 := by omega
      rw [Nat.mod_eq_of_lt small] at hu
      constructor
      · omega
      · intro u4
        exact Or.inl (by omega)
    · by_cases p9 : p = 9
      · subst p
        norm_num only at hu
        constructor
        · omega
        · omega
      · have pd : (p + 1) / 10 = 1 := by omega
        have division := Nat.mod_add_div (p + 1) 10
        rw [pd] at division
        constructor
        · omega
        · intro u4
          exact Or.inr (by omega)

theorem same_two_or_eleven_next_bound
    (P U : Nat → Nat) (W i : Nat)
    (hP : Admissible W P) (hi : i + 1 < W) (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hPi : P i = 2 ∨ P i = 11) :
    U (i + 1) ≤ 12 ∧ (U (i + 1) = 4 → P (i + 1) = 2 ∨ P (i + 1) = 11) := by
  have backP := row_high P W (i + 1) hP hi
  have emitU := row_grow P W i hP hi hGrowP
  rw [hPU (i + 1) (by omega)] at emitU
  exact two_or_eleven_scalar (P i) (carry P (i + 1)) (carry P i) (P (i + 1))
    (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1))
    hPi (row_bit P W i hP (by omega)) (hP.2.2.1 (i + 1) hi)
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) (row_low P i) backP emitU

private theorem four_reentry_rows_scalar (u t r q a b c : Nat)
    (hu : u ≤ 12) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 1) (hth : (t + b) / 10 = 0)
    (hrh : (r + c) / 10 = 1)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    (u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
    (u = 12 ∧ t = 4 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1) := by
  have uc : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all

'''
header='''theorem same_four_reentry_forces_nine
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hLW : L = W + 1) (hi : i + 1 < W) (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hPi : P i = 2 ∨ P i = 11)
    (hRun : StateFrame U L i 4 9 9 0 1 0 1 0 1) :
    Q U L (i + 1) = 9 ∧
    (StateFrame U L (i + 1) 9 9 9 0 1 0 1 0 1 ∨
      StateFrame U L (i + 1) 12 4 9 0 1 0 0 0 1) := by
'''
prefix=four[four.index('  obtain ⟨ui, ti'):four.index('  have rows := four_next_rows_scalar')]
oldprefix=prefix
prefix=prefix.replace('    hQ hB hi hQ1','    hQ hB (by omega) hQ1')
prefix=prefix.replace('  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 0 := by','  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 1 := by')
body=prefix+'''  have bound := (same_two_or_eleven_next_bound P U W i hP hi hGrowP hPU hPi).1
  have rows := four_reentry_rows_scalar (U (i + 1)) (T U L (i + 1))
    (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) bound
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le L (i + 2)))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le L (i + 2)))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le L (i + 2)))
    eu et er emitT emitR emitQ future.1
  rcases rows with h | h
  · obtain ⟨u9, t9, r9, q9, uh1, th0, rh1⟩ := h
    exact ⟨q9, Or.inl ⟨u9, t9, r9, ulNext, tlNext, rlNext, uh1, th0, rh1, future.2 q9⟩⟩
  · obtain ⟨u12, t4, r9, q9, uh0, th0, rh1⟩ := h
    exact ⟨q9, Or.inr ⟨u12, t4, r9, ulNext, tlNext, rlNext, uh0, th0, rh1, future.2 q9⟩⟩

'''
composition='''theorem same_four_frame_four_port_continues_nine
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hLW : L = W + 1) (hi : i + 2 < W) (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hPi : P i = 2 ∨ P i = 11) (hRun : FourFrame U L i)
    (hU4 : U (i + 1) = 4) (hQ9 : Q U L (i + 1) = 9) :
    P (i + 1) = 2 ∨ P (i + 1) = 11 := by
  exact (same_two_or_eleven_next_bound P U W i hP (by omega) hGrowP hPU hPi).2 hU4

'''
# Replace the provisional interface with its complete future conclusion and body.
cs=composition.index(' :\n    P (i + 1) = 2 ∨ P (i + 1) = 11 := by')
composition=composition[:cs]+''' :
    Q U L (i + 2) = 9 ∧
    (StateFrame U L (i + 2) 9 9 9 0 1 0 1 0 1 ∨
      StateFrame U L (i + 2) 12 4 9 0 1 0 0 0 1) := by
  have pNext := (same_two_or_eleven_next_bound P U W i hP (by omega) hGrowP hPU hPi).2 hU4
  have previous := (same_four_frame_next_rows U L i hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun).2 hQ9
  have nextState : StateFrame U L (i + 1) 4 9 9 0 1 0 1 0 1 := by
    rcases previous with h2 | h3 | h4
    · have bad := h2.1; omega
    · have bad := h3.1; omega
    · exact h4
  have result := same_four_reentry_forces_nine P U W L (i + 1) hP hU hT hR hQ hB
    hLW (by omega) hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall pNext nextState
  simpa only [Nat.add_assoc] using result

'''
source=head+helpers+scalar+header+body+composition+'''#print axioms same_two_or_eleven_next_bound
#print axioms same_four_reentry_forces_nine
#print axioms same_four_frame_four_port_continues_nine
end P196.Research.FourReentryNoExit
'''
source=source.replace('        norm_num only at hu','        change u = 0 + (1 + k) at hu')
(root/'FourReentryNoExit.lean').write_text(source)
(root/'ROW_BRIDGE_ADAPTATION.json').write_text(json.dumps({'supplier_commit':'bd5391bc0b7a5e48d6f2772f88622798d45219e3','old_prefix':oldprefix,'new_prefix':prefix,'operations':[{'old':'    hQ hB hi hQ1','new':'    hQ hB (by omega) hQ1'},{'old':'  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 0 := by','new':'  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 1 := by'}]},indent=2)+'\n')
print(len(source.encode()))
