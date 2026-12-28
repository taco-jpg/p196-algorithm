from pathlib import Path
import re,json
r=Path(__file__).resolve().parent
four=Path('/workspace/scratch/uniform-future-nine-four-transition-0001/FutureNineFourTransition.lean').read_text();ports=Path('/workspace/scratch/uniform-nine-matched-ancestor-ports-0001/NineMatchedAncestorPorts.lean').read_text();ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def)\s+(\w+)',ports));ds={m.group(1):ports[m.start():ms[i+1].start()if i+1<len(ms)else len(ports)].rstrip()for i,m in enumerate(ms)}
s='''import ElevenUpperMismatchTransition

namespace P196.Research.UpperMismatchOneSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineFourTransition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

'''+ '\n\n'.join(ds[n]for n in ['row_bit','row_high','row_low','row_ng','row_grow'])+'\n\n'
s+='''def OneNextRows (u t r q uh th rh : Nat) : Prop :=
  (u = 9 ∧ t = 9 ∧ r = 18 ∧ q = 16 ∧ uh = 1 ∧ th = 0 ∧ rh = 0) ∨
  (u = 12 ∧ t = 4 ∧ r = 9 ∧ q = 9 ∧ uh = 0 ∧ th = 1 ∧ rh = 1) ∨
  (u = 13 ∧ t = 7 ∧ r = 14 ∧ q = 9 ∧ uh = 1 ∧ th = 0 ∧ rh = 1) ∨
  (u = 14 ∧ t = 8 ∧ r = 17 ∧ q = 14 ∧ uh = 0 ∧ th = 1 ∧ rh = 0) ∨
  (u = 14 ∧ t = 8 ∧ r = 17 ∧ q = 15 ∧ uh = 0 ∧ th = 1 ∧ rh = 1) ∨
  (u = 14 ∧ t = 9 ∧ r = 18 ∧ q = 16 ∧ uh = 1 ∧ th = 0 ∧ rh = 0)

private theorem one_next_rows_scalar (u t r q a b c : Nat)
    (hu : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 1) (hth : (t + b) / 10 = 0)
    (hrh : (r + c) / 10 = 1)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    OneNextRows u t r q a b c := by
  have uc : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨
      u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all [OneNextRows]

private theorem upper_one_port_scalar (a delta p u : Nat)
    (ha : a ≤ 18) (hd : delta ≤ 1) (hBack : 1 = (a + delta) / 10)
    (hP : p = a % 10) (hU : u = (p + 1) % 10 + 9)
    (hValues : u = 12 ∨ u = 13) : a = u ∧ p + 10 = u ∧ a / 10 = 1 := by
  by_cases a9 : a = 9
  · subst a
    have p9 : p = 9 := hP
    rw [p9] at hU
    omega
  · have aDiv : a / 10 = 1 := by omega
    have division := Nat.mod_add_div a 10
    rw [aDiv, ← hP] at division
    have small : p + 1 < 10 := by omega
    rw [Nat.mod_eq_of_lt small] at hU
    exact ⟨by omega, by omega, aDiv⟩

'''
lower=Path('/workspace/scratch/uniform-two-lower-mismatch-0001/TwoLowerMismatchTransition.lean').read_text();k=lower.index('theorem same_two_lower_mismatch_returns_match');e=lower.index('    (hAi :',k);common=lower[k:e].replace('same_two_lower_mismatch_returns_match','same_upper_one_successor')
s+=common+'''    (hAi : A i = 9) (hAl : carry A (i + 1) = 0)
    (hAh : carry A (V - (i + 1)) = 1)
    (hPi : P i = 9) (hPl : carry P (i + 1) = 1)
    (hPh : carry P (W - (i + 1)) = 0)
    (hRun : StateFrame U L i 1 4 9 1 1 0 1 0 1) :
    OneNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    (Q U L (i + 1) = 9 →
      (P (i + 1) = 2 ∧ Matched A V (i + 1) 3 ∧ StateFrame U L (i + 1) 12 4 9 0 0 0 0 1 1) ∨
      (P (i + 1) = 3 ∧ Matched A V (i + 1) 4 ∧ StateFrame U L (i + 1) 13 7 14 0 0 0 1 0 1)) := by
'''
a=four.index('  obtain ⟨ui, ti, ri, uli, tli, rli, uhNext, thNext, rhNext, qFrame⟩');b=four.index('  refine ⟨rows, ?_⟩',a);old=four[a:b];p=old
ops=[('have tlNext : carry (T U L) (i + 1) = 1', 'have tlNext : carry (T U L) (i + 1) = 0'), ('have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 0', 'have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 1'), ('= (T U L (i + 1) + 1) % 10 +', '= T U L (i + 1) % 10 +'), ('simpa only [R, tlNext]', 'simpa only [R, tlNext, Nat.add_zero]'), ('have rows := four_next_rows_scalar', 'have rows := one_next_rows_scalar'), ('    hQ hB hi hQ1 hB0 hC0 hsmall qFrame', '    hQ hB (by omega) hQ1 hB0 hC0 hsmall qFrame')]
for before,after in ops:assert p.count(before)==1;p=p.replace(before,after)
needle='    (row_bit U L (L - (i + 2)) hU (Nat.sub_le L (i + 2)))';assert p.count(needle)==1;p=p.replace(needle,'    (hU.2.2.1 (i + 1) (by omega))\n'+needle)
s+=p+'''  have emitP : P (i + 1) = A (i + 1) % 10 := by
    have he := row_grow A V i hA hi hGrowA
    rw [hAP (i + 1) (by omega), hAi, hAl, hAh] at he
    simpa only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] using he
  have emitU : U (i + 1) = (P (i + 1) + 1) % 10 + 9 := by
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega), hPi, hPl, hPh] at he
    exact he
  have backA : 1 = (A (i + 1) + carry A (V - (i + 2))) / 10 := by
    have he := row_high A V (i + 1) hA hi
    rw [hAh] at he
    exact he
  have alNext : carry A (i + 2) = A (i + 1) / 10 := by
    have he := row_low A (i + 1)
    rw [hAl, Nat.add_zero] at he
    exact he
  refine ⟨rows, ?_⟩
  intro q9
  have uValues : U (i + 1) = 12 ∨ U (i + 1) = 13 := by
    rcases rows with h | h | h | h | h | h
    · have bad := h.2.2.2.1; omega
    · exact Or.inl h.1
    · exact Or.inr h.1
    · have bad := h.2.2.2.1; omega
    · have bad := h.2.2.2.1; omega
    · have bad := h.2.2.2.1; omega
  obtain ⟨aEq, pEq, aDiv⟩ := upper_one_port_scalar (A (i + 1))
    (carry A (V - (i + 2))) (P (i + 1)) (U (i + 1))
    (hA.2.2.1 (i + 1) hi) (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _))
    backA emitP emitU uValues
  have lowA : carry A (i + 2) = 1 := alNext.trans aDiv
  have qNextFrame := future.2 q9
  rcases rows with h | h | h | h | h | h
  · have bad := h.2.2.2.1; omega
  · obtain ⟨u12, t4, r9, _, uh0, th1, rh1⟩ := h
    have a12 : A (i + 1) = 12 := aEq.trans u12
    exact Or.inl ⟨by omega, ⟨by rw [a12, hAh], lowA.trans hAh.symm⟩,
      u12, t4, r9, ulNext, tlNext, rlNext, uh0, th1, rh1, qNextFrame⟩
  · obtain ⟨u13, t7, r14, _, uh1, th0, rh1⟩ := h
    have a13 : A (i + 1) = 13 := aEq.trans u13
    exact Or.inr ⟨by omega, ⟨by rw [a13, hAh], lowA.trans hAh.symm⟩,
      u13, t7, r14, ulNext, tlNext, rlNext, uh1, th0, rh1, qNextFrame⟩
  · have bad := h.2.2.2.1; omega
  · have bad := h.2.2.2.1; omega
  · have bad := h.2.2.2.1; omega

#print axioms same_upper_one_successor
end P196.Research.UpperMismatchOneSuccessor
'''
(r/'UpperMismatchOneSuccessor.lean').write_text(s)
(r/'ROW_BRIDGE_ADAPTATION.json').write_text(json.dumps({'schema':1,'supplier_commit':'bd5391bc0b7a5e48d6f2772f88622798d45219e3','old_prefix':old,'prefix_operations':[{'before':a,'after':b,'count':1}for a,b in ops],'extra_insert_before':needle,'extra_insert':'    (hU.2.2.1 (i + 1) (by omega))\n','new_prefix':p,'qualification':'Actual StateFrame1/4/9 has low-next000 and reflected cuts101. Only the listed row substitutions and the admissible U bound change the prior actual-witness bridge.'},indent=2)+'\n')
print('source',len(s.encode()))
