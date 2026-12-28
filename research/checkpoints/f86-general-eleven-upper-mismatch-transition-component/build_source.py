from pathlib import Path
import re,json
r=Path(__file__).resolve().parent
obs=Path('/workspace/scratch/uniform-future-nine-two-obstruction-0001/FutureNineTwoObstruction.lean').read_text();ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def)\s+(\w+)',obs));ds={m.group(1):obs[m.start():ms[i+1].start()if i+1<len(ms)else obs.index('#print axioms')].rstrip()for i,m in enumerate(ms)}
old=ds['zero_predecessor_two_row_impossible'];new=old.replace('theorem zero_predecessor_two_row_impossible','private theorem nine_predecessor_two_row_impossible').replace('(hPi : P i = 0)', '(hPi : P i = 9) (hPl : carry P (i + 1) = 1) (hPh : carry P (W - (i + 1)) = 1)')
a=new.index('  have plNext :');b=new.index('  have ulNext :',a)
new=new[:a]+'''  have uUpper : U (i + 1) ≤ 10 := by
    have he := row_grow P W i hP hi hGrowP
    rw [hPU (i + 1) (by omega), hPl, hPi, hPh] at he
    have pm := Nat.mod_lt (P (i + 1) + 1) (by decide : 0 < 10)
    omega
'''+new[b:]
(r/'NINE_OBSTRUCTION_ADAPTATION.json').write_text(json.dumps({'schema':1,'supplier_commit':'e56892ca1409b3565e44c6db5622217041fd2e2b','supplier_file':'obstruction/FutureNineTwoObstruction.lean','old_complete_declaration':old,'new_complete_declaration':new,'qualification':'Identical actual high-row/future transfer after ulNext; only the incoming bound uses P9 with both exact P cuts1.'},indent=2)+'\n')
s='''import FutureNineFourTransition

namespace P196.Research.ElevenUpperMismatchTransition
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineTwoTransition
open P196.Research.FutureNineTwoObstruction P196.Research.UniformNineEntry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

'''
s+='\n\n'.join(ds[n]for n in ['row_bit','row_high','row_low','row_ng','row_grow','small_all_high_row_impossible'])+'\n\n'+new+'\n\n'
s+='''def UpperPorts (a low delta p k n u : Nat) : Prop :=
  (u = 1 → a = 9 ∧ p = 9 ∧ low = 0 ∧ delta = 1 ∧ k = 0 ∧ n = 0) ∧
  (u = 2 → (a = 10 ∧ p = 0 ∧ k = 0) ∨
    (a = 9 ∧ p = 9 ∧ delta = 1 ∧ k = 1 ∧ n = 1)) ∧
  (u = 3 → a = 11 ∧ p = 1 ∧ low = 1 ∧ k = 0) ∧
  (u = 4 → a = 12 ∧ p = 2 ∧ low = 1 ∧ k = 0) ∧
  (u = 9 → a = 17 ∧ p = 7 ∧ low = 1 ∧ k = 0)

private theorem upper_mismatch_scalar (a delta p k n u : Nat)
    (ha : a ≤ 18) (hd : delta ≤ 1) (hn : n ≤ 1)
    (hBack : 1 = (a + delta) / 10) (hP : p = a % 10)
    (hK : k = (p + n) / 10) (hU : u = (p + 1) % 10 + 1 + k) :
    UpperPorts a (a / 10) delta p k n u := by
  have ac : a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨
      a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 18 := by omega
  have dc : delta = 0 ∨ delta = 1 := by omega
  have nc : n = 0 ∨ n = 1 := by omega
  rcases ac with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases dc with rfl | rfl <;> rcases nc with rfl | rfl <;>
    subst p k u <;> unfold UpperPorts <;> omega

'''
lower=Path('/workspace/scratch/uniform-two-lower-mismatch-0001/TwoLowerMismatchTransition.lean').read_text();k=lower.index('theorem same_two_lower_mismatch_returns_match');e=lower.index('    (hAi :',k);common=lower[k:e].replace('same_two_lower_mismatch_returns_match','same_eleven_upper_mismatch_ports')
s+=common+'''    (hAi : A i = 9) (hAl : carry A (i + 1) = 0)
    (hAh : carry A (V - (i + 1)) = 1)
    (hPi : P i = 11) (hRun : RunFrame U L i) :
    NextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    U (i + 1) ≠ 2 ∧
    UpperPorts (A (i + 1)) (carry A (i + 2)) (carry A (V - (i + 2)))
      (P (i + 1)) (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1)) ∧
    carry P (i + 1) = 1 ∧
    (U (i + 1) = 4 → P (i + 1) = 2 ∧ Matched A V (i + 1) 3 ∧ FourFrame U L (i + 1)) ∧
    (U (i + 1) = 9 → P (i + 1) = 7 ∧ Matched A V (i + 1) 8 ∧ RunFrame U L (i + 1)) := by
  obtain ⟨rows, preserveNine⟩ := same_run_frame_next_rows U L i hU hT hR hQ hB
    (by omega) hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun
  have backA : 1 = (A (i + 1) + carry A (V - (i + 2))) / 10 := by
    have he := row_high A V (i + 1) hA hi
    rw [hAh] at he
    exact he
  have emitP : P (i + 1) = A (i + 1) % 10 := by
    have he := row_grow A V i hA hi hGrowA
    rw [hAP (i + 1) (by omega), hAi, hAl, hAh] at he
    simpa only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] using he
  have plNext : carry P (i + 1) = 1 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have kBit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP (by omega)
  have emitU : U (i + 1) = (P (i + 1) + 1) % 10 + 1 + carry P (W - (i + 1)) := by
    have he := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega), hPi, plNext] at he
    have hm : (11 + carry P (W - (i + 1))) % 10 = 1 + carry P (W - (i + 1)) := by omega
    rw [hm] at he
    simpa only [Nat.add_assoc] using he
  have alNext : carry A (i + 2) = A (i + 1) / 10 := by
    have he := row_low A (i + 1)
    rw [hAl, Nat.add_zero] at he
    exact he
  have ports : UpperPorts (A (i + 1)) (carry A (i + 2)) (carry A (V - (i + 2)))
      (P (i + 1)) (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1)) := by
    rw [alNext]
    exact upper_mismatch_scalar (A (i + 1)) (carry A (V - (i + 2))) (P (i + 1))
      (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1))
      (hA.2.2.1 (i + 1) hi) (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _))
      (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backA emitP backP emitU
  obtain ⟨ui, ti, ri, uli, tli, rli, _, _, _, qFrame⟩ := hRun
  have future := frame_next_support_and_nine_preservation (Q U L) L i hQ hB
    (by omega) hQ1 hB0 hC0 hsmall qFrame
  have ulNext : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 1 := by rw [row_low (T U L) i, ti, tli]
  have rlNext : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i, ri, rli]
  have notTwo : U (i + 1) ≠ 2 := by
    intro u2
    have selected : U (i + 1) = 2 ∧ T U L (i + 1) = 6 ∧ R U L (i + 1) = 14 ∧
        Q U L (i + 1) = 9 ∧ carry U (L - (i + 2)) = 1 ∧
        carry (T U L) (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 1 := by
      rcases rows with h | h | h | h | h | h | h
      · have bad := h.1; omega
      · exact h
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
    obtain ⟨_, t6, r14, q9, uh1, th1, rh1⟩ := selected
    rcases ports.2.1 u2 with zero | nine
    · exact zero_predecessor_two_row_impossible P U W L (i + 1) hP hU hT hR hQ hB
        hLW (by omega) hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall
        zero.2.1 u2 t6 r14 ulNext tlNext rlNext uh1 th1 rh1 (future.2 q9)
    · have p9 := nine.2.1
      have lowP : carry P (i + 2) = 1 := by rw [row_low P (i + 1), p9, plNext]
      exact nine_predecessor_two_row_impossible P U W L (i + 1) hP hU hT hR hQ hB
        hLW (by omega) hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall
        p9 lowP nine.2.2.2.2 u2 t6 r14 ulNext tlNext rlNext uh1 th1 rh1 (future.2 q9)
  refine ⟨rows, notTwo, ports, plNext, ?_, ?_⟩
  · intro u4
    obtain ⟨a12, p2, al1, _⟩ := ports.2.2.2.1 u4
    have selected : U (i + 1) = 4 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 9 ∧
        Q U L (i + 1) = 9 ∧ carry U (L - (i + 2)) = 0 ∧
        carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 1 := by
      rcases rows with h | h | h | h | h | h | h
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · exact h
      · have bad := h.1; omega
    obtain ⟨_, t9, r9, q9, uh0, th0, rh1⟩ := selected
    exact ⟨p2, ⟨by rw [a12, hAh], al1.trans hAh.symm⟩,
      u4, t9, r9, ulNext, tlNext, rlNext, uh0, th0, rh1, future.2 q9⟩
  · intro u9
    obtain ⟨a17, p7, al1, _⟩ := ports.2.2.2.2 u9
    exact ⟨p7, ⟨by rw [a17, hAh], al1.trans hAh.symm⟩, preserveNine u9⟩

#print axioms same_eleven_upper_mismatch_ports
end P196.Research.ElevenUpperMismatchTransition
'''
(r/'ElevenUpperMismatchTransition.lean').write_text(s)
print('source',len(s.encode()))
