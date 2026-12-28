from pathlib import Path
r=Path(__file__).resolve().parent
ports=Path('/workspace/scratch/uniform-nine-matched-ancestor-ports-0001/NineMatchedAncestorPorts.lean').read_text()
helpers=ports[ports.index('private theorem row_bit'):ports.index('def Matched')]
names=['a','p','u','t','r','al','ah','pl','ph','ul','tl','rl','uh','th','rh']
old=['a0','p0','u0','t0','r0','al0','ah0','pl0','ph0','ul0','tl0','rl0','uh0','th0','rh0']
new=['a1','p1','u1','t1','r1','al1','ah1','pl1','ph1','ul1','tl1','rl1','uh1','th1','rh1']
def vals(idx):
 return [f'A ({idx})',f'P ({idx})',f'U ({idx})',f'T U L ({idx})',f'R U L ({idx})',f'carry A (({idx}) + 1)',f'carry A (V - (({idx}) + 1))',f'carry P (({idx}) + 1)',f'carry P (W - (({idx}) + 1))',f'carry U ({idx})',f'carry (T U L) ({idx})',f'carry (R U L) ({idx})',f'carry U (L - (({idx}) + 1))',f'carry (T U L) (L - (({idx}) + 1))',f'carry (R U L) (L - (({idx}) + 1))']
def app(name,args):return name+' '+' '.join('('+x+')'for x in args)
bound=' ∧\n  '.join(x+' ≤ '+('18'if i<5 else'1')for i,x in enumerate(names))
step=[
'al1 = (a1 + al0) / 10','ah0 = (a1 + ah1) / 10',
'p1 = (a1 + al0) % 10 + (a0 + ah0) % 10',
'pl1 = (p1 + pl0) / 10','ph0 = (p1 + ph1) / 10',
'u1 = (p1 + pl0) % 10 + (p0 + ph0) % 10',
'ul1 = (u0 + ul0) / 10','tl1 = (t0 + tl0) / 10','rl1 = (r0 + rl0) / 10',
'uh0 = (u1 + uh1) / 10','th0 = (t1 + th1) / 10','rh0 = (r1 + rh1) / 10',
't1 = (u1 + ul1) % 10 + (u1 + uh1) % 10',
'r1 = (t1 + tl1) % 10 + (t1 + th1) % 10',
'q1 = (r1 + rl1) % 10 + (r1 + rh1) % 10']
head='''import FutureNineFourTransition
import FutureNineFirstExit

namespace P196.Research.ActualNineStateMachine
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineFirstExit
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

'''
defs='def StateBound ('+' '.join(names)+' : Nat) : Prop :=\n  '+bound+'\n\n'
defs+='def StateValid ('+' '.join(names)+' : Nat) : Prop :=\n  '+app('StateBound',names)+''' ∧
  t = (u + ul) % 10 + (u + uh) % 10 ∧
  r = (t + tl) % 10 + (t + th) % 10 ∧
  9 = (r + rl) % 10 + (r + rh) % 10

'''
defs+='def NumericStep ('+' '.join(old+new+['q1'])+' : Nat) : Prop :=\n  '+' ∧\n  '.join(step)+'\n\n'
defs+='def ObservedBound (A P U : Nat → Nat) (V W L i : Nat) : Prop :=\n  '+app('StateBound',vals('i'))+'\n\n'
defs+='def ObservedValid (A P U : Nat → Nat) (V W L i : Nat) : Prop :=\n  '+app('StateValid',vals('i'))+'\n\n'
defs+='def ObservedStep (A P U : Nat → Nat) (V W L i : Nat) : Prop :=\n  '+app('NumericStep',vals('i')+vals('i + 1')+['Q U L (i + 1)'])+'\n\n'
common='''    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1)
'''
bounds='private theorem actual_snapshot_bound\n'+common+'''    (hi : i < V) : ObservedBound A P U V W L i := by
  unfold ObservedBound StateBound
  refine ⟨hA.2.2.1 i hi, hP.2.2.1 i (by omega), hU.2.2.1 i (by omega),
    hT.2.2.1 i (by omega), hR.2.2.1 i (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact row_bit A V (i + 1) hA (by omega)
  · exact row_bit A V (V - (i + 1)) hA (Nat.sub_le _ _)
  · exact row_bit P W (i + 1) hP (by omega)
  · exact row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  · exact row_bit U L i hU (by omega)
  · exact row_bit (T U L) L i hT (by omega)
  · exact row_bit (R U L) L i hR (by omega)
  · exact row_bit U L (L - (i + 1)) hU (Nat.sub_le _ _)
  · exact row_bit (T U L) L (L - (i + 1)) hT (Nat.sub_le _ _)
  · exact row_bit (R U L) L (L - (i + 1)) hR (Nat.sub_le _ _)

'''
state='theorem same_actual_nine_state\n'+common+'''    (hi : i < V)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hFrame : Frame (Q U L) L i) :
    ObservedValid A P U V W L i := by
  unfold ObservedValid StateValid
  refine ⟨actual_snapshot_bound A P U V W L i hA hP hU hT hR hWV hLW hi, ?_, ?_, ?_⟩
  · exact row_ng U L i hU (by omega) hU0
  · exact row_ng (T U L) L i hT (by omega) hT0
  · have he := row_ng (R U L) L i hR (by omega) hR0
    change Q U L i = _ at he
    rw [hFrame.1] at he
    exact he

'''
future='''    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
'''
stepth='theorem same_actual_nine_machine_step\n'+common+future+'''    (hi : i + 1 < V) (hFrame : Frame (Q U L) L i) :
    ObservedValid A P U V W L i ∧ ObservedBound A P U V W L (i + 1) ∧
    ObservedStep A P U V W L i ∧
    (Q U L (i + 1) = 9 ∨ Q U L (i + 1) = 14 ∨
      Q U L (i + 1) = 15 ∨ Q U L (i + 1) = 16) ∧
    (Q U L (i + 1) = 9 →
      ObservedValid A P U V W L (i + 1) ∧ Frame (Q U L) L (i + 1)) := by
  have next := frame_next_support_and_nine_preservation (Q U L) L i hQ hB (by omega)
    hQ1 hB0 hC0 hsmall hFrame
  refine ⟨same_actual_nine_state A P U V W L i hA hP hU hT hR hWV hLW (by omega)
      hU0 hT0 hR0 hFrame,
    actual_snapshot_bound A P U V W L (i + 1) hA hP hU hT hR hWV hLW hi,
    ?_, next.1, ?_⟩
  · unfold ObservedStep NumericStep
    refine ⟨row_low A (i + 1), row_high A V (i + 1) hA hi, ?_,
      row_low P (i + 1), row_high P W (i + 1) hP (by omega), ?_,
      row_low U i, row_low (T U L) i, row_low (R U L) i,
      row_high U L (i + 1) hU (by omega),
      row_high (T U L) L (i + 1) hT (by omega),
      row_high (R U L) L (i + 1) hR (by omega),
      row_ng U L (i + 1) hU (by omega) hU0,
      row_ng (T U L) L (i + 1) hT (by omega) hT0,
      row_ng (R U L) L (i + 1) hR (by omega) hR0⟩
    · have he := row_grow A V i hA hi hGrowA
      rw [hAP (i + 1) (by omega)] at he
      exact he
    · have he := row_grow P W i hP (by omega) hGrowP
      rw [hPU (i + 1) (by omega)] at he
      exact he
  · intro q9
    have hNext := next.2 q9
    exact ⟨same_actual_nine_state A P U V W L (i + 1) hA hP hU hT hR hWV hLW hi
      hU0 hT0 hR0 hNext, hNext⟩

'''
trace='theorem same_actual_first_exit_has_machine_trace\n'+common+future+'''    (hi : i < V) (hFrame : Frame (Q U L) L i) :
    ∃ j, i < j ∧ j < L ∧
      (∀ k, i ≤ k → k < j → Frame (Q U L) L k) ∧
      (Q U L j = 14 ∨ Q U L j = 15 ∨ Q U L j = 16) ∧
      (∀ k, i ≤ k → k < j → k + 1 < V →
        ObservedValid A P U V W L k ∧ ObservedBound A P U V W L (k + 1) ∧
        ObservedStep A P U V W L k) := by
  obtain ⟨j, hij, hjL, hPrefix, values⟩ := actual_frame_has_first_exit (Q U L) L i hQ hB
    (by omega) hQ1 hB0 hC0 hsmall hFrame
  have frames : ∀ k, i ≤ k → k < j → Frame (Q U L) L k := by
    intro k hik hkj
    have hind : i + (k - i) = k := by omega
    rcases frame_interval_or_first_exit (Q U L) L i (k - i) hQ hB hQ1 hB0 hC0 hsmall
        (by omega) hFrame with hKeep | hExit
    · simpa only [hind] using hKeep.1
    · obtain ⟨r, _, hrk, _, hrval⟩ := hExit
      have q9 := hPrefix (i + r) (by omega) (by omega)
      rcases hrval with he | he | he <;> omega
  refine ⟨j, hij, hjL, frames, values, ?_⟩
  intro k hik hkj hkV
  have step := same_actual_nine_machine_step A P U V W L k hA hP hU hT hR hWV hLW
    hQ hB hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hkV (frames k hik hkj)
  exact ⟨step.1, step.2.1, step.2.2.1⟩

'''
s=head+helpers+defs+bounds+state+stepth+trace+'''#print axioms same_actual_nine_state
#print axioms same_actual_nine_machine_step
#print axioms same_actual_first_exit_has_machine_trace
end P196.Research.ActualNineStateMachine
'''
(r/'ActualNineStateMachine.lean').write_text(s)
print(len(s.encode()))
