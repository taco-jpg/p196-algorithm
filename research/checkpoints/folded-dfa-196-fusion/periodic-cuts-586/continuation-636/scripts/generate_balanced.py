#!/usr/bin/env python3
"""Generate a finite double-loop certificate; Lean checks every entry."""
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent

def step_with_path(a, center):
    q = a + ([] if center is None else [center]) + a[::-1]
    carry, digits = [0], []
    for x in q:
        value = x + carry[-1]
        carry.append(value // 10)
        digits.append(value % 10)
    overflow, width = carry[-1], len(q)
    if overflow:
        digits.append(overflow)
    states = [(overflow, carry[i], carry[width-i],
               -1 if overflow == 0 else digits[width-i], i > 0)
              for i in range(len(a)+1)]
    h = len(digits)//2
    output = [digits[i]+digits[-1-i] for i in range(h)]
    out_center = None if len(digits)%2 == 0 else 2*digits[h]
    return output, out_center, states

def li(xs):
    return '['+','.join(map(str,xs))+']'

def ce(c):
    return 'none' if c is None else 'some '+str(c)

def st(s):
    return '⟨'+','.join(str(x).lower() for x in s)+'⟩'

def word(a,c):
    return '⟨'+li(a)+','+ce(c)+'⟩'

def pattern(a,c):
    return '⟨'+','.join([li(a[:4]),li(a[4:6]),li(a[4:16]),
                        li(a[16:18]),li(a[16:]),ce(c)])+'⟩'

parts = ['''import DoubleStrip

/-! A balanced two-cut rejection family from the actual time-12 word.
The repeated objects are pair-sum blocks, not decimal digit blocks. -/
namespace Fusion196.BalancedPeriodic
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def A : List Nat := [11,0]
def B : List Nat := [15,8]
def expanded (r : Nat) : Word := ⟨power A r ++ power B r, none⟩
''']
a,c=[11,0]*5+[15,8]*5,None
evidence=[]
for t in range(10):
    parts.append(f'def row{t} : DoubleStrip := {pattern(a,c)}\n')
    evidence.append({'time':t,'pairs':a,'center':c})
    if t==9:break
    b,d,states=step_with_path(a,c)
    assert states[4]==states[6] and states[16]==states[18]
    ks=[s[2] for s in states[1:]]
    witness='⟨'+','.join([str(states[0][0]),st(states[4]),st(states[16]),st(states[-1]),
                          li(ks[:4]),li(ks[4:6]),li(ks[4:16]),li(ks[16:18]),
                          li(ks[16:]),li(b[16:len(a)])])+'⟩'
    parts.append(f'def edge{t} : DoubleWitness := {witness}\n')
    a,c=b,d
parts.append('def trace : List (DoubleWitness × DoubleStrip) := ['+
             ','.join(f'(edge{i},row{i+1})' for i in range(9))+']\n')
parts.append('theorem trace_check : check row0 trace = true := by decide +kernel\n')
parts.append('''
theorem row0_word (m n : Nat) :
    row0.word m n = ⟨power A (m+5) ++ power B (n+5), none⟩ := by
  have hm : m+5 = 2+m+3 := by omega
  have hn : n+5 = 3+n+2 := by omega
  rw [hm,hn]
  simp only [power_add]
  simp only [power, A, B, row0, DoubleStrip.word,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil]

theorem independent_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (m n : Nat) : ¬ M.accepts ⟨power A (m+5) ++ power B (n+5), none⟩ := by
  rw [← row0_word]
  exact check_rejected hc hs row0 trace trace_check m n
''')
for r in [2,3,4]:
    a,c=[11,0]*r+[15,8]*r,None
    chain=[]
    for t in range(9):
        a,c,_=step_with_path(a,c)
        chain.append(word(a,c))
    assert all(x<=9 for x in a) and (c is None or c<=9)
    parts.append(f'def short{r} : List Word := ['+','.join(chain)+']\n')
    parts.append(f'theorem short{r}_check : checkBadChain (expanded {r}) short{r} = true := by decide +kernel\n')
parts.append('''
theorem balanced_rejected {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (r : Nat) (hr : 2 ≤ r) : ¬ M.accepts (expanded r) := by
  by_cases h2 : r=2
  · subst r
    exact badChain_rejected M hc hs _ _ short2_check
  by_cases h3 : r=3
  · subst r
    exact badChain_rejected M hc hs _ _ short3_check
  by_cases h4 : r=4
  · subst r
    exact badChain_rejected M hc hs _ _ short4_check
  have he : r-5+5=r := by omega
  simpa only [he, expanded] using independent_rejected M hc hs (r-5) (r-5)

theorem original_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7],some 18⟩) : M.accepts (expanded 1) :=
  initial_accept M hc hseed _ (by decide +kernel)

theorem balanced_lengths (r : Nat) :
    (power A r).length = 2*r ∧ (power B r).length = 2*r := by
  simp [power_length, A, B, Nat.mul_comm]

theorem power_return_multiple {N : Nat} (M : DFA N) (q : Fin N)
    (u : List Nat) (a b : Nat) (ha : M.run q (power u a)=q) :
    M.run q (power u (a*b))=q := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.mul_succ,power_add,DFA.run_append,ih,ha]

/-- A positive common multiple makes both chunk increments identical. -/
theorem incompatible_periodic_cuts {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7],some 18⟩)
    (a b : Nat) (ha : 0<a) (hb : 0<b)
    (hA : M.run (M.run M.start A) (power A a)=M.run M.start A)
    (hB : M.run (M.run M.start (A++B)) (power B b)=M.run M.start (A++B)) : False := by
  have rA := power_return_multiple M (M.run M.start A) A a b hA
  have rB := power_return_multiple M (M.run M.start (A++B)) B b a hB
  rw [Nat.mul_comm b a] at rB
  have hp : 0<a*b := Nat.mul_pos ha hb
  apply balanced_rejected M hc hs (a*b+1) (by omega)
  have hpos := original_accepted M hc hseed
  change M.final (M.run M.start (A++B)) none=true at hpos
  change M.final (M.run M.start (power A (a*b+1) ++ power B (a*b+1))) none=true
  rw [show a*b+1=1+a*b by omega,power_add,power_add]
  simp only [power, List.append_nil, DFA.run_append]
  rw [rA]
  have hf := congrArg (fun q => M.final q none) rB
  simpa only [DFA.run_append] using hf.trans hpos

#print axioms trace_check
#print axioms row0_word
#print axioms independent_rejected
#print axioms short2_check
#print axioms short3_check
#print axioms short4_check
#print axioms balanced_rejected
#print axioms original_accepted
#print axioms balanced_lengths
#print axioms power_return_multiple
#print axioms incompatible_periodic_cuts
end Fusion196.BalancedPeriodic
''')
(ROOT/'BalancedTime12.lean').write_text('\n'.join(parts))
(ROOT/'balanced_trace.json').write_text(json.dumps(evidence,indent=2)+'\n')
print('Generated BalancedTime12.lean and balanced_trace.json')
