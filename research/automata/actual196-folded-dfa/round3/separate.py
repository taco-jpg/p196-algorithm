"""Generate the two short, independently checkable arithmetic histories for the depth-seven collision."""
from context import *
from pathlib import Path
def emit(w):
    a=','.join(str(ord(c)-97) for c in w[:-1])
    b='none' if w[-1]=='A' else f'some {2*(ord(w[-1])-66)}'
    return '⟨['+a+'], '+b+'⟩'
def sequence(L):return '[\n  '+',\n  '.join(map(emit,L))+']'
u=dict(orbit(63))
assert u[62]=='ramcrdbbogjobieA'
v=[fold(8409)]
assert v==['reA']
for i in range(11):v.append(fold(value(v[-1])))
assert value(v[-1])==8836886388
out='''import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Orbit
import P196.Automata.Actual196.FoldedDFA.Actual196Certificate

/-! The mandatory separation used to reject the seven-step monitor.
    The transition-table identification is computational. The separation of
    these two particular words holds for any passing DFA. -/
namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

'''
out+='def through62 : List Word := '+sequence([u[i] for i in range(42,63)])+'\n'
out+='def intoPalindrome : List Word := '+sequence(v[1:])+'\n'
out+=f'''
theorem from41 : checkForwardChain {emit(u[41])} through62 = true := by decide +kernel
theorem bad8409 : checkBadChain {emit(v[0])} intoPalindrome = true := by decide +kernel

theorem required_separation_62 {{N : Nat}} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.run B.toDFA.start {[ord(c)-97 for c in u[62][:-1]]} ≠
    B.toDFA.run B.toDFA.start [17,4] := by
  simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc] at pass
  obtain ⟨ho, hs, hh, hi⟩ := pass
  have hc := horn_next_closed B.toDFA (fun s a b => rb s a b = true)
    ((checkHorn_iff B.toDFA rb).mp hh)
  have hs' := safety_rows_sound B raw hs ((checkOneHot_iff B).mp ho)
  have ha := initial_accept B.toDFA hc ((checkActual196Seed_iff B).mp hi)
    {emit(u[41])} (by decide +kernel)
  have ht := forwardChain_accepted B.toDFA hc _ _ from41 ha {emit(u[62])} (by decide +kernel)
  exact common_suffix_distinguishes B.toDFA _ _ [] none ht
    (badChain_rejected B.toDFA hc hs' _ _ bad8409)

#print axioms required_separation_62
end Fusion196
'''
Path('lean/Separation.lean').write_text(out)
