"""Generate the two uniform witnesses and actual positive cells from exact carries."""
from strip import *
from pathlib import Path
import json

pre="""import P196.FoldedDFAMonitor.ForcedTransitionCollisions.Loops

/-! Infinite forbidden strips and forced-state separations for the original checker.
    The arithmetic path of an alias is never assumed to be the orbit of 196. -/
namespace Fusion196.Padded
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate Fusion196.Loops
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

variable {N : Nat} {B : BooleanDFA N} {raw : Fin N → MonitorState → Bool}
    {rb : State → Fin N → Fin N → Bool}

theorem forbidden (pass : checkBooleanCertificate196 B raw rb = true)
    (s : Strip) (ts : List (Witness × Strip)) (hc : check s ts = true) (n : Nat) :
    ¬ B.toDFA.accepts (s.word n) := by
  simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc] at pass
  obtain ⟨ho, hs, hh, _⟩ := pass
  exact check_ok (guard_ok hs ((checkOneHot_iff B).mp ho))
    ((checkHorn_iff B.toDFA rb).mp hh) s ts hc n

"""
def stripProof(s):
    m,i,w,rows=find(s)
    assert m==6 and i==4
    out=f'def {s} : Strip := {strip(w,i)}\n\ndef {s}Path : List (Witness × Strip) := [\n'
    entries=[]
    for h,mid,last,l,r,em,v in rows:
        entries.append(f'  (⟨{h},{state(mid)},{state(last)},{render(l)},{render(r)},{render(em)}⟩,{strip(v,i)})')
    out+=',\n'.join(entries)+']\n\n'
    out+=f'''theorem {s}_checked : check {s} {s}Path = true := by decide +kernel

theorem {s}_rejected (pass : checkBooleanCertificate196 B raw rb = true) (n : Nat) :
    ¬ B.toDFA.accepts ({s}.word n) :=
  forbidden pass {s} {s}Path {s}_checked n

'''
    return out

support="""/-- A witness for a single full-word transfer under the original Horn rows. -/
structure Hop where
  flag : Nat
  last : State
  high : List Nat
  emitted : List Nat
  output : Word

def validHop (w : Word) (e : Hop) : Bool :=
  decide (e.flag ≤ 1) &&
  walk (initial e.flag) e.last w.pairs e.emitted e.high &&
  decide (Terminal e.last w.center) &&
  decide (e.output.pairs = e.emitted ++ (terminalExtra e.last w.center).toList) &&
  decide (e.output.center = terminalCenter e.last w.center)

theorem hop_ok {M : DFA N} {R : State → Fin N → Fin N → Prop}
    (h : Horn M R) (w : Word) (e : Hop) (ok : validHop w e = true)
    (ha : M.accepts w) : M.accepts e.output := by
  simp only [validHop, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ok
  obtain ⟨hg, hw, ht, hp, hc⟩ := ok
  obtain ⟨hs, hr⟩ := walk_ok h _ _ _ _ _ hw _ _ (Table.starts_mem e.flag hg) (h.starts e.flag hg)
  have term := h.terminals _ (Table.terminal_complete _ _ hs ht) _ _ hr
  simp only [DFA.accepts, hp, hc, DFA.run_append]
  exact term ha

def follows (w goal : Word) : List Hop → Bool
  | [] => decide (w = goal)
  | e :: es => validHop w e && follows e.output goal es

theorem follows_ok {M : DFA N} {R : State → Fin N → Fin N → Prop}
    (h : Horn M R) (w goal : Word) (es : List Hop) (ok : follows w goal es = true)
    (ha : M.accepts w) : M.accepts goal := by
  induction es generalizing w with
  | nil =>
    have eq : w = goal := of_decide_eq_true ok
    rwa [← eq]
  | cons e es ih =>
    simp only [follows, Bool.and_eq_true] at ok
    exact ih e.output ok.2 (hop_ok h w e ok.1 ha)

"""
def force(first,last,orbit):
    out=f'def w{last} : Word := {word(orbit[last])}\n\n'
    entries=[]
    for j in range(first,last):
        w=orbit[j]
        v,st=step(w)
        assert v==orbit[j+1]
        hs=[r[2] for r in st[1:]]
        entries.append(f'  ⟨{st[0][0]},{state(st[-1])},{render(hs)},{render(v[0][:len(w[0])])},{word(v)}⟩')
    out+=f'private def to{last} : List Hop := [\n'+',\n'.join(entries)+']\n\n'
    out+=f'''private theorem legal{last} : follows w{first} w{last} to{last} = true := by decide +kernel

theorem forced{last} (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.accepts w{last} := by
  have ha := forced{first} pass
  simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc] at pass
  exact follows_ok ((checkHorn_iff B.toDFA rb).mp pass.2.2.1) _ _ _ legal{last} ha

'''
    return out

def main():
    orbit=list(actual(118))
    out=pre+stripProof('fsnE')+stripProof('efoC')+support
    out+=f'def w41 : Word := {word(orbit[41])}\n\n'
    out+='''theorem forced41 (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.accepts w41 := by
  simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc] at pass
  obtain ⟨_, _, hh, hi⟩ := pass
  have h := (checkHorn_iff B.toDFA rb).mp hh
  exact initial_accept B.toDFA (horn_next_closed B.toDFA _ h)
    ((checkActual196Seed_iff B).mp hi) w41 (by decide +kernel)

'''
    for i,j in [(41,59),(59,74),(74,96),(96,109),(109,118)]:
        out+=force(i,j,orbit)
    out+='''theorem distinguish {M : DFA N} {a b : Word} (ha : M.accepts a) (hb : ¬ M.accepts b)
    (hc : a.center = b.center) : M.run M.start a.pairs ≠ M.run M.start b.pairs := by
  intro e
  apply hb
  unfold DFA.accepts at ha ⊢
  rwa [e, hc] at ha

'''
    for t,s in [(59,'fsnE'),(74,'fsnE'),(96,'fsnE'),(109,'efoC'),(118,'efoC')]:
        out+=f'''theorem separate{t} (pass : checkBooleanCertificate196 B raw rb = true) (n : Nat) :
    B.toDFA.run B.toDFA.start w{t}.pairs ≠ B.toDFA.run B.toDFA.start ({s}.word n).pairs :=
  distinguish (forced{t} pass) ({s}_rejected pass n) rfl

'''
    for t in ['fsnE_rejected','efoC_rejected','forced74','separate59','separate74','separate96','separate109','separate118']:
        out+=f'#print axioms {t}\n'
    out+='end Fusion196.Padded\n'
    Path('PaddedAliases.lean').write_text(out)
if __name__=='__main__':
    main()
