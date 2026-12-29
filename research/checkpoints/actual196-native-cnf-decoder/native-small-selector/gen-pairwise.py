import json
from collections import deque
from pathlib import Path
D=json.load(open('head13-d2.json'))['layers'][-1];E=json.load(open('head3-d2.json'))['layers'][-1]
T,F=D['trans'],D['final'];U,G=E['trans'],E['final']
ids={(0,0):0};todo=deque([(0,0)]);ss=[];tr=[]
while todo:
 a,b=todo.popleft();ss.append((a,b));row=[]
 for q in range(19):
  p=T[a][q],U[b][q]
  if p not in ids:ids[p]=len(ids);todo.append(p)
  row.append(ids[p])
 tr.append(row)
N=len(ss)
em=ids[(1,1)];print('pair product reachable',N,'empty',em)
def ar(xs):return '#[\n'+',\n'.join('#['+','.join(('true' if x else 'false') if isinstance(x,bool) else str(x) for x in r)+']' for r in xs)+'\n]'
out='''import CompactCandidate
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedDFA Agent107.FoldedTransducer FinitePrefixCertificate Fusion196.Forward ProductTest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
'''
out+=f'''def head3Tr : Array (Array Nat) := {ar(U)}
def head3Final : Array (Array Bool) := {ar(G)}
def head3Observer : DFA 8 := arrDFA (by decide) head3Tr head3Final 1
theorem head3_seed : head3Observer.accepts ⟨[7],some 18⟩ := rfl
theorem head3_first : head3Observer.accepts ⟨[5,0],some 18⟩ := rfl
theorem head3_second : ¬ head3Observer.accepts ⟨[6,7],some 18⟩ := by
  intro h
  have he : head3Observer.final (head3Observer.run head3Observer.start [6,7]) (some 18) = false := by decide +kernel
  exact Bool.false_ne_true (he.symm.trans h)
theorem head3_split_aliases : head3Observer.run head3Observer.start [6,7] ≠ head3Observer.run head3Observer.start [5,0] := by decide +kernel
def pairRows : Array (Fin 9 × Fin 8) := #[{','.join(f"({a},{b})" for a,b in ss)}]
def pairTr : Array (Array Nat) := {ar(tr)}
def pairDecode (a : Fin {N}) : Fin 9 × Fin 8 := pairRows[a.val]!
def pair11 : DFA {N} where
  positive := by decide
  step := arrStep (by decide) pairTr {em}
  final a c := min2.final (pairDecode a).1 c
theorem pair_init : pairDecode pair11.start = (min2.start,head3Observer.start) := by decide +kernel
theorem pair_empty : pairDecode {em} = (1,1) := by decide +kernel
theorem pair_step_small : ∀ (a : Fin {N}) (q : Fin 19), pairDecode (pair11.step a q.val) =
    (min2.step (pairDecode a).1 q.val,head3Observer.step (pairDecode a).2 q.val) := by decide +kernel
theorem pair_step_all (a : Fin {N}) (q : Nat) : pairDecode (pair11.step a q) =
    (min2.step (pairDecode a).1 q,head3Observer.step (pairDecode a).2 q) := by
  by_cases h : q<19
  · exact pair_step_small a ⟨q,h⟩
  · change pairDecode (arrStep (by decide : 0<{N}) pairTr {em} a q) =
      (arrStep (by decide : 0<9) minTr2 1 (pairDecode a).1 q,
        arrStep (by decide : 0<8) head3Tr 1 (pairDecode a).2 q)
    simp [arrStep,h,pair_empty]
theorem pair_run (a : Fin {N}) (xs : List Nat) : pairDecode (pair11.run a xs) =
    (min2.run (pairDecode a).1 xs,head3Observer.run (pairDecode a).2 xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons q qs ih => rw [DFA.run_cons,DFA.run_cons,DFA.run_cons,ih,pair_step_all]
theorem pair_language (w : Word) : pair11.accepts w ↔ min2.accepts w := by
  unfold DFA.accepts
  change min2.final (pairDecode (pair11.run pair11.start w.pairs)).1 w.center = true ↔ _
  rw [pair_run,pair_init]
theorem pair_seed_first : pair11.run pair11.start [7] ≠ pair11.run pair11.start [5,0] := by decide +kernel
theorem pair_seed_second : pair11.run pair11.start [7] ≠ pair11.run pair11.start [6,7] := by decide +kernel
theorem pair_first_second : pair11.run pair11.start [5,0] ≠ pair11.run pair11.start [6,7] := by decide +kernel
theorem pair_next_alias : pair11.run pair11.start [7,5] = pair11.run pair11.start [7] := by decide +kernel
def pairRepair : DFA (54*{N}) := join learner54 pair11
theorem pairRepair_safe_image : Safe (image pairRepair) := join_safe_image _ _ learner_image_safe
theorem pairRepair_seed_excluded : ¬ (TerminalGraph.greatestRepair pairRepair).accepts ⟨[7],some 18⟩ := by
  intro h
  have hn := family_repair_conflict (TerminalGraph.greatestRepair pairRepair) (TerminalGraph.greatestRepair_closed pairRepair)
    (TerminalGraph.greatestRepair_image_safe pairRepair pairRepair_safe_image) h 0
  apply hn
  change (join learner54 pair11).run (join learner54 pair11).start [7,5] =
    (join learner54 pair11).run (join learner54 pair11).start [7]
  rw [join_start,join_run,join_run,pair_next_alias]
  rw [show learner54.run learner54.start [7,5] = learner54.run learner54.start [7] from family_input_state 0]
#print axioms head3_seed
#print axioms head3_first
#print axioms head3_second
#print axioms head3_split_aliases
#print axioms pair_init
#print axioms pair_empty
#print axioms pair_step_small
#print axioms pair_step_all
#print axioms pair_run
#print axioms pair_language
#print axioms pair_seed_first
#print axioms pair_seed_second
#print axioms pair_first_second
#print axioms pair_next_alias
#print axioms pairRepair_safe_image
#print axioms pairRepair_seed_excluded
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
'''
Path('PairwiseSelector.lean').write_text(out)
