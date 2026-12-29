exec(open('search-small.py').read().split('y1=cell')[0])
D=json.load(open('head13-d2.json')); V=D['layers'][-1]['trans']
ids={(0,0):0};todo=deque([(0,0)]);rows=[];tr=[]
while todo:
 a,b=todo.popleft(); rows.append((a,b)); row=[]
 for q in range(19):
  p=T[a][q],V[b][q]
  if p not in ids:ids[p]=len(ids);todo.append(p)
  row.append(ids[p])
 tr.append(row)
K=len(rows);e=ids[(1,1)];print('compact',K,'empty',e)
out='''import CoarseSelectorData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedDFA Agent107.FoldedTransducer FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
'''
out+=f'def compactRows : Array (Fin 54 × Fin 9) := #[{",".join(f"({a},{b})" for a,b in rows)}]\n'
out+='def compactTr : Array (Array Nat) := #[\n'+',\n'.join('#['+','.join(map(str,row))+']' for row in tr)+'\n]\n'
out+=f'''def decodeCompact (a : Fin {K}) : Fin 54 × Fin 9 := compactRows[a.val]!
def compact82 : DFA {K} where
  positive := by decide
  step := arrStep (by decide) compactTr {e}
  final a c := learner54.final (decodeCompact a).1 c
theorem compact_init : decodeCompact compact82.start = (learner54.start,min2.start) := by decide +kernel
theorem compact_empty : decodeCompact {e} = (1,1) := by decide +kernel
theorem compact_step_small : ∀ (a : Fin {K}) (q : Fin 19),
    decodeCompact (compact82.step a q.val) =
      (learner54.step (decodeCompact a).1 q.val,min2.step (decodeCompact a).2 q.val) := by decide +kernel
theorem compact_step_all (a : Fin {K}) (q : Nat) :
    decodeCompact (compact82.step a q) =
      (learner54.step (decodeCompact a).1 q,min2.step (decodeCompact a).2 q) := by
  by_cases h : q<19
  · exact compact_step_small a ⟨q,h⟩
  · change decodeCompact (arrStep (by decide : 0<{K}) compactTr {e} a q) =
      (step54 (decodeCompact a).1 q,arrStep (by decide : 0<9) minTr2 1 (decodeCompact a).2 q)
    simp [arrStep,step54,h,compact_empty]
def compact_base_quotient : SelectorQuotient compact82 learner54 where
  map a := (decodeCompact a).1
  initial := congrArg Prod.fst compact_init
  step a q := congrArg Prod.fst (compact_step_all a q)
  final a c := rfl
theorem compact_language (w : Word) : compact82.accepts w ↔ learner54.accepts w :=
  quotient_accepts compact82 learner54 compact_base_quotient w
theorem compact_image_safe : Safe (image compact82) := by
  intro L q ha hw
  exact learner_image_safe L q ha (image_mono (fun w h => (compact_language w).1 h) _ hw)
theorem compact_seed : compact82.accepts ⟨[7],some 18⟩ := (compact_language _).2 learner_seed
theorem selector_seed : min2.accepts ⟨[7],some 18⟩ := rfl
theorem selector_first_excluded : ¬ min2.accepts ⟨[5,0],some 18⟩ := by
  intro h
  have hn : min2.final (min2.run min2.start [5,0]) (some 18) = false := by decide +kernel
  exact Bool.false_ne_true (hn.symm.trans h)
theorem selector_second_excluded : ¬ min2.accepts ⟨[6,7],some 18⟩ := by
  intro h
  have hn : min2.final (min2.run min2.start [6,7]) (some 18) = false := by decide +kernel
  exact Bool.false_ne_true (hn.symm.trans h)
theorem compact_split_first : compact82.run compact82.start [5,0] ≠ compact82.run compact82.start [7] := by decide +kernel
theorem compact_split_second : compact82.run compact82.start [6,7] ≠ compact82.run compact82.start [7] := by decide +kernel
theorem compact_next_alias : compact82.run compact82.start [7,5] = compact82.run compact82.start [7] := by decide +kernel
theorem compact_clash_path : checkCounter compact82 compact82 ⟨[14,11],some 16⟩ [.row 1 5,.row 12 5] = true := by decide +kernel
theorem compact_not_closed : ¬ Closed compact82 := by
  intro h
  have hn := checkCounter_sound compact82 compact82 _ _ compact_clash_path
  exact hn.2 ((image_inclusion compact82).2 ⟨h,compact_seed⟩ _ hn.1)
theorem compact_no_relabel (M : DFA {K}) (hstep : ∀ a q, M.step a q = compact82.step a q) :
    checkSparseRepair M = false := by
  have hrun (a : Fin {K}) (xs : List Nat) : M.run a xs = compact82.run a xs := by
    induction xs generalizing a with
    | nil => rfl
    | cons q qs ih => rw [DFA.run_cons,DFA.run_cons,hstep,ih]
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    have hn := family_repair_conflict M h.1 h.2.2 h.2.1 0
    change M.run M.start [7,5] ≠ M.run M.start [7] at hn
    have hz : M.start = compact82.start := Fin.ext rfl
    rw [hrun,hrun,hz] at hn
    exact False.elim (hn compact_next_alias)
theorem compact_greatest_seed_excluded : ¬ (greatestRepair compact82).accepts ⟨[7],some 18⟩ := by
  intro h
  have hn := family_repair_conflict (greatestRepair compact82) (greatestRepair_closed compact82)
    (greatestRepair_image_safe compact82 compact_image_safe) h 0
  exact hn compact_next_alias
#print axioms compact_init
#print axioms compact_empty
#print axioms compact_step_small
#print axioms compact_step_all
#print axioms compact_language
#print axioms compact_image_safe
#print axioms compact_seed
#print axioms selector_seed
#print axioms selector_first_excluded
#print axioms selector_second_excluded
#print axioms compact_split_first
#print axioms compact_split_second
#print axioms compact_next_alias
#print axioms compact_clash_path
#print axioms compact_not_closed
#print axioms compact_no_relabel
#print axioms compact_greatest_seed_excluded
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
'''
Path('CompactCandidate.lean').write_text(out)
