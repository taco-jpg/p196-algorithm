from pathlib import Path
import json
p=Path(__file__).resolve().parent;D=json.loads((p/'head1-fiber-data.json').read_text());ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
def head(imp):return f'import {imp}\nnamespace {ns}\nopen Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer\nopen NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 40000\n'
def end():return f'end {ns}\n'
def rows(x):
 a=list(x)
 while len(a)%16:a.append([])
 return '[\n'+',\n'.join('['+','.join('['+','.join(map(str,r))+']' for r in a[i:i+16])+']' for i in range(0,len(a),16))+'\n]'
s=head('Head1FullData')+f'''def fullProfile : DFA (223*29) := join compact fullHead29
def fullFiberBlocks : List (List (List (Fin 29))) := {rows(D['fiber'])}
def fullFiber (a : Fin 223) : List (Fin 29) := fastLookup 16 fullFiberBlocks a.val
def fullFiberCheck (a : Fin 223) (q : Fin 19) : Bool := (fullFiber a).all (fun b => decide (fullHead29.step b q.val∈fullFiber (compact.step a q.val)))
theorem full_fiber_init : fullHead29.start∈fullFiber compact.start := by decide +kernel
theorem full_fiber_empty : (1:Fin 29)∈fullFiber 1 := by decide +kernel
#print axioms full_fiber_init
#print axioms full_fiber_empty
'''
(p/'Head1FiberData.lean').write_text(s+end());R=223;ck=8;batch=4;parts=[];ss=[]
for i in range(0,R,ck):
 k=min(ck,R-i);n=f'full_fiber_chunk{i}';parts.append(n);ss.append(f'theorem {n} : ∀ (a : Fin {k}) (q : Fin 19), let i : Fin 223 := ⟨a.val+{i},by have := a.isLt; omega⟩; fullFiberCheck i q=true := by decide +kernel\n#print axioms {n}\n')
mods=[]
for i in range(0,len(ss),batch):
 m=f'Head1FiberChecks{i//batch+1}';mods.append(m);(p/(m+'.lean')).write_text(head('Head1FiberData')+''.join(ss[i:i+batch])+end())
s=head(mods[0]).replace('import '+mods[0]+'\n',''.join('import '+m+'\n' for m in mods))+'theorem full_fiber_cert : ∀ (i : Fin 223) (q : Fin 19), fullFiberCheck i q=true := by\n  intro i q\n  have hbound := i.isLt\n'
for j,i in enumerate(range(0,R,ck)):
 k=min(ck,R-i);ind='  '+'  '*j
 if i+k<R:s+=f'{ind}by_cases hh{i} : i.val<{i+k}\n';ind+='  ';s+=ind[:-2]+'· '
 else:s+=ind
 s+=f'have hh : i.val-{i}<{k} := by omega\n{ind}have he : (⟨(i.val-{i})+{i},by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-{i}+{i}=i.val; omega)\n{ind}simpa only [he] using ({parts[j]} ⟨i.val-{i},hh⟩ q)\n'
 if i+k<R:s+=ind[:-2]+'·\n'
s+='''#print axioms full_fiber_cert

theorem full_fiber_step (a : Fin 223) (b : Fin 29) (q : Nat) (h : b∈fullFiber a) :
    fullHead29.step b q∈fullFiber (compact.step a q) := by
  by_cases hq : q<19
  · have H := full_fiber_cert a ⟨q,hq⟩
    unfold fullFiberCheck at H
    exact of_decide_eq_true ((List.all_eq_true.mp H) b h)
  · change arrStep (by decide : 0<29) fullHeadTr 1 b q∈fullFiber (arrStep (by decide : 0<223) compactTr 1 a q)
    simp only [arrStep,if_neg hq]
    exact full_fiber_empty

theorem full_fiber_run (a : Fin 223) (b : Fin 29) (xs : List Nat) (h : b∈fullFiber a) :
    fullHead29.run b xs∈fullFiber (compact.run a xs) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons q qs ih => rw [DFA.run_cons,DFA.run_cons]; exact ih _ _ (full_fiber_step a b q h)

theorem full_fiber_reached (xs : List Nat) : fullHead29.run fullHead29.start xs∈fullFiber (compact.run compact.start xs) :=
  full_fiber_run _ _ xs full_fiber_init

#print axioms full_fiber_step
#print axioms full_fiber_run
#print axioms full_fiber_reached
'''
(p/'Head1FiberExact.lean').write_text(s+end());(p/'head1-fiber-modules.txt').write_text('\n'.join(['Head1FiberData']+mods+['Head1FiberExact'])+'\n')
