from pathlib import Path
import json
p=Path(__file__).resolve().parent;D=json.loads((p/'full-hybrid-data.json').read_text());ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
def head(imp):return f'import {imp}\nnamespace {ns}\nopen Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer\nopen NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 40000\n'
def end():return f'end {ns}\n'
def block(x,fmt,pad,B=16):
 a=list(x)
 while len(a)%B:a.append(pad)
 return '[\n'+',\n'.join('['+','.join(fmt(z) for z in a[i:i+B])+']' for i in range(0,len(a),B))+'\n]'
def tup(z):return '('+','.join(map(str,z))+')'
def bfmt(z):return str(z).lower()
mods=[]
for kind in ['mixed','full']:
 P='Hybrid'+kind.title();V='hybrid'+kind.title();g=D[kind];L=len(g['nodes']);R='223' if kind=='mixed' else '(223*29)';S='compact' if kind=='mixed' else 'fullProfile'
 s=head('Head1FiberData').replace('import Head1FiberData\n','import Head1FiberData\nimport MixedGraphCertificate\n')+f'''abbrev {P}Count := {L}
def {V}NodeBlocks : List (List (MixedNode (223*29) {R})) := {block(g['nodes'],tup,(0,0,0))}
def {V}ParentBlocks : List (List (Fin {P}Count × Nat × Nat)) := {block(g['parents'],tup,(0,0,0))}
def {V}MarkedBlocks : List (List Bool) := {block(g['marks'],bfmt,False)}
def {V}PredBlocks : List (List (Fin {P}Count × Nat × Nat)) := {block(g['pred'],tup,(0,0,0))}
def {V}Node (i : Fin {P}Count) := fastLookup 16 {V}NodeBlocks i.val
def {V}Parent (i : Fin {P}Count) := fastLookup 16 {V}ParentBlocks i.val
def {V}Marked (i : Fin {P}Count) := fastLookup 16 {V}MarkedBlocks i.val
def {V}Pred (i : Fin {P}Count) := fastLookup 16 {V}PredBlocks i.val
instance {V}DecArc (a b : MixedNode (223*29) {R}) (q o : Nat) : Decidable (MixedArc fullProfile {S} a b q o) := inferInstanceAs (Decidable (q<19 ∧ (b.1.val,o)∈stepRows a.1.val q ∧ fullProfile.step a.2.1 q=b.2.1 ∧ {S}.step a.2.2 o=b.2.2))
def {V}ReachCheck (i : Fin {P}Count) : Prop := i.val=0 ∨ (({V}Parent i).1.val<i.val ∧ MixedArc fullProfile {S} ({V}Node ({V}Parent i).1) ({V}Node i) ({V}Parent i).2.1 ({V}Parent i).2.2)
instance {V}DecReach (i : Fin {P}Count) : Decidable ({V}ReachCheck i) := inferInstanceAs (Decidable (i.val=0 ∨ (({V}Parent i).1.val<i.val ∧ MixedArc fullProfile {S} ({V}Node ({V}Parent i).1) ({V}Node i) ({V}Parent i).2.1 ({V}Parent i).2.2)))
def {V}PredCheck (i : Fin {P}Count) : Prop := {V}Marked i=true → {V}Marked ({V}Pred i).1=true ∧ MixedArc fullProfile {S} ({V}Node ({V}Pred i).1) ({V}Node i) ({V}Pred i).2.1 ({V}Pred i).2.2
instance {V}DecPred (i : Fin {P}Count) : Decidable ({V}PredCheck i) := inferInstanceAs (Decidable ({V}Marked i=true → {V}Marked ({V}Pred i).1=true ∧ MixedArc fullProfile {S} ({V}Node ({V}Pred i).1) ({V}Node i) ({V}Pred i).2.1 ({V}Pred i).2.2))
theorem {V}_origin : {V}Node 0=mixedOrigin fullProfile {S} := by decide +kernel
#print axioms {V}_origin
'''
 m=P+'Data';mods.append(m);(p/(m+'.lean')).write_text(s+end());dataMod=m
 ck=24;batch=4;ss=[];names=[]
 for i in range(0,L,ck):
  k=min(ck,L-i);n=f'{V}_check_chunk{i}';names.append(n);ss.append(f'theorem {n} : ∀ (a : Fin {k}), let i : Fin {P}Count := ⟨a.val+{i},by change a.val+{i}<{L}; have := a.isLt; omega⟩; {V}ReachCheck i ∧ {V}PredCheck i := by decide +kernel\n#print axioms {n}\n')
 checks=[]
 for i in range(0,len(ss),batch):
  m=f'{P}Checks{i//batch+1}';checks.append(m);mods.append(m);(p/(m+'.lean')).write_text(head(dataMod)+''.join(ss[i:i+batch])+end())
 s=head(checks[0]).replace('import '+checks[0]+'\n',''.join('import '+m+'\n' for m in checks))+f'theorem {V}_check : ∀ (i : Fin {P}Count), {V}ReachCheck i ∧ {V}PredCheck i := by\n  intro i\n  have hbound : i.val<{L} := i.isLt\n'
 for j,i in enumerate(range(0,L,ck)):
  k=min(ck,L-i);ind='  '+'  '*j
  if i+k<L:s+=f'{ind}by_cases hh{i} : i.val<{i+k}\n';ind+='  ';s+=ind[:-2]+'· '
  else:s+=ind
  s+=f'have hh : i.val-{i}<{k} := by omega\n{ind}have he : (⟨(i.val-{i})+{i},by change (i.val-{i})+{i}<{L}; omega⟩ : Fin {P}Count)=i := Fin.ext (by change i.val-{i}+{i}=i.val; omega)\n{ind}simpa only [he] using ({names[j]} ⟨i.val-{i},hh⟩)\n'
  if i+k<L:s+=ind[:-2]+'·\n'
 s+=f'''#print axioms {V}_check
def {V}Cert : MixedGraphCert fullProfile {S} {P}Count where
  pos := by decide
  node := {V}Node
  parent := {V}Parent
  mark := {V}Marked
  pred := {V}Pred
  origin := {V}_origin
  reach i := ({V}_check i).1
  cofinal i := ({V}_check i).2
'''
 m=P+'Exact';mods.append(m);(p/(m+'.lean')).write_text(s+end())
(p/'full-hybrid-graph-modules.txt').write_text('\n'.join(mods)+'\n');print(len(mods),'graph modules')
