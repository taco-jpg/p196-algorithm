"""Generate exact finite center observation certificates from original scalar step/finish rows. No proof until Lean checks every transition/terminal and generic semantic composition."""
from pathlib import Path
import os,json
from collections import deque,defaultdict
from functools import reduce
out=Path(__file__).resolve().parent;os.chdir(out.parent.parent)
exec(open('coarse.py').read().split('for rej,depth,tag')[0]);exec('def multpre'+open('all-head/diagnostic-head-family.py').read().split('def multpre')[1].split('V=[list')[0]);
ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
def header(imp):return ''.join('import '+i+'\n' for i in imp)+f'namespace {ns}\nopen Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer\nopen NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 40000\n'
def write(n,s): (out/(n+'.lean')).write_text(s+f'end {ns}\n')
def ar(x):return '#['+','.join(map(str,x))+']'
def tab(x):return '#[\n'+',\n'.join(map(ar,x))+'\n]'
def ccode(n):return 'none' if n==0 else f'some {2*(n-1)}'
def sig(v):return '['+','.join(ccode(i) for i in range(11) if v>>i&1)+']'
def chunks(name,R,Q,body,chunk):
 ss=[];parts=[]
 for i in range(0,R,chunk):
  k=min(chunk,R-i);n=f'{name}_chunk{i}';parts.append(n);ss.append(f'theorem {n} : ∀ (a : Fin {k}) (q : Fin {Q}), let i : Fin {R} := ⟨a.val+{i},by have := a.isLt; omega⟩; {body} := by decide +kernel\n#print axioms {n}\n')
 return ss,parts

def agg(name,R,Q,body,parts,chunk):
 s=f'theorem {name} : ∀ (i : Fin {R}) (q : Fin {Q}), {body} := by\n  intro i q\n  have hbound := i.isLt\n'
 for j,i in enumerate(range(0,R,chunk)):
  k=min(chunk,R-i);ind='  '+'  '*j
  if i+k<R:s+=f'{ind}by_cases hh{i} : i.val<{i+k}\n';ind+='  ';s+=ind[:-2]+'· '
  else:s+=ind
  s+=f'have hh : i.val-{i}<{k} := by omega\n{ind}have he : (⟨(i.val-{i})+{i},by omega⟩ : Fin {R})=i := Fin.ext (by change i.val-{i}+{i}=i.val; omega)\n{ind}simpa only [he] using ({parts[j]} ⟨i.val-{i},hh⟩ q)\n'
  if i+k<R:s+=ind[:-2]+'·\n'
 return s+f'#print axioms {name}\n'
V,F=[[0]*19],[tuple(1<<i for i in range(11))];data={};allmods=[]
for depth in (1,2):
 rawRows,T,Fraw=multpre(V,F);V,F,mp=multiMin(T,Fraw);prefix='c'+str(depth);K=1 if depth==1 else 25;R=len(T);M=len(V);E=rawRows.index(());ME=mp[E];O='centerObs0' if depth==1 else 'centerObs1';imp='CenterRowsAdapter' if depth==1 else 'Center1Exact';name=f'Center{depth}'
 assert (R,M)==((25,25) if depth==1 else (344,145));print(depth,R,M,'empty',E,ME)
 data[str(depth)]={'rawRows':rawRows,'rawTransitions':T,'rawFinal':Fraw,'minTransitions':V,'minFinal':F,'map':mp,'empty':E,'minEmpty':ME}
 rowtext=',\n'.join('['+','.join(f'({i},{j})' for i,j in r)+']' for r in rawRows);stext=',\n'.join('#['+','.join(map(sig,r))+']' for r in F)
 s=header([imp])+f'''def {prefix}RowsData : Array (List (Nat × Fin {K})) := #[\n{rowtext}\n]
def {prefix}RawTr : Array (Array Nat) := {tab(T)}
def {prefix}Tr : Array (Array Nat) := {tab(V)}
def {prefix}MapData : Array Nat := {ar(mp)}
def {prefix}Signatures : Array (Array (List (Option Nat))) := #[\n{stext}\n]
def {prefix}Rows (a : Fin {R}) := {prefix}RowsData[a.val]!
def {prefix}Raw : DFA {R} where
  positive := by decide
  step := arrStep (by decide) {prefix}RawTr {E}
  final _ _ := true
def {prefix}Min : DFA {M} where
  positive := by decide
  step := arrStep (by decide) {prefix}Tr {ME}
  final _ _ := true
def {prefix}Map : Fin {R} → Fin {M} := arrMap (by decide) {prefix}MapData
def {prefix}Signature (a : Fin {M}) (c : Option Nat) : List (Option Nat) :=
  if CenterValid c then {prefix}Signatures[a.val]![centerCode c]! else []
theorem {prefix}_raw_init : {prefix}Rows {prefix}Raw.start=[(0,{O}.start)] := by decide +kernel
theorem {prefix}_raw_empty : {prefix}Rows {E}=[] := by decide +kernel
theorem {prefix}_map_init : {prefix}Map {prefix}Raw.start={prefix}Min.start := by decide +kernel
theorem {prefix}_map_empty : {prefix}Map {E}=({ME}:Fin {M}) := by decide +kernel
#print axioms {prefix}_raw_init
#print axioms {prefix}_raw_empty
#print axioms {prefix}_map_init
#print axioms {prefix}_map_empty
'''
 dataMods=[name+'Data']
 if depth==2:
  rawBegin=s.index('def c2RowsData'); rawEnd=s.index('def c2Tr'); rawDefs=s.index('def c2Rows ('); rawDefsEnd=s.index('def c2Min'); rawLemma=s.index('theorem c2_raw_init'); rawLemmaEnd=s.index('theorem c2_map_init'); rawPrint=s.index('#print axioms c2_raw_init');rawPrintEnd=s.index('#print axioms c2_map_init')
  write(name+'RawData',s[:rawEnd]+s[rawDefs:rawDefsEnd]+s[rawLemma:rawLemmaEnd]+s[rawPrint:rawPrintEnd])
  s=header([name+'RawData'])+s[rawEnd:rawDefs]+s[rawDefsEnd:rawLemma]+s[rawLemmaEnd:rawPrint]+s[rawPrintEnd:]
  dataMods=[name+'RawData',name+'Data']
 write(name+'Data',s);mods=[];ag=''
 checks=[(prefix+'_raw_exact',19,f'{prefix}Rows ({prefix}Raw.step i q.val)=canonicalCenterMove {O} ({prefix}Rows i) q.val',8,3),(prefix+'_map_step',19,f'{prefix}Map ({prefix}Raw.step i q.val)={prefix}Min.step ({prefix}Map i) q.val',20,4),(prefix+'_final_exact',11,f'canonicalCenterFinish {O} ({prefix}Rows i) (slotCenter q.val)={prefix}Signature ({prefix}Map i) (slotCenter q.val)',8,3)]
 for nm,Q,body,ck,batch in checks:
  ss,parts=chunks(nm,R,Q,body,ck)
  for i in range(0,len(ss),batch):
   m=name+nm.split('_',1)[1].title().replace('_','')+'Checks'+str(i//batch+1);mods.append(m);write(m,header([name+'Data'])+''.join(ss[i:i+batch]))
  ag+=agg(nm,R,Q,body,parts,ck)
 s=header(mods)+ag+f'''def {prefix}Cert : CenterRows {O} {prefix}Raw where
  rows := {prefix}Rows
  initial := {prefix}_raw_init
  exact a q := by
    by_cases hq : q<19
    · exact {prefix}_raw_exact a ⟨q,hq⟩
    · change {prefix}Rows (arrStep (by decide : 0<{R}) {prefix}RawTr {E} a q)=canonicalCenterMove {O} ({prefix}Rows a) q
      simp only [arrStep,if_neg hq,{prefix}_raw_empty]
      have hn : ({prefix}Rows a).flatMap (fun b => rowMove {O} b q)=[] := by
        apply List.flatMap_eq_nil_iff.mpr; intro b hb; simp [rowMove,hq]
      rw [canonicalCenterMove,hn]; rfl

def {prefix}Quotient : SelectorQuotient {prefix}Raw {prefix}Min where
  map := {prefix}Map
  initial := {prefix}_map_init
  step a q := by
    by_cases hq : q<19
    · exact {prefix}_map_step a ⟨q,hq⟩
    · change {prefix}Map (arrStep (by decide : 0<{R}) {prefix}RawTr {E} a q)=arrStep (by decide : 0<{M}) {prefix}Tr {ME} ({prefix}Map a) q
      simp only [arrStep,if_neg hq,{prefix}_map_empty]
  final _ _ := rfl

theorem {prefix}_finish_all (a : Fin {R}) (c : Option Nat) :
    canonicalCenterFinish {O} ({prefix}Rows a) c={prefix}Signature ({prefix}Map a) c := by
  by_cases hc : CenterValid c
  · have H := {prefix}_final_exact a ⟨centerCode c,centerCode_lt c hc⟩
    simpa only [slot_code c hc] using H
  · unfold {prefix}Signature
    rw [if_neg hc]
    have hn : ({prefix}Rows a).flatMap (fun b => rowFinish {O} b c)=[] := by
      apply List.flatMap_eq_nil_iff.mpr; intro b hb; simp [rowFinish,hc]
    rw [canonicalCenterFinish,hn]; rfl

def centerObs{depth} : HeadObs (Fin {M}) := observedDFA {prefix}Min {prefix}Signature

theorem {prefix}_semantic (w : Word) (h : Option Nat) :
    h∈Heads centerObs{depth} w ↔ h∈Heads (preObs {O}) w := by
  have H := center_rows_finish {O} {prefix}Raw {prefix}Cert w h
  change h∈canonicalCenterFinish {O} ({prefix}Rows ({prefix}Raw.run {prefix}Raw.start w.pairs)) w.center ↔ _ at H
  rw [{prefix}_finish_all] at H
  have hmap : {prefix}Map ({prefix}Raw.run {prefix}Raw.start w.pairs)={prefix}Min.run {prefix}Min.start w.pairs := by
    change {prefix}Quotient.map ({prefix}Raw.run {prefix}Raw.start w.pairs)={prefix}Min.run {prefix}Min.start w.pairs
    rw [quotient_run {prefix}Raw {prefix}Min {prefix}Quotient,{prefix}Quotient.initial]
  rw [hmap] at H
  change h∈{prefix}Signature (obsRun (observedDFA {prefix}Min {prefix}Signature) {prefix}Min.start w.pairs) w.center ↔ _
  rw [observed_run]
  exact H

#print axioms {prefix}_finish_all
#print axioms {prefix}_semantic
'''
 if depth==1:s+='''
theorem c1_exact (w : Word) (h : Option Nat) :
    h∈Heads centerObs1 w ↔ ∃ v, Link w v ∧ v.center=h := by
  rw [c1_semantic]
  unfold Heads
  rw [pre_exact]
  change (∃ v, Link w v ∧ h∈Heads centerObs0 v) ↔ _
  simp only [center0_exact]
#print axioms c1_exact
'''
 else:s+='''
theorem c2_exact (w : Word) (h : Option Nat) :
    h∈Heads centerObs2 w ↔ ∃ v z, Link w v ∧ Link v z ∧ z.center=h := by
  rw [c2_semantic]
  unfold Heads
  rw [pre_exact]
  change (∃ v, Link w v ∧ h∈Heads centerObs1 v) ↔ _
  simp only [c1_exact]
  constructor
  · rintro ⟨v,hv,z,hz,he⟩
    exact ⟨v,z,hv,hz,he⟩
  · rintro ⟨v,z,hv,hz,he⟩
    exact ⟨v,hv,z,hz,he⟩

theorem c2_residual {xs ys : List Nat}
    (h : c2Min.run c2Min.start xs=c2Min.run c2Min.start ys) : HeadResidual centerObs2 xs ys := by
  intro tail c z
  change z∈c2Signature (obsRun (observedDFA c2Min c2Signature) c2Min.start (xs++tail)) c ↔
    z∈c2Signature (obsRun (observedDFA c2Min c2Signature) c2Min.start (ys++tail)) c
  rw [observed_run,observed_run,DFA.run_append,DFA.run_append,h]
#print axioms c2_exact
#print axioms c2_residual
'''
 write(name+'Exact',s);allmods += dataMods+mods+[name+'Exact'];(out/(name+'-modules.txt')).write_text('\n'.join(dataMods+mods+[name+'Exact'])+'\n')
(out/'center-tables-data.json').write_text(json.dumps(data,separators=(',',':'))+'\n');(out/'center-table-modules.txt').write_text('\n'.join(['CenterRowsAdapter']+allmods)+'\n');print('modules',len(allmods)+1)
