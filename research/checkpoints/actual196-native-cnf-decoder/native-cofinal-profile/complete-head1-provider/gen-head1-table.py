from pathlib import Path
import os,json,gzip,base64
from collections import deque,defaultdict
from functools import reduce
outdir=Path(__file__).resolve().parent;os.chdir(outdir.parent.parent)
exec(open('coarse.py').read().split('for rej,depth,tag')[0]);exec('def multpre'+open('all-head/diagnostic-head-family.py').read().split('def multpre')[1].split('z=augment')[0]);rawRows,rawT,rawF=r1,T1,F1;miniT,miniF,mp=U1,G1,p1;R=len(rawRows);M=len(miniT);empty=rawRows.index(());ME=mp[empty]
print('raw/min',R,M,'empty',empty,ME,'max raw rows',max(map(len,rawRows)));assert R==245 and M==29
D={'rows':rawRows,'rawTr':rawT,'rawFin':rawF,'miniTr':miniT,'miniFin':miniF,'map':mp,'empty':empty,'miniEmpty':ME};(outdir/'head1-table-data.json').write_text(json.dumps(D,separators=(',',':'))+'\n')
ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
def head(imp):return f'import {imp}\nnamespace {ns}\nopen Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer\nopen NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 40000\n'
def end():return f'end {ns}\n'
def ar(x):return '#['+','.join(map(str,x))+']'
def table(x):return '#[\n'+',\n'.join(map(ar,x))+'\n]'
def hcode(n):return 'none' if n==0 else f'some {n-1}'
def row(r):return '['+','.join(f'({i},{hcode(m)})' for i,m in r)+']'
def sig(v):return '['+','.join(hcode(i) for i in range(20) if v>>i&1)+']'
rawText=',\n'.join(map(row,rawRows)); sigText=',\n'.join('#['+','.join(map(sig,r))+']' for r in miniF)
s=head('Head1RowAdapter')+f'''def fullHeadRawRowsData : Array (List ConcreteHeadRow) := #[\n{rawText}\n]
def fullHeadRawTr : Array (Array Nat) := {table(rawT)}
def fullHeadTr : Array (Array Nat) := {table(miniT)}
def fullHeadMapData : Array Nat := {ar(mp)}
def fullHeadSignatures : Array (Array (List (Option Nat))) := #[\n{sigText}\n]
def fullHeadRawRows (a : Fin {R}) := fullHeadRawRowsData[a.val]!
def fullHeadRaw : DFA {R} where
  positive := by decide
  step := arrStep (by decide) fullHeadRawTr {empty}
  final _ _ := true
def fullHead29 : DFA {M} where
  positive := by decide
  step := arrStep (by decide) fullHeadTr {ME}
  final _ _ := true
def fullHeadMap : Fin {R} → Fin {M} := arrMap (by decide) fullHeadMapData
def fullHeadSignature (a : Fin {M}) (c : Option Nat) : List (Option Nat) :=
  if CenterValid c then fullHeadSignatures[a.val]![centerCode c]! else []
theorem full_raw_init : fullHeadRawRows fullHeadRaw.start=[(0,none)] := by decide +kernel
theorem full_raw_empty : fullHeadRawRows {empty}=[] := by decide +kernel
theorem full_map_init : fullHeadMap fullHeadRaw.start=fullHead29.start := by decide +kernel
theorem full_map_empty : fullHeadMap {empty}=({ME}:Fin {M}) := by decide +kernel
#print axioms full_raw_init
#print axioms full_raw_empty
#print axioms full_map_init
#print axioms full_map_empty
'''
(outdir/'Head1FullData.lean').write_text(s+end())
def chunk(name,R,Q,body,chunk=8):
 ss=[];parts=[]
 for i in range(0,R,chunk):
  k=min(chunk,R-i);n=f'{name}_chunk{i}';parts.append(n)
  ss.append(f'theorem {n} : ∀ (a : Fin {k}) (q : Fin {Q}), let i : Fin {R} := ⟨a.val+{i},by have := a.isLt; omega⟩; {body} := by decide +kernel\n#print axioms {n}\n')
 return ss,parts

def aggregate(name,R,Q,body,parts,chunk=8):
 s=f'theorem {name} : ∀ (i : Fin {R}) (q : Fin {Q}), {body} := by\n  intro i q\n  have hbound := i.isLt\n'
 for j,i in enumerate(range(0,R,chunk)):
  k=min(chunk,R-i);ind='  '+'  '*j
  if i+k<R:s+=f'{ind}by_cases hh{i} : i.val<{i+k}\n';ind+='  ';s+=ind[:-2]+'· '
  else:s+=ind
  s+=f'have hh : i.val-{i}<{k} := by omega\n{ind}have he : (⟨(i.val-{i})+{i},by omega⟩ : Fin {R})=i := Fin.ext (by change i.val-{i}+{i}=i.val; omega)\n{ind}simpa only [he] using ({parts[j]} ⟨i.val-{i},hh⟩ q)\n'
  if i+k<R:s+=ind[:-2]+'·\n'
 return s+f'#print axioms {name}\n'
mods=[];ag=''
for name,Q,body,ck,batch in [('full_raw_exact',19,'fullHeadRawRows (fullHeadRaw.step i q.val)=canonicalHeadMove (fullHeadRawRows i) q.val',8,4),('full_map_step',19,'fullHeadMap (fullHeadRaw.step i q.val)=fullHead29.step (fullHeadMap i) q.val',20,5),('full_final_exact',11,'canonicalHeadFinish (fullHeadRawRows i) (slotCenter q.val)=fullHeadSignature (fullHeadMap i) (slotCenter q.val)',12,4)]:
 ss,parts=chunk(name,R,Q,body,ck)
 for i in range(0,len(ss),batch):
  m=f'Head1{name.title().replace("_","")}Checks{i//batch+1}';mods.append(m);(outdir/(m+'.lean')).write_text(head('Head1FullData')+''.join(ss[i:i+batch])+end())
 ag+=aggregate(name,R,Q,body,parts,ck)
s=head(mods[0]).replace('import '+mods[0]+'\n',''.join('import '+m+'\n' for m in mods))+ag
s+=f'''def fullHeadCert : Head1Rows fullHeadRaw where
  rows := fullHeadRawRows
  initial := full_raw_init
  exact a q := by
    by_cases hq : q<19
    · exact full_raw_exact a ⟨q,hq⟩
    · change fullHeadRawRows (arrStep (by decide : 0<{R}) fullHeadRawTr {empty} a q)=canonicalHeadMove (fullHeadRawRows a) q
      simp only [arrStep,if_neg hq,full_raw_empty]
      have hn : (fullHeadRawRows a).flatMap (fun b => rowMove headObs b q)=[] := by
        apply List.flatMap_eq_nil_iff.mpr; intro b hb; simp [rowMove,hq]
      rw [canonicalHeadMove,hn]; rfl

def fullHeadQuotient : SelectorQuotient fullHeadRaw fullHead29 where
  map := fullHeadMap
  initial := full_map_init
  step a q := by
    by_cases hq : q<19
    · exact full_map_step a ⟨q,hq⟩
    · change fullHeadMap (arrStep (by decide : 0<{R}) fullHeadRawTr {empty} a q)=arrStep (by decide : 0<{M}) fullHeadTr {ME} (fullHeadMap a) q
      simp only [arrStep,if_neg hq,full_map_empty]
  final _ _ := rfl

theorem full_head_finish_all (a : Fin {R}) (c : Option Nat) :
    canonicalHeadFinish (fullHeadRawRows a) c=fullHeadSignature (fullHeadMap a) c := by
  by_cases hc : CenterValid c
  · have H := full_final_exact a ⟨centerCode c,centerCode_lt c hc⟩
    simpa only [slot_code c hc] using H
  · unfold fullHeadSignature
    rw [if_neg hc]
    have hn : (fullHeadRawRows a).flatMap (fun b => rowFinish headObs b c)=[] := by
      apply List.flatMap_eq_nil_iff.mpr; intro b hb; simp [rowFinish,hc]
    rw [canonicalHeadFinish,hn]; rfl

theorem full_head1_exact (w : Word) (h : Option Nat) :
    h∈fullHeadSignature (fullHead29.run fullHead29.start w.pairs) w.center ↔ h∈Heads obs1 w := by
  have H := head1_rows_finish fullHeadRaw fullHeadCert w h
  change h∈canonicalHeadFinish (fullHeadRawRows (fullHeadRaw.run fullHeadRaw.start w.pairs)) w.center ↔ h∈Heads obs1 w at H
  rw [full_head_finish_all] at H
  have hmap : fullHeadMap (fullHeadRaw.run fullHeadRaw.start w.pairs)=fullHead29.run fullHead29.start w.pairs := by
    change fullHeadQuotient.map (fullHeadRaw.run fullHeadRaw.start w.pairs)=fullHead29.run fullHead29.start w.pairs
    rw [quotient_run fullHeadRaw fullHead29 fullHeadQuotient,fullHeadQuotient.initial]
  rw [hmap] at H
  exact H

theorem full_head1_residual {{xs ys : List Nat}}
    (h : fullHead29.run fullHead29.start xs=fullHead29.run fullHead29.start ys) : HeadResidual obs1 xs ys := by
  intro tail c z
  rw [←full_head1_exact ⟨xs++tail,c⟩,←full_head1_exact ⟨ys++tail,c⟩]
  change z∈fullHeadSignature (fullHead29.run fullHead29.start (xs++tail)) c ↔ z∈fullHeadSignature (fullHead29.run fullHead29.start (ys++tail)) c
  rw [DFA.run_append,DFA.run_append,h]

theorem full_head1_nonempty (u v : Word) (hl : Link u v) :
    fullHeadSignature (fullHead29.run fullHead29.start u.pairs) u.center ≠ [] := by
  have h := (full_head1_exact u v.pairs.head?).2 ((first_head_exact u _).2 ⟨v,hl,rfl⟩)
  intro he
  rw [he] at h
  simp at h

#print axioms full_head_finish_all
#print axioms full_head1_exact
#print axioms full_head1_residual
#print axioms full_head1_nonempty
'''
(outdir/'Head1FullExact.lean').write_text(s+end());(outdir/'head1-table-modules.txt').write_text('\n'.join(['Head1FullData']+mods+['Head1FullExact'])+'\n');print('modules',len(mods)+2)
