"""Source-only future H support indexed <=16 checks, preserving already checked H17 and H18A1.
Direct index code is only a proposed witness, original Lean equality and membership soundness checked.
"""
from pathlib import Path
import json,re,hashlib
ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
hdr=lambda ms:''.join('import '+m+'\n'for m in ms)+f'namespace {ns}\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 40000\nset_option maxHeartbeats 9000000\n'
end=f'end {ns}\n'
d=json.load(open('hc-parity-reuse-diagnostic.json'))['graphs']['H']
quiet=list(map(int,re.findall(r'\d+',','.join(re.findall(r'\:= \[([^\]]+)\]',Path('HCParityQuietCompat.lean').read_text().split('def hcQuietHPrefixes')[0])))))
risk=[tuple(map(int,a))for a in re.findall(r'\((\d+),(\d+)\)',Path('HCParitySupportSelection.lean').read_text().split('def hcRiskHPairs')[0])]
assert len(quiet)==152 and len(risk)==250
old={tuple(v):i for v,i in d['oldVertices']};qidx={v:j for j,v in enumerate(quiet)};ridx={v:j for j,v in enumerate(risk)};code={}
for (v,r),rs in d['terminals']:
 if any(safe for z,e,w,safe,om in rs):
  i=old[tuple(v)];code[i,r]=1+qidx[v[2]] if v[2]in qidx else 153+ridx[i,r]
p=Path('hc-parity-support-gates-source-manifest.json');M=json.loads(p.read_text())
def write(n,s,ths):
 f=Path(n+'.lean');f.write_text(s);M['sources'][f.name]=hashlib.sha256(f.read_bytes()).hexdigest();M['records'][n]={'endpoints':ths}
def retain(n,ths):M['sources'][n+'.lean']=hashlib.sha256(Path(n+'.lean').read_bytes()).hexdigest();M['records'][n]={'endpoints':ths}
retain('HCParitySupportHCheck18A1',['hcIndexedH18A1_check','hcParitysupporthCheck18A1'])
ranges=[]
for R in json.load(open('hc-h32-support-plan.json')):
 start,w,m,t=R['start'],R['width'],R['module'],R['endpoint']
 if start<1088 or m=='HCParitySupportH64Bench':
  ranges.append((start,w,m,t));continue
 chunks=[(start,8),(start+8,8),(start+16,16)]if start==1088 else [(i,min(16,start+w-i))for i in range(start,start+w,16)]
 for j,(a,n)in enumerate(chunks,1):
  name=m+str(j);th=t+str(j)
  if a==1088:
   assert name=='HCParitySupportHCheck18A1'and th=='hcParitysupporthCheck18A1'
   ranges.append((a,n,name,th));continue
  lab=f'hcIndexedH{a}';vals=[code.get((i,r),0)for i in range(a,a+n)for r in (0,1)]
  body=hdr(['HCParitySupportIndexedSelector'])+f'''def {lab}Codes : List Nat := [{','.join(map(str,vals))}]
def {lab}Code (i : Fin {n}) (r : Fin 2) : Nat := {lab}Codes[2*i.val+r.val]!
theorem {lab}_check : ∀ (i : Fin {n}) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+{a},by change i.val+{a}<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+{a},by change i.val+{a}<1873; have := i.isLt; omega⟩ r ({lab}Code i r) := by decide +kernel
theorem {th} : ∀ (i : Fin {n}) (r : Fin 2),
    HCParityHJointGate ⟨i.val+{a},by change i.val+{a}<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨({lab}_check i r).1,hc_H_indexed_select_sound _ _ _ ({lab}_check i r).2⟩
#print axioms {lab}_check
#print axioms {th}
'''+end
  write(name,body,[lab+'_check',th]);ranges.append((a,n,name,th))
assert sum(w for _,w,_,_ in ranges)==1873
assert all(a[0]+a[1]==b[0]for a,b in zip(ranges,ranges[1:]))
# Two-tier aggregate with groups of at most8 existing gate modules.
groups=[]
for k in range(0,len(ranges),8):
 rs=ranges[k:k+8];base=rs[0][0];total=sum(w for _,w,_,_ in rs);n=f'HCParitySupportHIndexedGroup{k//8+1}';th=f'hcParitysupporthIndexedGroup{k//8+1}'
 body=hdr([m for _,_,m,_ in rs])+f'''theorem {th} : ∀ (i : Fin {total}) (r : Fin 2),
    HCParityHJointGate ⟨i.val+{base},by change i.val+{base}<1873; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
'''
 for j,(start,w,m,t)in enumerate(rs):
  off=start-base;ind='  '+'  '*j
  if off+w<total:body+=ind+f'by_cases h{j} : i.val<{off+w}\n'+ind+'· '
  else:body+=ind
  body+=f'have ht := {t} ⟨i.val-{off},by omega⟩ r\n'+ind+('  'if off+w<total else '')+f'have he : (⟨i.val-{off}+{start},by change i.val-{off}+{start}<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+{base},by change i.val+{base}<1873; omega⟩ := Fin.ext (by dsimp <;> omega)\n'+ind+('  'if off+w<total else '')+'rwa [he] at ht\n'
  if off+w<total:body+=ind+'·\n'
 body+=f'#print axioms {th}\n'+end;write(n,body,[th]);groups.append((base,total,n,th))
n='HCParitySupportHAll';th='hcParitysupporthAll';body=hdr([m for _,_,m,_ in groups])+f'''theorem {th} : ∀ i : Fin HCGraphHCount, ∀ r : Fin 2, HCParityHJointGate i r := by
  intro i r
  have hi : i.val<1873 := i.isLt
'''
for j,(start,w,m,t)in enumerate(groups):
 ind='  '+'  '*j
 if start+w<1873:body+=ind+f'by_cases h{j} : i.val<{start+w}\n'+ind+'· '
 else:body+=ind
 body+=f'have ht := {t} ⟨i.val-{start},by omega⟩ r\n'+ind+('  'if start+w<1873 else '')+f'have he : (⟨i.val-{start}+{start},by change i.val-{start}+{start}<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)\n'+ind+('  'if start+w<1873 else '')+'rwa [he] at ht\n'
 if start+w<1873:body+=ind+'·\n'
body+=f'#print axioms {th}\n'+end;write(n,body,[th])
p.write_text(json.dumps(M,indent=2)+'\n')
Path('hc-h16-indexed-support-plan.json').write_text(json.dumps({'ranges':[{'start':s,'width':w,'module':n,'endpoint':t}for s,w,n,t in ranges],'groups':[{'start':s,'width':w,'module':n,'endpoint':t}for s,w,n,t in groups]},indent=2)+'\n')
print('complete disjoint H range partition',len(ranges),'groups',len(groups),'nodes',sum(w for _,w,_,_ in ranges))
