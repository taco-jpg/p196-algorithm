"""Source-only future C support <=16 disjoint checks after C35 replay resource failure."""
from pathlib import Path
import json,re,hashlib
ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
hdr=lambda ms:''.join('import '+m+'\n'for m in ms)+f'namespace {ns}\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 40000\nset_option maxHeartbeats 9000000\n'
end=f'end {ns}\n';p=Path('hc-parity-support-gates-source-manifest.json');M=json.loads(p.read_text())
def write(n,s,t):
 f=Path(n+'.lean');f.write_text(s);M['sources'][f.name]=hashlib.sha256(f.read_bytes()).hexdigest();M['records'][n]={'endpoints':[t]}
ranges=[]
for j in range(1,38):
 if j==30:
  ranges.append((1856,64,'HCParitySupportC64Bench','hcParitySupportC64_bench'));continue
 m=f'HCParitySupportCCheck{j}';t=f'hcParitysupportcCheck{j}';s=Path(m+'.lean').read_text()
 match=re.search(r'∀ \(i:Fin (\d+)\) \(r:Fin 2\), HCParitySupportCGate ⟨i.val\+(\d+),',s);assert match,m
 w,a=map(int,match.groups())
 if j<=34:ranges.append((a,w,m,t));continue
 for k,start in enumerate(range(a,a+w,16),1):
  n=m+'S'+str(k);th=t+'S'+str(k);wid=min(16,a+w-start)
  write(n,hdr(['HCParitySupportSelection'])+f'theorem {th} : ∀ (i : Fin {wid}) (r : Fin 2), HCParitySupportCGate ⟨i.val+{start},by change i.val+{start}<2331; have := i.isLt; omega⟩ r := by decide +kernel\n#print axioms {th}\n'+end,th)
  ranges.append((start,wid,n,th))
assert sum(w for _,w,_,_ in ranges)==2331
assert all(a[0]+a[1]==b[0]for a,b in zip(ranges,ranges[1:]))
groups=[]
for k in range(0,len(ranges),8):
 rs=ranges[k:k+8];base=rs[0][0];total=sum(w for _,w,_,_ in rs);n=f'HCParitySupportCGroup{k//8+1}';th=f'hcParitysupportcGroup{k//8+1}'
 body=hdr([m for _,_,m,_ in rs])+f'''theorem {th} : ∀ (i : Fin {total}) (r : Fin 2),
    HCParitySupportCGate ⟨i.val+{base},by change i.val+{base}<2331; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
'''
 for j,(start,w,m,t)in enumerate(rs):
  off=start-base;ind='  '+'  '*j
  if off+w<total:body+=ind+f'by_cases h{j} : i.val<{off+w}\n'+ind+'· '
  else:body+=ind
  body+=f'have ht := {t} ⟨i.val-{off},by omega⟩ r\n'+ind+('  'if off+w<total else '')+f'have he : (⟨i.val-{off}+{start},by change i.val-{off}+{start}<2331; omega⟩ : Fin HCGraphCCount)=⟨i.val+{base},by change i.val+{base}<2331; omega⟩ := Fin.ext (by dsimp <;> omega)\n'+ind+('  'if off+w<total else '')+'rwa [he] at ht\n'
  if off+w<total:body+=ind+'·\n'
 body+=f'#print axioms {th}\n'+end;write(n,body,th);groups.append((base,total,n,th))
n='HCParitySupportCAll';th='hcParitysupportcAll';body=hdr([m for _,_,m,_ in groups])+f'''theorem {th} : ∀ i : Fin HCGraphCCount, ∀ r : Fin 2, HCParitySupportCGate i r := by
  intro i r
  have hi : i.val<2331 := i.isLt
'''
for j,(start,w,m,t)in enumerate(groups):
 ind='  '+'  '*j
 if start+w<2331:body+=ind+f'by_cases h{j} : i.val<{start+w}\n'+ind+'· '
 else:body+=ind
 body+=f'have ht := {t} ⟨i.val-{start},by omega⟩ r\n'+ind+('  'if start+w<2331 else '')+f'have he : (⟨i.val-{start}+{start},by change i.val-{start}+{start}<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)\n'+ind+('  'if start+w<2331 else '')+'rwa [he] at ht\n'
 if start+w<2331:body+=ind+'·\n'
body+=f'#print axioms {th}\n'+end;write(n,body,th)
p.write_text(json.dumps(M,indent=2)+'\n')
Path('hc-c16-support-plan.json').write_text(json.dumps({'ranges':[{'start':s,'width':w,'module':n,'endpoint':t}for s,w,n,t in ranges],'groups':[{'start':s,'width':w,'module':n,'endpoint':t}for s,w,n,t in groups]},indent=2)+'\n')
print('complete C partition',len(ranges),'groups',len(groups),'nodes',sum(w for _,w,_,_ in ranges))
