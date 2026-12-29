"""Source-only smaller remaining H support checks after isolated 64 replay resource failure.
Previously successful gates 1..10, 25(32), and aligned benchmark remain untouched.
"""
from pathlib import Path
import re,json,hashlib
ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
hdr=lambda ms:''.join('import '+m+'\n'for m in ms)+f'namespace {ns}\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 40000\nset_option maxHeartbeats 9000000\n'
end=f'end {ns}\n'
p=Path('hc-parity-support-gates-source-manifest.json');d=json.loads(p.read_text())
def write(n,s,th):
 f=Path(n+'.lean');f.write_text(s);d['sources'][f.name]=hashlib.sha256(f.read_bytes()).hexdigest();d['records'][n]={'endpoints':[th]}
ranges=[]
for j in range(1,31):
 if j==26:
  ranges.append((1568,64,'HCParitySupportH64Bench','hcParitySupportH64_bench'));continue
 m=f'HCParitySupportHCheck{j}';th=f'hcParitysupporthCheck{j}';s=Path(m+'.lean').read_text()
 if j<=10:
  ranges.append((64*(j-1),64,m,th));continue
 match=re.search(r'∀ \(i:Fin (\d+)\) \(r:Fin 2\), HCParityHJointGate ⟨i.val\+(\d+),',s);assert match,m
 wid,start=map(int,match.groups())
 if wid<=32:ranges.append((start,wid,m,th));continue
 for tag,off,w in [('A',start,32),('B',start+32,wid-32)]:
  n=m+tag;t=th+tag
  write(n,hdr(['HCParitySupportSelection'])+f'theorem {t} : ∀ (i : Fin {w}) (r : Fin 2), HCParityHJointGate ⟨i.val+{off},by change i.val+{off}<1873; have := i.isLt; omega⟩ r := by decide +kernel\n#print axioms {t}\n'+end,t)
  ranges.append((off,w,n,t))
assert sum(w for s,w,n,t in ranges)==1873
assert all(a[0]+a[1]==b[0]for a,b in zip(ranges,ranges[1:])),ranges
m='HCParitySupportHAll';th='hcParitysupporthAll';body=hdr([n for _,_,n,_ in ranges])+f'theorem {th} : ∀ i : Fin HCGraphHCount, ∀ r : Fin 2, HCParityHJointGate i r := by\n  intro i r\n  have hi : i.val<1873 := i.isLt\n'
for j,(start,w,n,t)in enumerate(ranges):
 ind='  '+'  '*j
 if start+w<1873:body+=ind+f'by_cases h{j} : i.val<{start+w}\n'+ind+'· '
 else:body+=ind
 body+=f'have ht := {t} ⟨i.val-{start},by omega⟩ r\n'+ind+('  'if start+w<1873 else '')+f'have he : (⟨i.val-{start}+{start},by change i.val-{start}+{start}<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)\n'+ind+('  'if start+w<1873 else '')+'rwa [he] at ht\n'
 if start+w<1873:body+=ind+'·\n'
body+=f'#print axioms {th}\n'+end;write(m,body,th)
p.write_text(json.dumps(d,indent=2)+'\n')
Path('hc-h32-support-plan.json').write_text(json.dumps([{'start':s,'width':w,'module':n,'endpoint':t}for s,w,n,t in ranges],indent=2)+'\n')
print('H coverage exact partition',len(ranges),sum(w for _,w,_,_ in ranges),'new 32 splits',sum(n.endswith(('A','B'))for _,_,n,_ in ranges))
