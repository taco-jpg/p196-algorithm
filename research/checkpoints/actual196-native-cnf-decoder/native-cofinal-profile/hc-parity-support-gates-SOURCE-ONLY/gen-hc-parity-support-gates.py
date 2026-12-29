"""SOURCE ONLY compact gate shards. Exact all-gates proof required."""
from pathlib import Path
import json,hashlib,re,sys
p=Path(__file__).resolve().parent;ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
size=int(sys.argv[1])
def hdr(ms):return ''.join('import '+m+'\n'for m in ms)+f'''namespace {ns}
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
'''
end=f'end {ns}\n';manifest={};records={}
def write(n,s,th=()):
 f=p/(n+'.lean');f.write_text(s+end);manifest[f.name]=hashlib.sha256(f.read_bytes()).hexdigest();records[n]={'endpoints':list(th)}
def retain(n,th):
 f=p/(n+'.lean');manifest[f.name]=hashlib.sha256(f.read_bytes()).hexdigest();records[n]={'endpoints':[th]}
# quiet Boolean all, exact bridge. Avoid raw nested Decidable QuietH.
names=[];ths=[]
for i in range(1,11):
 n=f'HCParityQuietFastCheck{i}';th=f'hcParityQuietFastCheck{i}';names.append(n);ths.append(th);retain(n,th)
n='HCParityQuietAll';th='hcParityQuietAll'
body=hdr(names)+f'''theorem {th} : ∀ x∈hcQuietHPrefixes, QuietH x := by
  intro x hx
  unfold hcQuietHPrefixes at hx
  simp only [List.mem_append] at hx
  rcases hx with '''+'|'.join(['h']*len(names))+'\n'
for a in ths:body+=f'  · exact hc_quiet_fast_sound x (List.all_eq_true.mp {a} x h)\n'
body+=f'#print axioms {th}\n';write(n,body,[th])
# Check only actual 250 risk pairs, 16 per list shard (may lower if needed).
names=[];ths=[]
for i in range(1,17):
 n=f'HCParityRiskCheck{i}';th=f'hcParityRiskCheck{i}';names.append(n);ths.append(th)
 write(n,hdr(['HCParitySupportSelection'])+f'theorem {th} : ∀ x∈hcRiskHPart{i}, HCParityHCompatGate x.1 x.2 := by decide +kernel\n#print axioms {th}\n',[th])
n='HCParityRiskAll';th='hcParityRiskAll'
body=hdr(names)+f'''theorem {th} : ∀ x∈hcRiskHPairs, HCParityHCompatGate x.1 x.2 := by
  intro x hx
  unfold hcRiskHPairs at hx
  simp only [List.mem_append] at hx
  rcases hx with '''+'|'.join(['h']*len(names))+'\n'
for a in ths:body+=f'  · exact {a} x h\n'
body+=f'#print axioms {th}\n';write(n,body,[th])
def intervals(a,b,step):return [(i,min(step,b-i))for i in range(a,b,step)]
for tag,n,prop,kind in [('H',1873,'HCParityHJointGate','SupportH'),('C',2331,'HCParitySupportCGate','SupportC'),('R',153,'HCParityReplacementGate','Replacement')]:
 # Include already checked exact aligned 64-node benchmark instead of duplicate when available.
 if tag=='R':ranges=intervals(0,n,16)
 elif size==64:
  lo=1568 if tag=='H'else 1856
  ranges=intervals(0,lo,size)+[(lo,64)]+intervals(lo+64,n,size)
 else:ranges=intervals(0,n,size)
 ms=[];ths=[]
 for j,(start,width)in enumerate(ranges,1):
  if tag!='R' and size==64 and start==(1568 if tag=='H'else 1856):
   name=f'HCParitySupport{tag}64Bench';th=f'hcParitySupport{tag}64_bench';retain(name,th)
  else:
   name=f'HCParity{kind}Check{j}';th=f'hcParity{kind.lower()}Check{j}'
   if tag=='R':st=f'∀ i:Fin {width}, {prop} ⟨i.val+{start},by have := i.isLt; omega⟩'
   else:st=f'∀ (i:Fin {width}) (r:Fin 2), {prop} ⟨i.val+{start},by change i.val+{start}<{n}; have := i.isLt; omega⟩ r'
   write(name,hdr(['HCParitySupportSelection'])+f'theorem {th} : {st} := by decide +kernel\n#print axioms {th}\n',[th])
  ms.append(name);ths.append(th)
 name=f'HCParity{kind}All';theorem=f'hcParity{kind.lower()}All';ft='153'if tag=='R'else f'HCGraph{tag}Count'
 body=hdr(ms)+f'theorem {theorem} : ∀ i : Fin {ft}, '+(f'{prop} i'if tag=='R'else f'∀ r:Fin 2, {prop} i r')+' := by\n  intro i'+(''if tag=='R'else' r')+f'\n  have hi : i.val<{n} := i.isLt\n'
 for j,(start,width)in enumerate(ranges):
  indent='  '+'  '*j
  if start+width<n:body+=indent+f'by_cases h{j} : i.val<{start+width}\n'+indent+'· '
  else:body+=indent
  body+=f'have h := {ths[j]} ⟨i.val-{start},by omega⟩'+(''if tag=='R'else' r')+'\n'+indent+('  'if start+width<n else '')+f'have he : (⟨i.val-{start}+{start},by omega⟩ : Fin {ft})=i := Fin.ext (by dsimp <;> omega)\n'+indent+('  'if start+width<n else '')+'rwa [he] at h\n'
  if start+width<n:body+=indent+'·\n'
 body+=f'#print axioms {theorem}\n';write(name,body,[theorem])
(p/'hc-parity-support-gates-source-manifest.json').write_text(json.dumps({'status':'SOURCE_ONLY_UNVERIFIED','sources':manifest,'records':records},indent=2)+'\n')
print('source-only',len(manifest),'modules; partition size',size)
