"""Source-only raw phase-record gate shards and exact aggregators."""
from pathlib import Path
import json,hashlib
p=Path(__file__).resolve().parent;ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
def hdr(ms):return ''.join('import '+m+'\n'for m in ms)+f'''namespace {ns}
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
'''
end=f'end {ns}\n';records={};manifest={}
def write(name,body):
 f=p/(name+'.lean');f.write_text(body+end);manifest[f.name]=hashlib.sha256(f.read_bytes()).hexdigest()
for tag,narc,nreach,ndense in [('H',810,411,3605),('C',952,329,4284)]:
 prefix=f'HCPhase{tag}';lp=f'hcPhase{tag}'
 for kind,n in [('Reach',nreach),('Dense',ndense)]:
  ms=[];names=[]
  for start in range(0,n,128):
   width=min(128,n-start);j=start//128+1;name=prefix+kind+'Check'+str(j);theorem=lp+'_'+kind.lower()+'_check'+str(j);names.append(theorem);ms.append(name)
   write(name,hdr([prefix+'MetaAssembly'])+f'''theorem {theorem} : ∀ i : Fin {width}, {prefix}Raw{kind}OK ⟨i.val+{start},by change i.val+{start}<{n}; have := i.isLt; omega⟩ := by decide +kernel
#print axioms {theorem}
''')
   records[name]={'start':start,'width':width,'endpoints':[theorem]}
  name=prefix+kind+'All';theorem=lp+'_'+kind.lower()+'_all';body=hdr(ms)+f'theorem {theorem} : ∀ i : Fin {prefix}{kind}Count, {prefix}Raw{kind}OK i := by\n  intro i\n  have hi : i.val<{n} := i.isLt\n'
  for j,start in enumerate(range(0,n,128)):
   width=min(128,n-start);indent='  '+'  '*j
   if start+width<n:
    body+=indent+f'by_cases h{j} : i.val<{start+width}\n'+indent+'· '
   else:body+=indent
   body+=f'have h := {names[j]} ⟨i.val-{start},by omega⟩\n'+indent+('  'if start+width<n else '')+f'have he : (⟨i.val-{start}+{start},by omega⟩ : Fin {prefix}{kind}Count)=i := Fin.ext (by dsimp; omega)\n'+indent+('  'if start+width<n else '')+'rwa [he] at h\n'
   if start+width<n:body+=indent+'·\n'
  body+=f'#print axioms {theorem}\n';write(name,body);records[name]={'endpoints':[theorem]}
 # original arc exact aggregator
 ms=[prefix+'ArcBench']+[prefix+'ArcCheck'+str(i)for i in range(1,(narc-32+63)//64+1)]
 name=prefix+'ArcAll';theorem=lp+'_arc_all';body=hdr(ms)+f'theorem {theorem} : ∀ i : Fin {prefix}ArcCount, {prefix}NewArcOK i := by\n  intro i\n  have hi : i.val<{narc} := i.isLt\n'
 ranges=[(0,32,lp+'_arc_benchmark')]+[(start,min(64,narc-start),lp+'_arc_check'+str(j))for j,start in enumerate(range(32,narc,64),1)]
 # use exact theorem names introspected
 import re
 ranges=[(a,b,re.search(r'theorem (\w+)',(p/(m+'.lean')).read_text()).group(1))for (a,b,_),m in zip(ranges,ms)]
 for j,(start,width,th)in enumerate(ranges):
  indent='  '+'  '*j
  if start+width<narc:body+=indent+f'by_cases h{j} : i.val<{start+width}\n'+indent+'· '
  else:body+=indent
  body+=f'have h := {th} ⟨i.val-{start},by omega⟩\n'+indent+('  'if start+width<narc else '')+f'have he : (⟨i.val-{start}+{start},by omega⟩ : Fin {prefix}ArcCount)=i := Fin.ext (by dsimp; omega)\n'+indent+('  'if start+width<narc else '')+'rwa [he] at h\n'
  if start+width<narc:body+=indent+'·\n'
 body+=f'#print axioms {theorem}\n';write(name,body);records[name]={'endpoints':[theorem]}
(p/'hc-phase-meta-gates-source-manifest.json').write_text(json.dumps({'status':'SOURCE_ONLY_UNVERIFIED','sources':manifest,'records':records},indent=2)+'\n')
print('source-only gate modules',len(records))
