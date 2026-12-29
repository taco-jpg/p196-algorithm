"""Source-only candidate support allocation. Exact Lean gates still required."""
from pathlib import Path
import json,collections,hashlib,re
p=Path(__file__).resolve().parent
d=json.loads((p/'hc-parity-reuse-diagnostic.json').read_text())['graphs']
pr=json.loads((p/'combined-hc-rank-data.json').read_text())
ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
def hdr(mods):
 return ''.join('import '+m+'\n' for m in mods)+f'''namespace {ns}
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
'''
end=f'end {ns}\n'
def bfmt(rows):return '[\n'+',\n'.join('['+','.join(rows[i:i+16])+']'for i in range(0,len(rows),16))+'\n]'
def phase(k):return tuple(k[0]),k[1]
def order(g):
 P={phase(k):phase(pr)if pr is not None else None for k,pr,_ in g['denseParents']}
 result=[];seen=set();active=set()
 def visit(k):
  if k in seen:return
  assert k not in active;active.add(k)
  if P[k] is not None:visit(P[k])
  active.remove(k);seen.add(k);result.append(k)
 for k in sorted(P):visit(k)
 return {k:i for i,k in enumerate(result)}
owners={}
for tag in ('H','C'):
 g=pr['graph'+tag]
 for i,((row,a,b),mask)in enumerate(zip(g['nodes'],g['nodeMasks'])):
  for z in range(11):
   if mask>>z&1:
    assert (a,z)not in owners;owners[a,z]=tag,i
support={tag:collections.defaultdict(lambda:[0,0,[]])for tag in d}
repl=[];allcell=set()
for tag,g in d.items():
 di=order(g);old={tuple(v):i for v,i in g['oldVertices']}
 for k,rs in g['terminals']:
  v,r=phase(k);dense=di[v,r]
  for z,e,w,safe,oldmask in rs:
   a=v[1];key=a,z,r;assert key not in allcell;allcell.add(key)
   ot,oi=owners[a,z];S=support[ot][oi,r]
   if safe:
    assert ot==tag and oi==old[v] and oldmask
    if S[0]:assert S[1]==dense
    S[0]|=1<<z;S[1]=dense
   else:
    S[2].append(len(repl));repl.append((tag,dense,a,z,r,e,w))
assert len(repl)==153 and len(allcell)==28471
# Scalar custody validation: every missing old bit is parity-ineligible (all slots).
pruned=(p/'HCParityPruneData.lean').read_text()
compact=set(tuple(map(int,x))for x in re.findall(r'\((\d+),(\d+)\)',pruned.split('def compactParityForbidden')[1].split('def centerParityExtraForbidden')[0]))
extra=set(tuple(map(int,x))for x in re.findall(r'\((\d+),(\d+),(\d+)\)',pruned.split('def centerParityExtraForbidden')[1].split(']')[0]))
omitted=0
for (a,z),owner in owners.items():
 for r in (0,1):
  if (a,z,r)not in allcell:
   c,h,c2=a//(29*145),a//145%29,a%145
   assert (c,r)in compact or (c,c2,r)in extra,(a,z,r)
   omitted+=1
assert omitted==373
print('omitted old bits',omitted,'all in explicit prior parity-prune cells')
manifest={}
def write(n,s):
 (p/(n+'.lean')).write_text(s+end);manifest[n+'.lean']=hashlib.sha256((p/(n+'.lean')).read_bytes()).hexdigest()
n='HCParitySupportReplacementData'
rr=[]
for tag,di,a,z,r,e,w in repl:
 rr.append(f'⟨.{tag.lower()} {di},{a},{z},{r},⟨'+('none'if e is None else f'some {e}')+f',{w}⟩⟩')
write(n,hdr(['HCPhaseHMetaAssembly','HCPhaseCMetaAssembly','HCParityMaskConsumer'])+'''
inductive HCParityDenseRef where
  | h : Fin HCPhaseHDenseCount → HCParityDenseRef
  | c : Fin HCPhaseCDenseCount → HCParityDenseRef
structure HCParityReplacement where
  ref : HCParityDenseRef
  src : Fin HCStates
  slot : Fin 11
  parity : Fin 2
  terminal : FinishRow
instance : Inhabited HCParityReplacement := ⟨⟨.h 0,0,0,0,⟨none,0⟩⟩⟩
def hcParityReplacementBlocks : List (List HCParityReplacement) := '''+bfmt(rr)+'''
def hcParityReplacement (i : Fin 153) := fastLookup 16 hcParityReplacementBlocks i.val
''')
for tag in ('H','C'):
 cnt=len(pr['graph'+tag]['nodes']);rows=[]
 for i in range(cnt):
  for r in (0,1):
   m,j,rs=support[tag][i,r]
   rows.append(f'({m},{j},['+','.join(map(str,rs))+'])')
 # avoid embedding many data literals in one proof module
 typ=f'HCParitySupport{tag}Entry';partnames=[]
 for i in range(0,len(rows),512):
  n=f'HCParitySupport{tag}Data{1+i//512}';partnames.append(n)
  body=hdr(['HCParitySupportReplacementData'])
  if i==0:body+=f'abbrev {typ} := Nat × Fin HCPhase{tag}DenseCount × List (Fin 153)\n'
  else:body=hdr([partnames[0]])
  body+=f'def hcParitySupport{tag}Part{1+i//512} : List (List {typ}) := '+bfmt(rows[i:i+512])+'\n'
  write(n,body)
 n=f'HCParitySupport{tag}Data'
 write(n,hdr(partnames)+f'def hcParitySupport{tag}Blocks : List (List {typ}) := '+' ++ '.join(f'hcParitySupport{tag}Part{j}'for j in range(1,len(partnames)+1))+f'\ndef hcParitySupport{tag}Data (i : Fin HCGraph{tag}Count) (r : Fin 2) := fastLookup 16 hcParitySupport{tag}Blocks (2*i.val+r.val)\n')
 print(tag,'owners',cnt,'phase cells',sum(bool(v[0]or v[2])for v in support[tag].values()),'old bits',sum(v[0].bit_count()for v in support[tag].values()),'replacement bits',sum(len(v[2])for v in support[tag].values()))
(p/'hc-parity-support-source-manifest.json').write_text(json.dumps({'status':'SOURCE_ONLY_UNVERIFIED','sourceSHA256':manifest},indent=2)+'\n')
