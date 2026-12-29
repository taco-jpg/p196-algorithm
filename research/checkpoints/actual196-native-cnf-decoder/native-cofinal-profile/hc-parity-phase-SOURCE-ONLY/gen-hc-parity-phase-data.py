"""UNVERIFIED candidate provider source. Original checked old node IDs
retained. New arcs and indexed parity metadata require exact checking.
"""
from pathlib import Path
import json,hashlib
p=Path(__file__).resolve().parent
d=json.loads((p/'hc-parity-reuse-diagnostic.json').read_text())['graphs']
ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
def hdr(imports):
 return ''.join('import '+i+'\n'for i in imports)+f'''namespace {ns}
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
'''
end=f'end {ns}\n'
def bfmt(rows):
 return '[\n'+',\n'.join('['+','.join(rows[i:i+16])+']'for i in range(0,len(rows),16))+'\n]'
def unpackphase(k):v,p=k;return tuple(v),p
manifest={}
for tag,g in d.items():
 nold=1873 if tag=='H' else 2331
 target='fullProfile' if tag=='H' else 'center2Profile'
 outsize='(223*29)'if tag=='H' else '(223*145)'
 oldCert=f'hcGraph{tag}Cert';oldCount=f'HCGraph{tag}Count'
 prefix=f'HCPhase{tag}';lp=f'hcPhase{tag}'
 old={tuple(v):i for v,i in g['oldVertices']}
 edges={(tuple(v),tuple(w)):(q,o,oldref)for v,w,(q,o),oldref in g['edges']}
 nodes={v for e in edges for v in e}|{tuple(k[0])for k,_ in g['terminals']}
 new=sorted(nodes-old.keys());idx={**old,**{v:nold+i for i,v in enumerate(new)}}
 newedges=sorted(e for e,r in edges.items()if r[2] is None);neidx={e:i for i,e in enumerate(newedges)}
 def ref(v,w):
  e=v,w;oldref=edges[e][2]
  if oldref:
   j,i,k,q,o=oldref
   return f'.oldReach {i}' if k=='reach'else f'.oldPred {i}'
  return f'.newArc {neidx[e]}'
 def pt(k):v,r=k;return f'({idx[v]},{r})'
 rd={unpackphase(k):unpackphase(pr)if pr is not None else None for k,pr in g['reachParents']}
 dd={unpackphase(k):(unpackphase(pr)if pr is not None else None,tuple(an)if an is not None else None)for k,pr,an in g['denseParents']}
 def order(P,getparent):
  result=[];seen=set();active=set()
  def visit(k):
   if k in seen:return
   assert k not in active,'cycle'
   active.add(k);r=getparent(P[k])
   if r is not None:visit(r)
   active.remove(k);seen.add(k);result.append(k)
  for k in sorted(P):visit(k)
  return result
 rord=order(rd,lambda a:a);dord=order(dd,lambda a:a[0]);ri={k:i for i,k in enumerate(rord)};di={k:i for i,k in enumerate(dord)}
 assert len(new)==(56 if tag=='H' else 72)and len(newedges)==(810 if tag=='H' else 952)
 s=hdr(['HCParityPhaseCert'])
 s+=f'''abbrev {prefix}NewCount := {len(new)}
abbrev {prefix}ArcCount := {len(newedges)}
abbrev {prefix}NodeCount := {oldCount}+{prefix}NewCount
abbrev {prefix}ReachCount := {len(rord)}
abbrev {prefix}DenseCount := {len(dord)}
abbrev {prefix}Ref := ReuseArcRef {oldCount} {prefix}ArcCount
abbrev {prefix}ReachEntry := PhasePoint {prefix}NodeCount × (Fin {prefix}ReachCount × {prefix}Ref)
abbrev {prefix}DenseEntry := PhasePoint {prefix}NodeCount × (Fin {prefix}ReachCount × {prefix}Ref × {prefix}Ref) × (Fin {prefix}DenseCount × {prefix}Ref)
def {lp}NewNodeBlocks : List (List (MixedNode HCStates {outsize})) := '''+bfmt([f'({v[0]},{v[1]},{v[2]})'for v in new])+f'''
def {lp}NewArcBlocks : List (List (PhaseArc {prefix}NodeCount)) := '''+bfmt([f'⟨{idx[v]},{idx[w]},{edges[v,w][0]},{edges[v,w][1]}⟩'for v,w in newedges])+f'''
def {lp}NewNode (i : Fin {prefix}NewCount) := fastLookup 16 {lp}NewNodeBlocks i.val
def {lp}NewArc (i : Fin {prefix}ArcCount) := fastLookup 16 {lp}NewArcBlocks i.val
def {lp}Node := phaseNodeExtend {oldCert} {lp}NewNode
def {prefix}NewArcOK (i : Fin {prefix}ArcCount) : Prop :=
  MixedArc hcProfile {target} ({lp}Node ({lp}NewArc i).src) ({lp}Node ({lp}NewArc i).dst) ({lp}NewArc i).q ({lp}NewArc i).o
instance (i : Fin {prefix}ArcCount) : Decidable ({prefix}NewArcOK i) := by
  unfold {prefix}NewArcOK
  infer_instance
def {lp}Table (hnew : ∀ i, {prefix}NewArcOK i) :=
  phaseReuseTable {oldCert} {lp}NewNode {lp}NewArc hnew
'''
 (p/(prefix+'ArcData.lean')).write_text(s+end)
 manifests=[prefix+'ArcData.lean']
 # new arcs benchmark first32; final chunks separate later.
 arcTest=hdr([prefix+'ArcData'])+f'''theorem {lp}_arc_benchmark : ∀ (i : Fin 32), {prefix}NewArcOK ⟨i.val,by change i.val<{len(newedges)}; have := i.isLt; omega⟩ := by decide +kernel
#print axioms {lp}_arc_benchmark
'''
 (p/(prefix+'ArcBench.lean')).write_text(arcTest+end);manifests.append(prefix+'ArcBench.lean')
 # Reach/dense direct metadata records. Defaults for unused fields never checked.
 rrows=[]
 for k in rord:
  pa=rd[k]
  if pa is None:rrows.append(f'({pt(k)},(0,.oldReach 0))')
  else:rrows.append(f'({pt(k)},({ri[pa]},{ref(pa[0],k[0])}))')
 drows=[]
 for k in dord:
  pa,an=dd[k]
  if pa is None:
   v,r=k
   drows.append(f'({pt(k)},({ri[k]},{ref(v,an)},{ref(an,v)}),(0,.oldReach 0))')
  else:drows.append(f'({pt(k)},(0,.oldReach 0,.oldReach 0),({di[pa]},{ref(pa[0],k[0])}))')
 # metadata source-only chunks of 256 entries; literal source files manageable.
 for kind,rows,T in [('Reach',rrows,prefix+'ReachEntry'),('Dense',drows,prefix+'DenseEntry')]:
  names=[]
  for i in range(0,len(rows),256):
   j=i//256+1; name=prefix+kind+'Data'+str(j);names.append(name);manifests.append(name+'.lean')
   content=hdr([prefix+'ArcData'])+f'def {lp}{kind}Part{j} : List (List {T}) := '+bfmt(rows[i:i+256])+'\n'
   (p/(name+'.lean')).write_text(content+end)
  name=prefix+kind+'Data';manifests.append(name+'.lean')
  body=hdr(names)+f'def {lp}{kind}Blocks : List (List {T}) := '+' ++ '.join(f'{lp}{kind}Part{j}'for j in range(1,len(names)+1))+f'\ndef {lp}{kind}Entry (i : Fin {prefix}{kind}Count) := fastLookup 16 {lp}{kind}Blocks i.val\n'
  (p/(name+'.lean')).write_text(body+end)
 # Benchmark actual local path-arrow metadata with 12 selected nonanchor dense records.
 steps=[k for k in dord if dd[k][0] is not None]
 chosen=steps[len(steps)//2:len(steps)//2+12]
 vals=[]
 for k in chosen:
  pa,_=dd[k]; vals.append(f'({pt(pa)},{pt(k)},{ref(pa[0],k[0])},{di[pa]},{di[k]})')
 name=prefix+'MetaBench';manifests.append(name+'.lean')
 body=hdr([prefix+'ArcData'])+f'''
def {lp}MetaSamples : List (PhasePoint {prefix}NodeCount × PhasePoint {prefix}NodeCount × {prefix}Ref × Nat × Nat) := [
'''+',\n'.join(vals)+f'''
]
def {lp}MetaCheck (x : PhasePoint {prefix}NodeCount × PhasePoint {prefix}NodeCount × {prefix}Ref × Nat × Nat) : Prop :=
  x.2.2.2.1<x.2.2.2.2 ∧ phaseReuseValid {oldCert} x.2.2.1=true ∧
    (phaseReuseArc {oldCert} {lp}NewArc x.2.2.1).src=x.1.1 ∧
    (phaseReuseArc {oldCert} {lp}NewArc x.2.2.1).dst=x.2.1.1 ∧ x.2.1.2=gapFlip x.1.2
instance (x : PhasePoint {prefix}NodeCount × PhasePoint {prefix}NodeCount × {prefix}Ref × Nat × Nat) : Decidable ({lp}MetaCheck x) := by
  unfold {lp}MetaCheck
  infer_instance
theorem {lp}_meta_benchmark : ∀ x∈{lp}MetaSamples, {lp}MetaCheck x := by decide +kernel
#print axioms {lp}_meta_benchmark
'''
 (p/(name+'.lean')).write_text(body+end)
 manifest[tag]={'newNodes':len(new),'newArcs':len(newedges),'reachRecords':len(rord),'denseRecords':len(dord),'sources':{n:hashlib.sha256((p/n).read_bytes()).hexdigest()for n in manifests}}
 print(tag,manifest[tag]['newNodes'],manifest[tag]['newArcs'],manifest[tag]['reachRecords'],manifest[tag]['denseRecords'],'source files',len(manifests))
(p/'hc-parity-phase-source-manifest.json').write_text(json.dumps({'status':'SOURCE_ONLY_UNVERIFIED','candidate':manifest},indent=2)+'\n')
