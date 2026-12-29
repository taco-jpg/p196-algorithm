"""Small exact compressed dual group rank values and scalar source-node lists.
Rank values are data, validated by later exact node-mask gates. Reuse prior
head1/center2 profile indexing; all selected nodes stored by source prefix.
"""
from pathlib import Path
import json
p=Path(__file__).resolve().parent;D=json.loads((p/'combined-hc-rank-data.json').read_text());ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
def header(ims):return ''.join('import '+m+'\n' for m in ims)+f'namespace {ns}\nopen Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer\nopen NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 6000000\nset_option maxRecDepth 40000\n'
def write(n,s):(p/(n+'.lean')).write_text(s+f'end {ns}\n')
def ar(x):return '#['+','.join(map(str,x))+']'
def block(x,fmt,pad,B=16):
 a=list(x)
 while len(a)%B:a.append(pad)
 return '[\n'+',\n'.join('['+','.join(fmt(z) for z in a[i:i+B])+']' for i in range(0,len(a),B))+'\n]'
mods=[]
for k,K,idx in [('H',29,'fullRankIndex'),('C',145,'center2RankIndex')]:
 n=len(D['rank'+k]);m='HCRank'+k+'Values';mods.append(m);write(m,header(['CombinedPhysicalEligible'])+f'''def hcRank{k}Blocks : List (List (Array Nat)) := {block(D['rank'+k],ar,[D['limit']]*11)}
def hcRank{k} (x : FinalCell (223*{K})) : Nat :=
  let (a,b) := unpack {'fullHead29' if k=='H' else 'c2Min'}.positive x.1
  let i := {idx} a b
  if i<{n} then (fastLookup 16 hcRank{k}Blocks i)[x.2.val]! else {D['limit']}
''')
mods+=['HCMinRank'];write(mods[-1],header(mods[:-1])+'''def hcMinRank (x : FinalCell HCStates) : Nat := min (hcRankH (cellProject hcProjH x)) (hcRankC (cellProject hcProjC x))

theorem hc_min_leH (x : FinalCell HCStates) : hcMinRank x≤hcRankH (cellProject hcProjH x) := Nat.min_le_left _ _
theorem hc_min_leC (x : FinalCell HCStates) : hcMinRank x≤hcRankC (cellProject hcProjC x) := Nat.min_le_right _ _
#print axioms hc_min_leH
#print axioms hc_min_leC
''')
(p/'combined-hc-rank-values-modules.txt').write_text('\n'.join(mods)+'\n');print('value modules',len(mods))
