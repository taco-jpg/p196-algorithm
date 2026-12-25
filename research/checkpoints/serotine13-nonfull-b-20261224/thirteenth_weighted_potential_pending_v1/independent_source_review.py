"""Source/literal/type review only. No saved-edge or transition evaluation."""
from pathlib import Path
import datetime, hashlib, json, re
ROOT=Path(__file__).resolve().parent
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
source=ROOT/'BThirteenthWeightedPotential.lean.txt'
audit=ROOT/'BThirteenthWeightedPotential.ImportedAudit.lean.txt'
assert sha(source)=='f0cdc6ca1ed3ed73b90343db715550e05db58264664051d2825e43bb0acbfb4c'
assert sha(audit)=='02b049e09024d99eaee1ce70fb966626108178fcef00735ccc363198cd23d658'
s=source.read_text();a=audit.read_text();w=json.loads((ROOT/'witnesses.json').read_text())
for kind in ['negative','positive']:
    for suffix,field in [('Source','previous_states'),('Target','current_states')]:
        name=kind+suffix
        body=re.search(r'def '+name+r' : List State :=\s*\[(.*?)\]',s,re.S).group(1)
        states=[[*map(int, row), True] for row in re.findall(r'\u27e8(\d+),(\d+),(\d+),(-?\d+),true\u27e9',body)]
        assert states==w[kind][field]
        assert len(states)==13
        assert [t[0] for t in states]==[0,1,0,0,1,0,0,0,1,1,0,0,0]
assert w['negative']['input']==0 and w['positive']['input']==5
names=['exact_row_balance_check','negative_physical_change','positive_physical_change','no_uniform_strict_potential_orientation']
assert re.findall(r'^theorem (\w+)',s,re.M)==names
assert a.count('example ')==4
assert re.findall(r'^#print axioms (\w+)$',s,re.M)==names
assert re.findall(r'^#print axioms P196Research13.BThirteenthWeightedPotential.(\w+)$',a,re.M)==names
assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',s)
assert '((2 ^ ss.length : Nat) : Int)' in s
assert 'rightPotential negativeTarget < rightPotential negativeSource' in a
assert 'rightPotential positiveSource < rightPotential positiveTarget' in a
receipt={'status':'SOURCE_API_AND_FULL_TYPE_REVIEW_PASS_NATIVE_PENDING',
 'reviewer':'/root/frontier_audit','researcher':137,'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'source_sha256':sha(source),'full4audit_sha256':sha(audit),'witness_data_sha256':sha(ROOT/'witnesses.json'),
 'review_script_sha256':sha(Path(__file__)),
 'reviewed':[
  'All52 source/target port literals match the already saved two witnesses; no transition or potential recalculation.',
  'Weights are chronological2^(12-j); integer coercions retain signed potential.',
  'The finite row-balance check covers portStates0++portStates1 and range19 with original nexts.',
  'The audit expands the complete finite check rather than hiding its domain behind a new axiom.',
  'Both physical witness statements retain complete source/target ports, same13 clock and final output0.',
  'Each strict-orientation negation follows from the opposed strict inequality on its SAME witness.',
  'No original196 inlet reachability or global finite-height claim is asserted.'
 ],'database_opens':0,'physical_queries':0,'saved_edge_evaluations':0,'ordinary_orbit_evaluations':0,'native_processes':0,
 'pending':'The finite decide checks and all four declarations still require genuine Lean compile/replay/full audit.'}
(ROOT/'independent_source_review.json').write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
print(json.dumps({'status':receipt['status'],'receipt_sha256':sha(ROOT/'independent_source_review.json')}))
