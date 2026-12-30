from pathlib import Path
import hashlib,json,re,os
ROOT=Path(__file__).resolve().parent
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
records=[];values={}
for p in sorted((ROOT/'inputs').glob('*.envelope.json')):
 e=json.loads(p.read_text());b=e['text'].encode();q=pin(b);assert q['git_blob']==e['expected_git_blob']
 target=ROOT/'inputs'/(e['name']+'.json');assert not target.exists();target.write_bytes(b)
 assert pin(target.read_bytes())==q;p.unlink()
for name in ['flat','one_base','one_delta','two_delta','incoming']:
 path=ROOT/'inputs'/(name+'.json');b=path.read_bytes();values[name]=json.loads(b);records.append({'name':name,'path':str(path),'pin':pin(b)})
source=Path('/workspace/scratch/494839441414/semantic_two_column_recovery_35d8/RESULT_DATA.json')
alias=ROOT/'inputs/two_base.json'
assert not alias.exists();alias.symlink_to(source)
b=source.read_bytes();assert pin(b)['git_blob']=='35d8a3788fbd6594bf5ad5bd02ec34e0193b73f8'
values['two_base']=json.loads(b);records.append({'name':'two_base','path':str(alias),'resolved_path':str(source),'pin':pin(b),'custody':'Exact existing recovered35d8, read-only alias.'})
sources=json.loads((ROOT/'api/ORIGINAL_SOURCES.json').read_text())['sources']
spec=next(s for s in sources if s['module']=='P196.W20ScalarT240.Spec');b=spec['text'].encode()
assert pin(b)['git_blob']=='de7351243e4138128234e625253cd72c0a45e6e8'
(ROOT/'inputs/Spec.lean.txt').write_bytes(b)
m=re.search(r'def leftRows : List \(List Nat\) := (\[.*?\n\])',spec['text'],re.S);assert m
left=json.loads(m[1]);assert len(left)==8 and all(len(r)==20 for r in left)
path=ROOT/'inputs/left_rows.json';path.write_text(json.dumps(left,separators=(',',':'))+'\n')
records.append({'name':'left_rows','path':str(path),'pin':pin(path.read_bytes()),'origin':pin(b),'operation':'JSON parse of exact leftRows literal only; no normalization or transition call.'})
one={r['phase']:[r['visited'][:],r['live'][:]] for r in values['one_base']['levels']}
for r in values['one_delta']['memo_extension']:
 a,b=one[r['phase']]
 for i,(v,l) in enumerate(zip(r['visited_added'],r['live_added'])):
  assert a[i]&v==0 and l&v==l;a[i]|=v;b[i]|=l
one_count=sum(x.bit_count() for v,l in one.values() for x in v);assert one_count==124289
assert one[53][0]==one[53][1]
two={r['phase']:{(i,x):(v,l,w) for i,x,v,l,w in r['entries']} for r in values['two_base']['levels']}
for r in values['two_delta']['memo_extension']:
 for i,x,v,l,w in r['entries']:
  a,b,c=two[r['phase']].get((i,x),(0,0,0));assert a&v==0 and l&v==l and w&l==w
  two[r['phase']][(i,x)]=(a|v,b|l,c|w)
two_count=sum(v.bit_count() for m in two.values() for v,l,w in m.values());assert two_count==38020
assert all(v==l for v,l,w in two[53].values())
receipt={'schema':'P196.third-column-local-input-custody.v1','files':records,'one_classifications':one_count,'two_classifications':two_count,'all_phase53_visited_masks_live':True,'same_incoming_preimages':len(values['incoming']['preimages']),'current_roots':len(values['two_base']['surviving_parameters']),'current_records':len(values['two_base']['records']),'operation':'Exact retained JSON/source materialization, bit-mask merge and identity checks only.','mathematical_query_invocations':0,'Lean_invocations':0}
(ROOT/'LOCAL_INPUTS.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
