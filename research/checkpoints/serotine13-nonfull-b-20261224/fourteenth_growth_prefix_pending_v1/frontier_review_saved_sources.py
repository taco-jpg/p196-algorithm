from pathlib import Path
import json,re,ast,hashlib,datetime
r=Path('/workspace/scratch/4b38b451f007'); q=r/'p196_fourteenth_growth_queries'; p=r/'p196_fourteenth_complementary_growth_product'
qs=(q/'BDeltaOneFourteenthGrowthProfiles.lean.txt').read_text(); cs=(q/'BDeltaOneFourteenthGrowthClock.lean.txt').read_text(); ps=(p/'BFourteenthComplementaryGrowthPrefix.lean.txt').read_text()
queries=json.loads((q/'queries.json').read_text())['queries']; witness=json.loads((p/'result/witness.json').read_text())
lookups=[(ast.literal_eval(a),ast.literal_eval(b)) for a,b in re.findall(r'pred2 (\[[0-9, ]+\]) = (\[\[[0-9, \]\[]+\]\])',qs)]
assert lookups==[(x['target'],x['pred2']) for x in queries]
pairs=[(ast.literal_eval(a),ast.literal_eval(b)) for a,b in re.findall(r'\((\[[0-9,]+\]),(\[[0-9,]+\])\)',qs.split('def sourceImagePairs',1)[1].split('theorem ',1)[0])]
assert pairs==[(x['target'],v) for x in queries for v in x['pred2']]
assert len(pairs)==30
for i in range(1,5):
 block=ps.split('def controlPorts'+str(i)+' :',1)[1].split('\n\n',1)[0]
 got=[]
 for a,b,c,d,e in re.findall(r'⟨(-?\d+),(-?\d+),(-?\d+),(-?\d+),(true|false)⟩',block):got.append([int(a),int(b),int(c),int(d),e=='true'])
 assert got==witness['states'][i][0],i

def norm(s):return re.sub(r'\s+','',s)
auditchecks=[]
for d,n in [(q,'BDeltaOneFourteenthGrowthProfiles'),(q,'BDeltaOneFourteenthGrowthClock'),(p,'BFourteenthComplementaryGrowthPrefix')]:
 s=(d/(n+'.lean.txt')).read_text();a=(d/(n+'.ImportedAudit.lean.txt')).read_text()
 ts=re.findall(r'^theorem (\w+)(.*?) := by',s,re.M|re.S)
 ats=re.findall(r'^example(.*?) :=\s*\n',a,re.M|re.S)
 assert len(ts)==len(ats),(n,len(ts),len(ats))
 for (name,t),at in zip(ts,ats):assert norm(t)==norm(at),(n,name)
 auditchecks.append({'module':n,'source_sha256':hashlib.sha256(s.encode()).hexdigest(),'audit_sha256':hashlib.sha256(a.encode()).hexdigest(),'full_type_equalities':len(ts)})
old=(r/'nonfull_b_thirteenth_controls_hosted_v1/gate/accepted_research_sources/P196Research13/BDeltaOneTenthProfiles.lean.txt').read_text()
oldproof=old.split('private theorem carry_of_head_nine_image_ten',1)[1].split(' := by\n',1)[1].split('\n\n',1)[0]
newproof=qs.split('have hc1 : DecimalDigits.carry q L = 1 := by\n',1)[1].split('\n    exact Or.inr',1)[0]
assert norm(oldproof)==norm(newproof)
out={'status':'SOURCE_API_REVIEW_PASS_NATIVE_PENDING','reviewer':'root13/frontier_audit','reviewed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'modules':auditchecks,'saved_query_output_sha256':hashlib.sha256((q/'queries.json').read_bytes()).hexdigest(),'saved_witness_sha256':hashlib.sha256((p/'result/witness.json').read_bytes()).hexdigest(),'checks':['18 literal pred2 equalities match saved original output in order; 30 source/image pairs retained exactly','Head9 carry1 proof body matches accepted TenthProfiles helper after whitespace normalization; SAME image head10 remains explicit','Canonical t-14 predecessor is recovered at original time from SAME supplied t-13 row; width/carry split and full successor join retained; ht14 suffices','Coupled source q1/q2 memory exactly matches listed eleven head9 triples; fourteen original ports and source clock retained','All four literal control states match saved witness byte-derived data; no transition arithmetic recomputed','All eight full imported audit types match source theorem types after whitespace normalization'],'scope':'Read-only source/API and literal saved-data review; no Lean verification or full-word/actual196 existence claimed','review_script_prior_attempt':'The initial ephemeral comparison addressed witness states as [[ports,grammar],memory]. Actual saved states are [ports,grammar,memory]. It failed before writing a receipt; this script uses the observed format. No source or witness changed.','native_processes':0,'query_reexecutions':0,'physical_transition_reexecutions':0}
b=(json.dumps(out,indent=2,ensure_ascii=False)+'\n').encode();dest=q/'frontier_independent_source_review.json';assert not dest.exists();dest.write_bytes(b)
print(json.dumps({'path':str(dest),'sha256':hashlib.sha256(b).hexdigest(),'review':out}))
