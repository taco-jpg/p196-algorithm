from pathlib import Path
import json,hashlib,re
R=Path('/workspace/scratch/ffba608bf883');S=R/'p196-runtime/root35/eleven_next_lower_candidate';O=R/'provenance/phase7_eleven_next_lower_tail_review'
J=lambda x:json.dumps(x,ensure_ascii=False,indent=2)+'\n';H=lambda b:hashlib.sha256(b).hexdigest()
files={str(p.relative_to(S)):p.read_bytes() for p in sorted(S.rglob('*')) if p.is_file()};checks=[]
def ck(n,v):
 checks.append({'check':n,'passed':bool(v)})
 assert v,n
source=files['RootEightPhaseSevenElevenNextLower.lean'];s=source.decode()
ck('exact source hash',H(source)=='a89766be080cb66fb624fa4311b19f4bd58f34b75d625bb5724a048364b3477b');ck('exact5690 bytes',len(source)==5690)
for v in json.loads(files['manifest.json'])['files']:
 ck('hash '+v['path'],H(files[v['path']])==v['sha256']);ck('size '+v['path'],len(files[v['path']])==v['bytes'])
core=json.loads((R/'provenance/completion35_assembly/frozen/lineage/original34/accepted488_core.json').read_text())
for v in json.loads(files['accepted_support.json']):
 p=next(x for x in core['pairs'] if x['module']==v['module'])
 ck('same accepted tuple '+v['module'],all(p[k]==v[k] for k in ['module','imports','source_sha256','object_sha256']))
 name='dependencies/'+v['module'].split('.')[-1]+'.lean.txt';ck('exact accepted API '+v['module'],H(files[name])==v['source_sha256'])
headers=json.loads(files['all_headers.json']);ck('3 headers,1 private',len(headers)==3 and sum(x['private'] for x in headers)==1)
for v in headers:ck('header '+v['name'],v['text'] in s and H(v['text'].encode())==v['sha256'])
ck('one direct accepted import',re.findall(r'^import .*$',s,re.M)==['import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenNextHeadBounds'])
ck('two public endpoint audits',len(re.findall(r'^#print axioms ',s,re.M))==2)
ck('Accounting open','N76UniformCapAccounting' in s)
ck('known tactic patterns absent',not re.search(r'\bby_contra\b|\bsorry\b|^\s*axiom\b',s,re.M) and not re.search(r'\b(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add)',s,re.S))
ck('resource options exact',all(v in s for v in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 10000','set_option maxHeartbeats 4000000']))
six=files['dependencies/RootEightPhaseSixSevenComplete.lean.txt'].decode();nxt=files['dependencies/RootEightPhaseSevenNextHeadBounds.lean.txt'].decode();four=files['dependencies/RootEightPhaseFourSevenSixteenFront.lean.txt'].decode()
ck('accepted digit-preimage alias target','macro "ffba_phase6_digit_preimage"' in six and 'UniformCapLeftTailDynamics.RootEightBackwardArithmetic.digit_preimage_pair' in six)
ck('accepted full cons alias target','macro "ffba_next_head_residual_cons"' in nxt and 'UniformCapLeftTailDynamics.PhaseFourSevenSixteenFront.phase6_residual_cons' in nxt)
ck('exact full cons quotient premise','(hk : (m+a/10)/10=m/10)' in four)
ck('actual reverse carry defined','let c := exitCarry K.reverse 0' in s)
ck('whole target terminal4 retained','phase6Residual K n=F++[4]' in s)
ck('d1..8 hypotheses retained','(hd : 1≤d) (hd8 : d≤8)' in s)
ck('physical existing producer at4','returning_phase7_complete_next_head_bound Q h 4 (by decide) (by decide) hs' in s)
ck('same Q6 full word composition','simpa only [hAword,hGword] using h6word' in s)
O.mkdir(parents=True,exist_ok=True);rows=[]
for n,b in files.items():
 p=O/'author_packet'/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b);assert p.read_bytes()==b
 rows.append({'relative_path':'author_packet/'+n,'sha256':H(b),'utf8_bytes':len(b),'exact':True})
report={'status':'PASS','execution_context':'LOCAL_NATIVE_PYTHON_TEXT_HASH_AND_INTERFACE_METADATA_ONLY','check_count':len(checks),'checks':checks,'compiler_calls':0,'checker_calls':0,'intake_calls':0,'numeric_queries':0,'remote_calls':0}
(O/'validation.json').write_text(J(report));(O/'input_bindings.json').write_text(J(rows))
print(J({'status':'PASS','check_count':len(checks),'author_files':len(files),'validation_sha256':H((O/'validation.json').read_bytes()),'source_sha256':H(source),'review_directory':str(O)}))
