from pathlib import Path
import ast,hashlib,json,re,zipfile,io
sha=lambda b:hashlib.sha256(b).hexdigest()
records=[]
def ck(label,condition):
 assert condition,label
 records.append(label)
base=Path('/workspace/scratch/serotine18-prior17-seven-candidate')
root=Path('/workspace/scratch/serotine18-prior17-seven-partial-retry')
prefix=Path('research/checkpoints/serotine10-prior17-seven-native-20261224')
a=json.loads((base/prefix/'frozen-gate.json').read_text());b=json.loads((root/prefix/'frozen-gate.json').read_text())
delta=json.loads((root/'DELTA.json').read_text())
ck('exact original failure parent',delta['base_commit']=='ad223229fe7729ecac7c1926bda7a65e8e5e3118')
for p,pin in delta['files'].items():
 data=(root/p).read_bytes();ck('exact delta '+p,len(data)==pin['bytes'] and sha(data)==pin['sha256'])
changed={k for k in set(a)|set(b) if a.get(k)!=b.get(k)}
ck('bounded frozen changes',changed=={'new_modules','workflow_sha256','modules','controller_sha256','partial_compile','status','source_repairs'})
for k in set(a)-changed:ck('frozen unchanged '+k,a[k]==b[k])
for k in set(a['controller_sha256'])-{'check-bound-products.py'}:ck('original controller '+k,a['controller_sha256'][k]==b['controller_sha256'][k])
seven='P196.Actual196NongrowthAdjacency.SevenHeadPredecessors'
third='P196.Actual196NongrowthAdjacency.PriorSeventeenThird'
for key in ['modules','new_modules']:
 ck('module inventory '+key,set(a[key])==set(b[key]))
 for m in a[key]:
  if m!=seven:ck('unchanged module row '+key+' '+m,a[key][m]==b[key][m])
  else:
   aa=dict(a[key][m]);bb=dict(b[key][m])
   for k in ['source_sha256','source_bytes']:aa.pop(k,None);bb.pop(k,None)
   ck('only SevenHead source identity '+key,aa==bb)
original=(base/a['new_modules'][seven]['snapshot']).read_text();fixed=(root/b['new_modules'][seven]['snapshot']).read_text()
names=[x.rsplit('.',1)[-1] for x in b['new_endpoints'] if '.SevenHeadPredecessors.' in x]
ck('four SevenHead endpoints',len(names)==4)
for n in names:
 def header(text):
  m=re.search(r'(?m)^theorem\s+'+re.escape(n)+r'\b',text);assert m,n
  return text[m.start():].split(':= by',1)[0]
 ck('identical public header '+n,header(original)==header(fixed))
ck('identical SevenHead imports',re.findall(r'(?m)^import .+$',original)==re.findall(r'(?m)^import .+$',fixed))
ck('exact active/snapshot SevenHead',(root/b['new_modules'][seven]['source_path']).read_text()==fixed)
ck('exact repaired source digest',sha(fixed.encode())=='d0dd1c3712e539ae2c6858b025ef58eb57706876e7dc7c5d633924b3137f5627')
partial=b['partial_compile'];man=json.loads((root/partial['manifest_path']).read_text())
archive=Path('/tmp/p196-root10-seven-failure1/original.zip').read_bytes()
ck('original failure artifact',len(archive)==706489 and sha(archive)==partial['archive_sha256'])
with zipfile.ZipFile(io.BytesIO(archive)) as z:
 ck('original unique47 members',len(z.namelist())==len(set(z.namelist()))==47)
 ck('exact8 partial members',len(man)==8)
 for p,pin in man.items():
  data=z.read(pin['artifact_member']);ck('original compiled-only product '+p,len(data)==pin['bytes'] and sha(data)==pin['sha256'])
ck('both fresh official replays retained',b['new_official_replays_required']==2 and partial['fresh_official_replays_still_required']==2)
ck('all seven full types retained',len(b['new_endpoints'])==7 and partial['full_intended_types_still_required']==7)
ck('prior Third remains unaccepted',not b['new_modules'][third]['previously_accepted'] and partial['new_acceptance_keys']==0)
ck('old exact ledger remains25',partial['original_ledger_entries']==25 and a['original_ledger_sha256']==b['original_ledger_sha256'])
for f in ['restore-partial-compile.py','check-bound-products.py']:
 ast.parse((root/prefix/f).read_text());ck('valid Python '+f,True)
r={'status':'PASS_SOURCE_AND_REUSE_CONTROLLER_REVIEW_ONLY','reviewer':10,'original_source_commit':'cb2499b6703041bdfe5659f993ed99b2c9694aaa','original_failure_carrier':delta['base_commit'],'workflow_run':51676692587,'assertions':len(records),'checks':records,'frozen_sha256':sha((root/prefix/'frozen-gate.json').read_bytes()),'workflow_sha256':sha((root/'.github/workflows/research-r10-prior10-verify.yml').read_bytes()),'new_native_commands':0,'new_accepted_endpoints':0,'mandatory_pending':{'official_same_object_replays':2,'full_intended_types':7}}
out=root/prefix/'partial-reuse-review';(out/'review-r10.json').write_text(json.dumps(r,indent=2)+'\n')
(out/'review-r10.md').write_text("""# Independent source and partial-product reuse review

Root10 reviewed the actual original failed Lake transcript, the author's four proof repairs, the complete partial-product restoration helper, the before/after binder, and the exact workflow delta. The immutable original failure carrier is ad223229fe7729ecac7c1926bda7a65e8e5e3118, from source cb2499b6703041bdfe5659f993ed99b2c9694aaa and run 51676692587.

The SevenHead repair uses the existing admissibility positivity directly and states the three already-known coefficient values before rewriting the quotient goals. All four public theorem headers, imports, and the original b9280a4a audit remain identical. These edits address the four actual compiler errors and introduce no assumptions.

The restoration helper reads the real carrier's four original ZIP parts, binds their full SHA256 and Git object identities, and checks the genuine 47-member archive. It restores only the eight original PriorSeventeenThird products. That original compiled object remains unaccepted until its fresh official replay and intended-type checks succeed. The helper preserves the genuine 25-key ledger byte for byte and inserts no new key.

The binder requires the same eight products both before and after verification, while requiring SevenHead's object to be absent before the run. The existing 40 accepted product sets, original verifier, 27 selected modules, 159 endpoint audits, two fresh official replays, 25 reused keys, and seven full intended types are retained. The actual read-only comparison receipt records every assertion separately.

Disposition: source and controller review passed. No new native verification was performed by this review, and no new mathematical acceptance is claimed. Later frontier and fourth-column sources remain outside this retry.
""")
print(json.dumps({'root_partial_review':{'assertions':len(records),'json_sha256':sha((out/'review-r10.json').read_bytes()),'md_sha256':sha((out/'review-r10.md').read_bytes())}}))
old=Path('/workspace/scratch/8614d5bda595/p196-r17-generic-eight');new=Path('/workspace/scratch/8614d5bda595/p196-r17-outer-four')
aa=json.loads((old/'control.json').read_text());bb=json.loads((new/'control.json').read_text());records=[]
ck('final exact control',sha((new/'control.json').read_bytes())=='03eaa05360cb0d88b5571f938408142e7a3997656e00d1200011be408c5e872c')
changes={k for k in set(aa)|set(bb) if aa.get(k)!=bb.get(k)}
ck('only reviewed control fields',changes=={'modules','new_native_stages','files','schema','original_assignment'})
for k in set(aa)-changes:ck('unchanged control '+k,aa[k]==bb[k])
for p,pin in bb['files'].items():ck('exact final file '+p,sha((new/p).read_bytes())==pin['sha256'] and len((new/p).read_bytes())==pin['bytes'])
ck('one remaining target',len(bb['modules'])==1 and bb['modules'][0]['short']=='OuterThreeBound')
ck('four original endpoints',bb['modules'][0]['endpoints']==aa['modules'][1]['endpoints'] and len(bb['modules'][0]['endpoints'])==4)
ck('original intended audit',bb['modules'][0]['audit_sha256']==aa['modules'][1]['audit_sha256'])
ck('three actual stages only',bb['new_native_stages']==3)
ck('no completed ThreeTen rerun',bb['original_assignment']['fresh_native_repeats_of_completed_module']==0)
for n in ['prepare.py','run_gate.py','consumer_runtime_hydrate.py','successor_gate.py','lean_source.py']:
 ast.parse((new/n).read_text());ck('valid Python '+n,True)
proofold=(old/'sources/OuterThreeBound.lean.txt').read_text();proofnew=(new/'sources/OuterThreeBound.lean.txt').read_text()
lines=proofold.splitlines(True);lines[35]=lines[35].replace('(by omega)','(Nat.succ_le_of_lt ha.1)')
ck('only actual line36 positivity repair',''.join(lines)==proofnew)
r={'status':'PASS_REMAINING_ONLY_EXECUTION_REVIEW','reviewer':10,'candidate_commit':'1df23061b669859037031e661dd30091bea84e12','original_completed_carrier':'4c5d482257b7e670b2cc97fce59be55711c67f48','control_sha256':sha((new/'control.json').read_bytes()),'runner_sha256':sha((new/'run_gate.py').read_bytes()),'workflow_sha256':sha((new/'workflow.yml').read_bytes()),'assertions':len(records),'checks':records,'new_native_processes':0,'allowed_execution':{'modules':1,'endpoints':4,'stages':3,'old_imports':6,'completed_ThreeTen_repeats':0}}
(new/'review-r10-remaining-controller.json').write_text(json.dumps(r,indent=2)+'\n')
(new/'review-r10-remaining-controller.md').write_text("""# Independent review of the remaining OuterThree continuation

The reviewed candidate is 1df23061b669859037031e661dd30091bea84e12, directly after the genuine complete ThreeTen evidence carrier 4c5d482257b7e670b2cc97fce59be55711c67f48. The exact final control is 03eaa05360cb0d88b5571f938408142e7a3997656e00d1200011be408c5e872c.

The executable delta changes only the target count from two modules/eight endpoints to one module/four endpoints, the actual native-stage total from six to three, the matching schema and success labels, and the honest docstring. The accepted ThreeTen source stays archived but is not selected as a target or compiled again. OuterThree's one-line source repair was independently reviewed against the actual failed line, with all four statements and original full-type audit unchanged.

The six original imported source/object pairs, original hydration helper and runtime manifest, stage runner, strict flags, one worker, 8 GiB limit, combined 1200-second native budget, before/after input snapshots, SAME-object replay, and complete four intended-type/axiom checks remain unchanged. The next workflow uses the same finite ref, path, and concurrency group. Its artifact exclusion affects only old original-artifact ZIP copies already preserved permanently; it does not exclude the next actual evidence.

Disposition: the concrete remaining-only continuation passed execution review. This review invoked no native proof process and does not claim OuterThree acceptance. Its three actual stages must still succeed.
""")
print(json.dumps({'root_outer_review':{'assertions':len(records),'json_sha256':sha((new/'review-r10-remaining-controller.json').read_bytes()),'md_sha256':sha((new/'review-r10-remaining-controller.md').read_bytes())}}))
