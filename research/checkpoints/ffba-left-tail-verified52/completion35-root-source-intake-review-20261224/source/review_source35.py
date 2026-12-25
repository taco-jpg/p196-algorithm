from pathlib import Path
import json,hashlib,re
P=Path('/workspace/scratch/ffba608bf883/provenance/completion35_assembly');F=P/'frozen'
O=Path(__file__).parent/'source35_root_review';O.mkdir(exist_ok=True);checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def check(n,b):
 checks.append({'name':n,'pass':bool(b)})
 assert b,n
def obj(n):return json.loads((F/n).read_text())
packet=json.loads((P/'source35_packet.json').read_text());old=json.loads((P/'source34_packet.json').read_text())
files=packet['files'];rows=json.loads((P/'source35_file_bindings.json').read_text());bound={r['path']:r for r in rows}
check('frozen_count',len(files)==len(rows)==len(bound)==633)
check('whole_packet_sha',sha((P/'source35_packet.json').read_bytes())=='c1f262f8943b935d58828697a1e856d812c3b2407cf900a00d32f0f009d80651')
check('old_packet_sha',sha((P/'source34_packet.json').read_bytes())=='678855ba54b815c9746e763c50ca40d1855b5b98e6db566b71e12c27bb972359')
check('complete_frozen_tree',{str(q.relative_to(F)) for q in F.rglob('*') if q.is_file()}==set(files))
total=0
for n,s in files.items():
 b=s.encode();r=bound[n];total+=len(b)
 check('frozen:'+n,(F/n).read_bytes()==b and len(b)==r['utf8_bytes'] and sha(b)==r['sha256'] and hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==r['git_blob'])
check('frozen_bytes',total==8811792)
for n,s in old['files'].items():check('old34_exact:'+n,files['history/completion34/'+n]==s)
M=obj('manifest.json');R=obj('registry.json')['Completion35'];A=obj('source_interface_review.json');H=obj('endpoint_statements.json')
core=json.loads(Path('/workspace/scratch/ffba608bf883/p196-runtime/root-pins34/accepted488_core.json').read_text())
accepted={r['module']:r for r in core['pairs']};targets=M['targets'];names=[r['module'] for r in targets]
check('source_scope',(M['accepted_count'],len(targets),M['new_module_count'],M['endpoint_audit_count'],M['total_module_count'])==(488,29,29,64,517))
check('target_uniqueness',len(set(names))==29 and not(set(names)&set(accepted)))
check('registry_modules',R['modules']==names)
ends=[e for r in targets for e in r['endpoints']];check('endpoint_scope',len(ends)==len(set(ends))==len(H)==64)
check('registry_endpoints',R['endpoints']==ends and R['endpoint_modules']=={e:r['module'] for r in targets for e in r['endpoints']})
available=set(accepted);direct=set();size=0
for r in targets:
 n=r['module'];s=files[r['source_path']];b=s.encode();size+=len(b)
 check('target_path:'+n,r['target_source_path']==n.replace('.','/')+'.lean' and r['source_path']=='source_text/'+r['target_source_path']+'.txt')
 check('target_bytes:'+n,sha(b)==r['source_sha256'] and len(b)==r['source_utf8_bytes'])
 im=re.findall(r'(?m)^import\s+([^\s]+)\s*$',s);check('imports:'+n,im==r['imports'])
 check('dependency_order:'+n,all(not x.startswith('P196.') or x in available for x in im))
 direct.update(x for x in im if x in accepted);available.add(n)
check('lean_source_bytes',size==279812)
check('direct20',len(direct)==20 and set(x['module'] for x in M['accepted_direct_dependencies'])==direct)
for r in M['accepted_direct_dependencies']:check('direct_tuple:'+r['module'],r==accepted[r['module']])
roots=set(names)-{x for r in targets for x in r['imports']};check('five_roots',len(roots)==5)
for h in H:
 r=targets[names.index(h['module'])];s=files[r['source_path']]
 check('full_header:'+h['name'],h['name'] in r['endpoints'] and h['header'] in s and sha(h['header'].encode())==h['header_sha256'] and h['source_sha256']==r['source_sha256'] and h['actual_axiom_audit_executed'] is False)
G=json.loads(Path('/workspace/scratch/ffba608bf883/p196-runtime/root-pins34/original34_gate.json').read_text());byname={r['module']:r for r in targets}
for r in G['targets']:
 if r['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS':check('unchanged_blocked:'+r['module'],byname[r['module']]['source_sha256']==r['source_sha256'])
 elif r['status']=='PASSED':check('accepted_not_selected:'+r['module'],r['module'] not in byname)
expected={
 'RootEightPhaseTenTwoThreeExclusion':'107fa4e4cf07114890f8fa1e1d1a123630447e250d09b7d43f29a4238c898340',
 'RootEightPhaseTenTwoSevenSource':'b0353c9730f3cc2e1968aaddac9c6e634f85fdf3742b6fcaf8f18e6477df0424',
 'RootEightPhaseTenTwoFourPrefix':'f2fa2376ce2209e93949a8ce44e2cb40046c251c9e7db46faa55b4eb409180c1',
 'RootEightPhaseFiveSevenNonneutralUpper':'bc80fa22f49c75a6c23c07eb08cb93287914901d652d035a11c4819d4c237ef4',
 'RootEightPhaseTwoThreeComplete':'ec73309ecf7906cc5007cf5fe20003dd9c396959618031be5aed4b3bcb138e9a',
 'RootEightPhaseZeroOneTwoComplete':'ef203bffc320722e40b0a10c17176d96dd16116006a95e3a381b8ede41af4935',
 'RootEightPhaseTenTwoSevenNineHeadBounds':'acc9b8069a583b641d062d68ecefc0f6f3b276bdf78dc30c6751f670c7c45191',
 'RootEightPhaseTenTwelveOneThirteenTwelveHeads':'730da616b4d95f1f0c94a7c2d557d9036407cc277bff2e9c0b01c8e2ea4cf8c3'}
for n,h in expected.items():check('reviewed_current_source:'+n,byname['P196.UniformCapLeftTailDynamics.'+n]['source_sha256']==h)
reviews=['8fb6efb9c05e28f1247af4275b83b7848810c914ff37a1f481de163d4c2890d8','f372355bcc299ef0bcac3bed427ce33663b6a6192435a410a04faed7482a1ab3','9776708479d5ead253a8fcc3de5ae22d5b94fa338e35170785707667f7ed744a','5d924230e8502a5f20d9a41f2c6d08e8317f64c21198111205233b431d0fb0f6','10cd5ca9362bbb84ceccb944075e193b4f2bfdc462b0956b98102c053b5d2d21','f4dc22e4d8edc33cb7d9ddd03fe7135e1e91eb322af749df693ca31e40803587','76f4f58d3985bf0beedd56f6e1ed7951c9feeb978e8539aa8684b5e18fa5501c']
adopted={r['sha256']:r for r in A['adopted_review_bindings']}
for h in reviews:
 r=adopted[h];check('adopted_full_review:'+h,sha((F/r['path']).read_bytes())==h)
for r in A['adopted_review_bindings']:check('retained_review:'+r['path'],sha((F/r['path']).read_bytes())==r['sha256'])
check('aggregate_targets',A['source_bindings']==[{k:r[k] for k in ['module','source_path','target_source_path','source_sha256','source_utf8_bytes','imports','endpoints']} for r in targets])
check('aggregate_core',A['accepted488_core_sha256']==M['accepted488_core_sha256']==sha(Path('/workspace/scratch/ffba608bf883/p196-runtime/root-pins34/accepted488_core.json').read_bytes()))
check('aggregate_metadata',A['accepted_context']==M['accepted_context'] and A['scope']==M['scope'])
check('derived_roots',roots==set(obj('data_validation.json')['registry_roots']))
report={'schema':'p196-completion35-root-independent-source-review/v1','status':'PASS_STATIC_FROZEN_SOURCE_AND_INTERFACE','checks':len(checks),'all_pass':True,'source_files':633,'source_utf8_bytes':total,'original34_files_retained_exactly':465,'accepted_pairs':488,'selected_modules':29,'endpoint_audits':64,'direct_accepted_tuples':20,'terminal_roots':sorted(roots),'reviewed_repairs':4,'unchanged_original_blocks':21,'reviewed_new_modules':4,'adopted_current_review_hashes':reviews,'manifest_sha256':sha((F/'manifest.json').read_bytes()),'registry_sha256':sha((F/'registry.json').read_bytes()),'aggregate_sha256':sha((F/'source_interface_review.json').read_bytes()),'frozen_packet_sha256':sha((P/'source35_packet.json').read_bytes()),'source_subtree':'ecaa19a3532bd60044acceb43043e7f2350c8558','author_411_check_runtime':'CLOUD_V8_TEXT_ONLY','root_validation_runtime':'NATIVE_PYTHON_METADATA_ONLY','compiler_calls':0,'checker_calls':0,'accepted_proof_reruns':0,'intake_calls':0,'p196_decided':False,'actual_attachment_review':'PENDING_PUBLICATION_COMMIT'}
(O/'review.json').write_text(json.dumps(report,indent=2)+'\n');(O/'checks.json').write_text(json.dumps(checks,indent=2)+'\n');print(json.dumps(report,indent=2))
