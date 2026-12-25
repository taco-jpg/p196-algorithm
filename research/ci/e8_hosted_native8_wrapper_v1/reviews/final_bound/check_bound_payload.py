from pathlib import Path,PurePosixPath
import hashlib,json,subprocess,re,stat,ast
N=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
R=N/'repo'; P=N/'tooling/native8_publication_payload/publication'
X='research/ci/e8_hosted_native8_wrapper_v1'; Q=P/X
O=N/'tooling/native8_final_bound_review_v1'
def digest(b): return hashlib.sha256(b).hexdigest()
def raw(p): return p.read_bytes()
def sha(p): return digest(raw(p))
def safe(n):
 p=PurePosixPath(n); assert str(p)==n and not p.is_absolute() and '..' not in p.parts
 return n
def git(*args):
 p=subprocess.run(['git',*args],cwd=R,capture_output=True,check=False)
 assert p.returncode==0,(args,p.stderr.decode())
 return p.stdout
def binding(p,b):
 assert p==p.resolve() and p.is_file() and not p.is_symlink(),str(p)
 d=raw(p);assert len(d)==b['bytes'] and digest(d)==b['sha256'],str(p)
 return {'path':str(p),'bytes':len(d),'sha256':digest(d)}
def save(name,d):
 p=O/name
 with p.open('x') as f:json.dump(d,f,indent=2);f.write('\n')
 return {'path':str(p),'bytes':p.stat().st_size,'sha256':sha(p)}
O.mkdir(parents=True,exist_ok=True)
report_path=N/'tooling/native8_publication_payload/publication.BOUND_PAYLOAD.json'
assert sha(report_path)=='a846863001adfc10af0eaff0097f50ea2fda1068fda6687d4819499d604dbd19'
report=json.loads(raw(report_path)); entries=report['publication_files'];assert len(entries)==68
expected={safe(e['path']):e for e in entries};assert len(expected)==68
actual=[]
for p in sorted(P.rglob('*')):
 assert not p.is_symlink(),str(p)
 assert p.is_dir() or stat.S_ISREG(p.stat().st_mode),str(p)
 if p.is_file():actual.append(str(p.relative_to(P)))
assert set(actual)==set(expected)
files=[binding(P/n,e) for n,e in sorted(expected.items())]
plan=json.loads(raw(Q/'wrapper_plan.json'))
assert sha(Q/'wrapper_plan.json')=='38b23cc9d672a6ea2642dd2f80638ba2c255fe8afc99c771a60afb29f01c316d'
wf=raw(P/plan['workflow_path'])
assert digest(wf)=='04519d1c1d3b431d63e9a1f581b11abfa89943086ba04b17bbd8a98d0640023d'
old=json.loads(raw(Q/'evidence/original_native7_wrapper_plan.json'))
oldwf=raw(Q/'evidence/original_native7_workflow.yml')
assert digest(oldwf)=='0fc3306e4a733f81cdd6081b6c30d00a602f100160a4f7723361537f32f62159'
inverse=wf.decode()
for e in reversed(report['workflow_replacements']):
 assert inverse.count(e['new'])==e['count']
 inverse=inverse.replace(e['new'],e['old'])
assert inverse.encode()==oldwf
assert plan['runtime_artifact']==old['runtime_artifact'] and plan['limits']==old['limits']
assert plan['binding_status']=='FROZEN_READY' and plan['pending_bindings']==[]
assert plan['schema']=='e8-hosted-native8-wrapper-plan-v1'
assert plan['branch']=='research/e8-hosted-native8'
for key in ['archive','parts_manifest','inventory','manifest_sha256','base_inventory_counts_preserved_as_history']:
 assert plan['intake_transport'][key]==old['intake_transport'][key]
for key in old['helpers']:
 if key not in ['content_transport','delta_parts_reconstruction']:assert plan['helpers'][key]==old['helpers'][key]
proof=plan['proof'];commit=proof['source_commit']
assert commit=='c4a95c96e16e51c185fc53e343f2d7af0172c6c1'
assert git('rev-parse',commit+'^{tree}').decode().strip()==proof['source_tree']=='7bec55166f262557d5269589000f0f8d1ced78b3'
sp=git('show',commit+':'+safe(proof['plan_path']))
assert digest(sp)==proof['plan_sha256']=='e3f0450dbade0734584aa16042160a6da3c3903535f762b99f330d1320774c38'
assert len(sp)==proof['plan_bytes']==169003 and sp==raw(R/proof['plan_path'])
pp=json.loads(sp)
assert pp['native_input']==plan['accepted_input']==report['accepted_input']
assert pp['target_order']==proof['target_order']
assert len(pp['target_order'])==len(pp['modules'])==proof['target_count']==34
accepted=plan['accepted_input']
assert accepted=={'pairs':282,'source_plan_sha256':'edb731079c700f49d0c743a4b4ad3dda15b7f75e98a829576a2a79792f1a0bb8','intake_receipt_sha256':'c79f97a6bc0518b483fefd66e634d22f5a561fdfd2ffb52a9ab885c8942a49e3','modules_sha256':'48ed7c333a9c2acfd9fa6742e32a70107e2f0cc2ccfb1d7f390fb159c452c48e'}
hist=json.loads(git('show','5aa826c2b071317163e3df947cf65418bffda2b9:research/ci/e8_prefix_certificate_recovery/native7_source_pins.json'))
assert pp['runtime']==hist['runtime'] and pp['limits']==hist['limits']
input_root='research/checkpoints/e8-prefix-certificate-recovery/evidence/native8/'
input_names=[('actual_accepted_input_source_pins.json','source_plan_sha256'),('actual_accepted_input_receipt.json','intake_receipt_sha256'),('actual_accepted_input_modules.json','modules_sha256')]
input_checks=[]
for name,key in input_names:
 b=git('show',commit+':'+input_root+name);assert digest(b)==accepted[key]
 input_checks.append({'path':input_root+name,'bytes':len(b),'sha256':digest(b)})
md=json.loads(git('show',commit+':'+input_root+'actual_accepted_input_modules.json'))
modules=md['modules'] if 'modules' in md else md
if isinstance(modules,list):modules={x['module']:x for x in modules}
assert len(modules)==282,len(modules)
source_rows=[]; ranges=[]
for i,m in enumerate(pp['target_order']):
 rec=pp['modules'][m];assert rec['module']==m and m not in modules
 b=git('show',commit+':'+safe(rec['path']))
 assert digest(b)==rec['sha256'] and len(b)==rec['bytes'] and b==raw(R/rec['path'])
 text=b.decode();imports=re.findall(r'^import ([A-Za-z0-9_.]+)\s*$',text,re.M)
 assert imports==rec['imports'] and all(x in modules for x in imports)
 ns=re.findall(r'^namespace ([A-Za-z0-9_.]+)\s*$',text,re.M)
 prints=re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',text,re.M)
 assert len(ns)==1 and prints==['valid'] and rec['endpoints']==[ns[0]+'.valid']
 assert proof['endpoint_counts'][i]==1
 if i<32:
  match=re.fullmatch(r'P196.NeutralNineCap.DepthTwoProduction.Source([0-9]{6})Count([0-9]{6})',m)
  assert match;start,count=map(int,match.groups());ranges.append((start,count))
 else:
  assert rec['range']['parameter']=='NeutralNineCap.EightBulkDepthChainProduction.D2Inverse'
  assert '(hI : D2Inverse)' in text and 'DepthTwoRetained.full_range' in text
 source_rows.append({'module':m,'path':rec['path'],'bytes':len(b),'sha256':digest(b),'imports':imports,'endpoints':rec['endpoints']})
assert sum(n for _,n in ranges)==8000 and all(a+n<=b for (a,n),(b,_) in zip(ranges,ranges[1:]))
assert [(pp['modules'][m]['range']['start'],pp['modules'][m]['range']['count']) for m in pp['target_order'][32:]]==[(64,256),(78708,256)]
oldranges=[]
for m in modules:
 match=re.fullmatch(r'P196.NeutralNineCap.DepthTwoProduction.Source([0-9]{6})Count([0-9]{6})',m)
 if match:oldranges.append(tuple(map(int,match.groups())))
assert len(oldranges)==45 and sum(n for _,n in oldranges)==9088
assert all(a+n<=b or b+k<=a for a,n in ranges for b,k in oldranges)
controls=[]
for key in ['runner','intake','utility']:
 b=git('show',commit+':'+safe(pp[key+'_path']))
 assert digest(b)==pp[key+'_sha256']==proof[{'runner':'controller','intake':'intake','utility':'utility'}[key]+'_sha256']
 controls.append({'kind':key,'path':pp[key+'_path'],'bytes':len(b),'sha256':digest(b)})
public='b1ecd79b7de8a556fb30287780dd55cad926764c'
inherited=[]
for key,b in plan['helpers'].items():
 if b['path'].startswith(X+'/'):binding(P/b['path'],b)
 else:
  d=git('show',public+':'+safe(b['path']));assert len(d)==b['bytes'] and digest(d)==b['sha256']
  inherited.append({'kind':key,'public_commit':public,**b})
for key in ['parts_manifest','inventory']:
 b=plan['intake_transport'][key];d=git('show',public+':'+safe(b['path']))
 assert len(d)==b['bytes'] and digest(d)==b['sha256']
 inherited.append({'kind':key,'public_commit':public,**b})
assert git('ls-tree',public,'--',plan['intake_transport']['archive']['path'])==b''
assert not (P/plan['intake_transport']['delta_archive']['path']).exists()
pack=json.loads(raw(Q/'assets/delta_pack_receipt.json'))
assert pack['accepted_input']==accepted and pack['producer_sha256']==plan['helpers']['content_transport']['sha256']
assert pack['original_receipts_rewritten'] is False and pack['base_archive_modified'] is False
assert pack['delta_archive_sha256']==plan['intake_transport']['delta_archive']['sha256']
assert pack['delta_archive_bytes']==plan['intake_transport']['delta_archive']['bytes']==19444978
parts=json.loads(raw(Q/'assets/intake282_delta_parts/PARTS.json'))
assert parts['archive_sha256']==pack['delta_archive_sha256'] and parts['archive_bytes']==19444978 and len(parts['parts'])==5
assert sum(p['bytes'] for p in parts['parts'])==19444978
for i,b in enumerate(parts['parts']):
 assert b['index']==i and b['path']==f'part-{i:03d}.bin'
 binding(Q/'assets/intake282_delta_parts'/b['path'],b)
freeze=json.loads(raw(Q/'assets/freeze_receipt.json'))
assert freeze['source_commit']==commit and freeze['source_tree']==proof['source_tree']
assert freeze['source_plan_sha256']==proof['plan_sha256'] and freeze['bundle_sha256']==proof['source_bundle']['sha256']
bundle=P/proof['source_bundle']['path'];binding(bundle,proof['source_bundle'])
with bundle.open('rb') as f:
 header=[]
 for _ in range(20):
  line=f.readline()
  if line==b'\n':break
  header.append(line.decode().rstrip('\n'))
assert [x[1:].split(' ',1)[0] for x in header if x.startswith('-')]==[proof['base_commit']]
assert any(x.startswith(commit+' ') for x in header)
assert plan['proof']['endpoint_count']==34 and report['target_count']==34
wf_text=wf.decode()
assert '--controls "$GITHUB_WORKSPACE"' in wf_text
assert "assert os.environ['GITHUB_RUN_ATTEMPT']=='1'" in wf_text
assert 'contents: read' in wf_text and 'actions: read' in wf_text and 'persist-credentials: false' in wf_text
assert 'cancel-in-progress: false' in wf_text and 'if: always()' in wf_text
assert wf_text.count('timeout --signal=TERM --kill-after=10s 90s python3')==2
assert 'original282_recompiled=False,original282_replayed=False' in wf_text
out={'schema':'e8-native8-final-bound-file-and-binding-checks-v1','status':'PASS_METADATA_SOURCE_READ_ONLY','builder_report_sha256':sha(report_path),'payload_file_count':len(files),'payload_bytes':sum(x['bytes'] for x in files),'payload_files':files,'plan_sha256':sha(Q/'wrapper_plan.json'),'workflow_sha256':digest(wf),'source_commit':commit,'source_tree':proof['source_tree'],'source_plan_sha256':proof['plan_sha256'],'accepted_input':accepted,'frozen_input_metadata':input_checks,'frozen_target_sources':source_rows,'old_D2_source_intervals':len(oldranges),'old_D2_source_indices':9088,'pending_new_D2_source_indices':8000,'pending_new_D3_intervals':[[64,320],[78708,78964]],'gate_controls':controls,'inherited_public_bindings':inherited,'workflow_inverse_exact':True,'runtime_and_limits_unchanged':True,'base_transport_unchanged':True,'bundle_header':header,'new_part_files_hash_checked':5,'archive_reconstruction_or_unpacked':False,'old_payload_or_object_rescan':False,'builder_intake_compiler_checker_predicate_query_or_activation':False}
print(json.dumps(save('FILE_AND_BINDING_CHECKS.json',out)))

