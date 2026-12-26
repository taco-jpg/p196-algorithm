#!/usr/bin/env python3
"""Independent read-only check of the frozen first replay boundary."""
import ast, hashlib, json, pathlib, re
R=pathlib.Path('/workspace/scratch/41adaf5a294f')
G=R/'profile_rc_least_witness/official_gate'
PLAN='e1829364783888bdb399d4da56a652d0092f35e6da00bd45e3aafa1104ee66d3'
WRAPPER='910616907cc6184e67d84ae92873a1ca74bee5ab3076c7ee2a961baf048f4c92'
HELPER='6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
def digest(b): return hashlib.sha256(b).hexdigest()
def checked(p,h,n=None):
 b=p.read_bytes(); assert digest(b)==h,str(p)
 assert n is None or len(b)==n,str(p)
 return b
def rel(p):
 p=pathlib.Path(p); return str(p.relative_to(R)) if p.is_absolute() else str(p)
def main():
 p=json.loads(checked(G/'plan.json',PLAN))
 w=checked(G/'run_first_replay.py',WRAPPER).decode()
 t=checked(G/'run_first_replay.py.template','95606e74d00936f76f33d04f9c53a2b0cf02e5b266ea58b2a8639c19423d93b5').decode()
 assert t.count('__ACTUAL_PLAN_SHA__')==1 and t.replace('__ACTUAL_PLAN_SHA__',PLAN)==w
 checked(G/'replay_owned_module.py',HELPER)
 fr=json.loads(checked(G/'independent_freezer_review.json','75e9578a97dfbf86b614fdc3ca2530a3ba5c171b71511c854db6868d6a2101e0'))
 assert fr['status']=='PASS_PROFILE_RC_LEAST_OFFICIAL_FREEZER_TEMPLATE_SOURCE_REVIEW'
 f=json.loads(checked(G/'freeze_receipt.json','d5e1806859ae75c4425990219d20000cc5c2ff238f55a984af85acefa8546359'))
 assert f['plan_sha256']==PLAN and f['wrapper_sha256']==WRAPPER
 assert f['compiler_calls']==f['checker_calls']==0
 prep=json.loads(checked(G/'source_preparation.json','e84fac5fc6b49df7028a8193862e49d4db0532ff2e7a4ccb1e9067b94cd2d213'))
 for x in prep['files']: checked(G/x['path'],x['sha256'],x['bytes'])
 assert p['module_count']==1 and p['endpoint_count']==8 and len(p['modules'])==1
 assert p['accepted_import_module_count']==78 and not p['source_recompile']
 assert p['accepted_imports_compiled']==p['accepted_imports_replayed']==0
 assert p['per_step_seconds']==1200 and p['address_space_limit_bytes']==8*1024**3
 x=p['modules'][0]
 assert x['name']=='ProfileRcLeastWitness'
 assert x['source_sha256']=='91f37554364dc0207065cc1c323a62a199db8295fe5211718248b19f06d4da01'
 assert x['object_sha256']=='76385503c9ba6c86179c1f52acb352ae18d8e4dcba723d5e919ad1c6b76c9117'
 assert x['compile_receipt_sha256']=='8f5fde4588be5a25968b7abe91c455d91f42dee5ba6879094ad0e4d82cbd6f9a'
 assert not (R/x['object']).is_symlink()
 assert checked(R/x['object'],x['object_sha256'],383504)[:5]==b'olean'
 checked(R/x['source'],x['source_sha256'],14410)
 c=json.loads(checked(R/x['compile_receipt'],x['compile_receipt_sha256']))
 assert c['status']=='COMPILER_SUCCESS' and c['returncode']==0
 assert c['object_sha256']==x['object_sha256'] and c['source_sha256']==x['source_sha256']
 assert '-DwarningAsError=true' in c['command']
 assert c['protected_inputs_before']==c['protected_inputs_after'] and c['protected_inputs_unchanged']
 assert len(c['protected_inputs_before'])==237
 rev=json.loads(checked(R/'collector_reverse_correspondence/verification.json','7a3e06edd01f9f77114beb782e1e7776dacd6e0eb22d37903cd90a6eac968e8b'))
 inherited=dict(rev['accepted_module_pins']); assert len(inherited)==77
 for q in rev['modules']:
  assert q['module'] not in inherited
  inherited[q['module']]={'source':q['source_sha256'],'object':q['object_sha256']}
 assert len(inherited)==78 and inherited==p['accepted_module_pins']
 closure=dict(inherited); closure[x['module']]={'source':x['source_sha256'],'object':x['object_sha256']}
 assert len(closure)==79 and closure==p['closures'][x['name']]
 B=R/'anchored_successor_normalization/native/lean'; seen=set(); todo=[x['module']]
 while todo:
  m=todo.pop()
  if m in seen: continue
  assert m in closure; seen.add(m)
  sp=B.joinpath(*m.split('.')).with_suffix('.lean')
  checked(sp,closure[m]['source']); checked(sp.with_suffix('.olean'),closure[m]['object'])
  for line in sp.read_text().splitlines():
   if line.startswith('import '):
    todo.extend(q for q in line.split('--',1)[0].split()[1:] if q.startswith('P196.'))
 assert seen==set(closure) and len(p['files'])==812
 for name,pin in p['files'].items(): checked(R/name,pin['sha256'],pin['bytes'])
 ri=json.loads((R/'collector_reverse_correspondence/official_gate/invocations/ProfileCollectorReverse.json').read_bytes())
 assert ri['status']=='PASS' and ri['protected_before']==ri['protected_after']
 assert len(ri['protected_before'])==816
 for old in [c['protected_inputs_before'],ri['protected_before']]:
  for name,pin in old.items():
   key=rel(name); assert key in p['files'] and p['files'][key]['sha256']==pin,key
   checked(R/key,pin)
 # Only reviewed read-only function definitions are loaded; main/helper imports
 # and process invocation are deliberately excluded from this review program.
 parsed=ast.parse(w); names={'need','sha','_audit','source_scope','protected'}
 defs=[n for n in parsed.body if isinstance(n,ast.FunctionDef) and n.name in names]
 assert {n.name for n in defs}==names
 env={'json':json,'hashlib':hashlib,'pathlib':pathlib,'re':re,'ROOT':R,
  'D':R/'profile_rc_least_witness','A':R/'anchored_successor_normalization','G':G,'B':B,
  'T':R/'anchored_successor_normalization/toolchain/lean-4.19.0-linux',
  'C':R/'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'}
 for n in parsed.body:
  if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
   try: value=ast.literal_eval(n.value)
   except (ValueError,TypeError): continue
   env[n.targets[0].id]=value
 exec(compile(ast.Module(body=defs,type_ignores=[]),str(G/'run_first_replay.py'),'exec'),env)
 protected=env['protected'](p)
 endpoints=[x['namespace']+'.'+e for e in x['endpoints']]
 assert len(endpoints)==len(set(endpoints))==8
 source_audits=env['_audit']((R/x['compile_log']).read_bytes(),endpoints)
 assert not (G/'invocations/ProfileRcLeastWitness.json').exists()
 assert not list((G/'transport_kernel_verification/ProfileRcLeastWitness').glob('attempt_*'))
 result={'schema':'p196-root-rc-least-populated-boundary-review-v1',
  'status':'PASS_PROFILE_RC_LEAST_WITNESS_FIRST_REPLAY_SOURCE_REVIEW',
  'plan_sha256':PLAN,'wrapper_sha256':WRAPPER,'helper_sha256':HELPER,
  'exact_template_bindings':1,'frozen_plan_files':812,'actual_protected_entries':len(protected),
  'original_compile_protections_preserved':237,'original_reverse_protections_preserved':816,
  'module_count':1,'endpoint_count':8,'accepted_dependencies':78,'closure':79,
  'same_object_sha256':x['object_sha256'],'same_object_bytes':383504,
  'genuine_compile_receipt_sha256':x['compile_receipt_sha256'],
  'existing_compile_audits':source_audits,'reviewed_read_only_functions':sorted(names),
  'fresh_official_output_required':True,'per_step_seconds':1200,'address_space_limit_bytes':8*1024**3,
  'compiler_calls':0,'checker_calls':0,'helper_imports':0,'old_proof_replays':0,'solver_queries':0,
  'review_program_sha256':digest(pathlib.Path(__file__).read_bytes()),
  'limitations':['Execution-boundary review only; first same-object replay and imported axiom audits remain pending.'],
  'P196':'UNRESOLVED'}
 raw=(json.dumps(result,indent=2)+'\n').encode(); out=G/'independent_replay_review.json'
 with out.open('xb') as stream: stream.write(raw)
 print(json.dumps({'status':result['status'],'bytes':len(raw),'sha256':digest(raw),'protected_entries':len(protected)}))
if __name__=='__main__': main()
