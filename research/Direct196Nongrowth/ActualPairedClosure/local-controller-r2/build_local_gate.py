#!/usr/bin/env python3
"""Root-owned Actual20 R2 local preparation; never invokes Lean or checker."""
import argparse,ast,copy,hashlib,importlib.util,json,os,pathlib,shutil,sys
sys.dont_write_bytecode=True
BASE=pathlib.Path('/workspace/scratch/ab208c869d0b')
TASK=BASE/'research_cache/actual20_r2_local'
PACKET_PIN={'bytes':62158,'sha256':'0c9338f832efc6c0679005f0501a43e79d09fdc1caa1c04d00b7a2fb98ecc346','git_blob':'577de10fea384c26646ba58b6433158425bfa1cb'}
REVIEW_PIN={'bytes':20371,'sha256':'ef869acaef990a7ce0990efb8541cf98af5a507b7c7ad92a2d6cdaf6d22c60d7','git_blob':'192f31c5ed9177fe6d4f2ed96efdebcfc243130f'}
def pin(raw):
 if isinstance(raw,str):raw=raw.encode()
 return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
def dump(x):return (json.dumps(x,indent=2,ensure_ascii=False)+'\n').encode()
def core(x):return {k:x[k] for k in ['bytes','sha256','git_blob']}
def loadmod(name,path):
 spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);sys.modules[name]=m;spec.loader.exec_module(m);return m
def funcs(s):return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
def assignment(s,name,value):
 n=next(n for n in ast.parse(s).body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in n.targets))
 lines=s.splitlines(keepends=True);old=''.join(lines[n.lineno-1:n.end_lineno]);new=name+' = '+repr(value)+'\n'
 return ''.join(lines[:n.lineno-1])+new+''.join(lines[n.end_lineno:]),old,new
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--output',type=pathlib.Path,required=True);a=ap.parse_args()
 out=a.output.absolute();assert not out.exists();out.mkdir(parents=True)
 original=BASE/'original_artifacts/actual20_r1_original_full';src=original/'packet';payload=out/'payload';payload.mkdir()
 checks=[];recipes=[]
 def check(name,ok,evidence=None):
  row={'name':name,'passed':bool(ok)}
  if evidence is not None:row['evidence']=evidence
  checks.append(row)
  if not ok:raise ValueError(name)
 def edit(s,before,after,count=1):
  check('Exact driver occurrence '+before[:65],s.count(before)==count)
  result=s.replace(before,after);check('Exact driver inverse '+before[:65],result.replace(after,before)==s)
  recipes.append({'file':'actual_paired_gate.py','before':before,'after':after,'count':count});return result
 raw=(TASK/'WIDTH_SOURCE_PACKET.json').read_bytes();p=json.loads(raw)
 review=(TASK/'INDEPENDENT_WIDTH_REVIEW.json').read_bytes();check('Exact genuine source packet',pin(raw)==PACKET_PIN);check('Exact independent source review',pin(review)==REVIEW_PIN)
 oldmanifest_raw=(src/'payload_manifest.json').read_bytes();oldmanifest=json.loads(oldmanifest_raw);oldcontrol=(src/'control.json').read_bytes()
 check('Actual original control reproduces R1 model',oldcontrol==(BASE/'research_cache/actual20_r1_controller/build_v1/PREPARED_CONTROL.json').read_bytes())
 check('Original strict196 bodies',len(oldmanifest['files'])==196)
 for name,expected in oldmanifest['files'].items():
  f=src/name;check('Original payload '+name,pin(f.read_bytes())==core(expected));dest=payload/name;dest.parent.mkdir(parents=True,exist_ok=True)
  if f.suffix in {'.olean','.trace'}:
   try:os.link(f,dest)
   except OSError:shutil.copyfile(f,dest)
  else:shutil.copyfile(f,dest)
 history=out/'history';history.mkdir()
 for name in ['frozen_input_binding.py','actual_paired_gate.py','provenance/NEW20_FULL22_PLAN.json','provenance/BUNDLE_ORIGIN.json','payload_manifest.json','control.json']:
  dest=history/name;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src/name,dest)
 planraw=(payload/'provenance/NEW20_FULL22_PLAN.json').read_bytes();plan=json.loads(planraw);origin=json.loads((payload/'provenance/BUNDLE_ORIGIN.json').read_bytes())
 mapping=copy.deepcopy(plan['source_revision']['source_bindings'])
 for change in p['changes']:
  name=change['file'];stem=name.split('/')[1];module='P196.Direct196Nongrowth.'+stem;old=(payload/name).read_bytes();new=p['current_sources'][name]['content'].encode()
  check('Exact old/current repaired source '+stem,pin(old)==change['old'] and pin(new)==change['current'])
  inverse=new.decode()
  for patch in reversed(change['patches']):inverse=inverse.replace(patch['after'],patch['before'])
  check('Whole source inverse '+stem,inverse.encode()==old)
  dest=history/name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(old);(payload/name).write_bytes(new)
  source_path='research/Direct196Nongrowth/ActualPairedClosure/source-repair-r2/'+stem+'.lean.txt'
  current={**change['current'],'ref':'bf1a113a98a4e93885b6c805819b7da0e41bd261','path':source_path}
  mapping[module]['prior_r1_current']=copy.deepcopy(mapping[module]['current']);mapping[module]['current']=current
  for row in plan['modules']:
   if row['module']==module:row['source']=current;row['selected_source_authority']={'ref':current['ref'],'path':current['path']}
  origin['files'][name]=change['current']
 revision={'schema':'p196-actual20-r2-width-source-authority-v1','owner':'bf1a113a98a4e93885b6c805819b7da0e41bd261','source_packet':PACKET_PIN,'source_packet_text':raw.decode(),'independent_review':REVIEW_PIN,'independent_review_text':review.decode(),'previous_r1_plan':pin(planraw),'original_failure':p['previous_original'],'original_archive':p['original_archive'],'changes':p['changes'],'location_policy':'Two current R2 source files bind genuine bf1a113a source-repair-r2 paths. Original and R1 locations remain literal history; other18 current source owners are unchanged.','native_processes':0}
 plan['source_revision']['r2_width_repair']=revision;plan['source_revision']['source_bindings']=mapping
 origin['source_revision']['source_bindings']=mapping;origin['source_revision']['r2_width_repair']={k:v for k,v in revision.items() if k not in ['source_packet_text','independent_review_text']}
 planraw=dump(plan);planpin=pin(planraw);(payload/'provenance/NEW20_FULL22_PLAN.json').write_bytes(planraw)
 origin['new_plan']=planpin;origin['files']['NEW20_FULL22_PLAN.json']=planpin;(payload/'provenance/BUNDLE_ORIGIN.json').write_bytes(dump(origin))
 oldbinding=(payload/'frozen_input_binding.py').read_text();binding=oldbinding
 for name,value in [('PLAN_PIN',planpin),('CURRENT_SOURCE_BINDINGS',mapping),('BRANCH','LOCAL_ROOT_ONLY_ACTUAL20_R2')]:
  binding,before,after=assignment(binding,name,value);recipes.append({'file':'frozen_input_binding.py','before':before,'after':after,'count':1})
 check('Every binding function body unchanged',funcs(oldbinding)==funcs(binding));(payload/'frozen_input_binding.py').write_text(binding)
 olddriver=(payload/'actual_paired_gate.py').read_text();driver=olddriver
 driver=edit(driver,'    parser.add_argument("--prepare-only", action="store_true")','    mode = parser.add_mutually_exclusive_group(required=True)\n    mode.add_argument("--prepare-only", action="store_true")\n    mode.add_argument("--execute-local", action="store_true")')
 before='        h.require(os.environ.get("GITHUB_ACTIONS") == "true"\n                  and os.environ.get("GITHUB_REF_NAME") == BRANCH,\n                  "Only assigned isolated hosted execution is allowed")\n        rt = Path("/workspace/scratch/ffba608bf883/native_runtime")\n        args.compiler = rt / "runtime/toolchain/bin/lean"\n        args.checker = rt / "runtime/checker/.lake/build/bin/lean4checker"\n        args.runtime_receipt = rt / "export_evidence/export_receipt.json"'
 after='        h.require(args.execute_local, "Explicit Root-owned local execution required")\n        rt = Path("/workspace/scratch/ab208c869d0b/runtime_recovery/runtime36")\n        args.compiler = rt / "lean4/bin/lean"\n        args.checker = rt / "checker/.lake/build/bin/lean4checker"\n        args.runtime_receipt = Path("/workspace/scratch/ab208c869d0b/original_artifacts/actual20_r1_original_full/runtime-provenance/export_receipt.json")'
 driver=edit(driver,before,after)
 driver=edit(driver,'"source_commit": os.environ.get("GITHUB_SHA"),','"source_commit": None, "execution_environment": "ROOT_OWNED_LOCAL", "local_attempt": output.name,',4)
 driver=edit(driver,'"workflow_run": os.environ.get("GITHUB_RUN_ID"),','"workflow_run": None,',4)
 driver=edit(driver,'"Root-exclusive one ZIP artifact; no console binary export"','"Root-exclusive local output archival; no provider acquisition"')
 def native(s):return s[s.index('            records.append(h.run_stage("compile",'):s.index('            axioms = h.parse_axioms')]
 check('Entire compile/replay/audit invocation block unchanged',native(driver)==native(olddriver),pin(native(driver)))
 check('No compiler/checker version process added','--version' not in driver)
 (payload/'actual_paired_gate.py').write_text(driver)
 for name in ['successor_gate.py','prepare_actual_paired.py','lean_source.py','consumer_runtime_hydrate.py','archive_inventory.py','save_job_outcomes.py','workflow.template.yml','history/physical_four_gate.py']:
  check('Whole inherited file unchanged '+name,(payload/name).read_bytes()==(src/name).read_bytes())
 for row in plan['modules']:
  stem=row['module'].split('.')[-1]
  for filename in ['ImportedAudit.lean.txt','ENDPOINTS.json']:
   rel='targets/'+stem+'/'+filename;check('Whole type metadata unchanged '+rel,(payload/rel).read_bytes()==(src/rel).read_bytes())
 manifest=copy.deepcopy(oldmanifest)
 for name in manifest['files']:manifest['files'][name]=pin((payload/name).read_bytes())
 manifest_raw=dump(manifest);(payload/'payload_manifest.json').write_bytes(manifest_raw)
 sys.path.insert(0,str(payload));binding=loadmod('frozen_input_binding',payload/'frozen_input_binding.py')
 parsed,checked_raw=binding.validate_payload(payload,pin(manifest_raw)['sha256'])
 context=binding.read_context(payload);rows,selected,validation=binding.validate_texts(payload,context)
 actual=binding.actual_copy_receipt(payload,context,selected)
 control,generated=binding.prepare_model(payload,parsed,checked_raw,context,rows,selected,validation)
 check('Actual119 accepted files equal original selection',actual==binding.expected_copy_receipt(context,selected) and len(selected)==119)
 check('Exact20/full22/old57/closure77',len(rows)==20 and sum(x['full_endpoint_count'] for x in rows)==22 and len(control['dependencies'])==57 and control['scope']['project_closure']==77)
 check('Old native counts remain0',control['dependency_compilations']==control['dependency_replays']==control['dependency_audits']==0)
 control_raw=binding.dumps(control);(out/'PREPARED_CONTROL.json').write_bytes(control_raw)
 prepare=loadmod('actual20_r2_data_preparer',payload/'prepare_actual_paired.py')
 receipt=prepare.prepare(payload,out/'packet',pin(manifest_raw)['sha256'],pin(control_raw)['sha256'])
 (out/'PREPARATION_RECEIPT.json').write_bytes(dump(receipt))
 check('Actual data-only preparation copies119 files',receipt['actual_selected_old_files_hashed_and_copied']==119 and receipt['native_processes']==0)
 helper=loadmod('actual20_r2_unchanged_helper',payload/'successor_gate.py')
 rt=BASE/'runtime_recovery/runtime36';runtime_args=argparse.Namespace(compiler=rt/'lean4/bin/lean',checker=rt/'checker/.lake/build/bin/lean4checker',runtime_receipt=original/'runtime-provenance/export_receipt.json')
 helper.validate_runtime(runtime_args,control)
 check('Restored executables match exact1778 runtime pins',helper.digest(runtime_args.compiler)==control['runtime']['lean_sha256'] and helper.digest(runtime_args.checker)==control['runtime']['checker_sha256'])
 restoration=json.loads((BASE/'runtime_recovery/RUNTIME36_RESTORATION.json').read_bytes())
 check('Root recorded all5116 packaged runtime entries',restoration['entry_count']==restoration['validated_entries']==5116 and restoration['runtime_binary_executions']==0)
 check('Exact8GiB/1200s/j1 limits',control['limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'jobs':1} and helper.MEMORY==8589934592 and helper.SECONDS==1200)
 gate=loadmod('actual20_r2_local_gate',payload/'actual_paired_gate.py');oldargv=sys.argv[:]
 try:
  sys.argv=[str(payload/'actual_paired_gate.py'),'--packet',str(out/'packet'),'--expected-control',pin(control_raw)['sha256'],'--output',str(out/'preflight'),'--prepare-only']
  check('Complete production prepare-only path succeeds',gate.main()==0)
 finally:sys.argv=oldargv
 preflight=json.loads((out/'preflight/result.json').read_bytes())
 check('Preflight is native0 and not acceptance',preflight['native_processes']==0 and preflight['accepted_modules']==[] and preflight['new_acceptance'] is False)
 check('All20 new objects absent before Root execution',all(not (out/'packet/work'/pathlib.Path(*m.split('.'))).with_suffix('.olean').exists() for m in plan['new_order']))
 check('Unchanged helper native counter0',helper.NATIVE_PROCESSES==0)
 delta={'schema':'p196-actual20-r2-local-controller-delta-v1','exact_recipes':recipes,'source_changes':p['changes'],'source_packet':PACKET_PIN,'source_review':REVIEW_PIN,'old_control':pin(oldcontrol),'current_control':pin(control_raw),'old_manifest':pin(oldmanifest_raw),'current_manifest':pin(manifest_raw),'native_block':pin(native(driver)),'all_binding_functions_unchanged':True,'whole_successor_helper_unchanged':True,'strict_payload_files':197,'source_location_policy':revision['location_policy'],'original_run':p['previous_original'],'original_archive':p['original_archive']}
 (out/'CONTROLLER_DELTA.json').write_bytes(dump(delta))
 command=[sys.executable,str(out/'packet/actual_paired_gate.py'),'--packet',str(out/'packet'),'--expected-control',pin(control_raw)['sha256'],'--output',str(out/'native-attempt-1'),'--execute-local']
 launch={'schema':'p196-root-local-native-handoff-v1','status':'PREPARED_ONLY_NATIVE_NOT_EXECUTED','command':command,'scope':control['scope'],'control':pin(control_raw),'manifest':pin(manifest_raw),'source_packet':PACKET_PIN,'source_review':REVIEW_PIN,'runtime_root':str(rt),'original_runtime_receipt':pin((original/'runtime-provenance/export_receipt.json').read_bytes()),'restored_runtime':restoration,'execution_owner':'Root','source_commit':None,'workflow_run':None,'candidate_ref_actions':0,'native_processes':0,'provider_original_requests':0}
 (out/'ROOT_NATIVE_HANDOFF.json').write_bytes(dump(launch))
 report={'schema':'p196-actual20-r2-local-preparation-report-v1','status':'PASS_DATA_ONLY_ACTUAL_OLD_COPY_PREPARE_ONLY','check_count':len(checks),'checks':checks,'scope':control['scope'],'current_control':pin(control_raw),'manifest':pin(manifest_raw),'source_review':REVIEW_PIN,'runtime_executables_checked_without_execution':True,'old_selected_files_actually_hashed_and_copied':119,'native_processes':0,'provider_original_requests':0,'new_acceptance':False}
 (out/'LOCAL_PREPARATION_REPORT.json').write_bytes(dump(report))
 print(json.dumps({'status':report['status'],'checks':len(checks),'control':pin(control_raw),'report':pin(dump(report)),'handoff':pin(dump(launch)),'native_processes':0}))

if __name__=='__main__':main()
