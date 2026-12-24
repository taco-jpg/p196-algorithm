#!/usr/bin/env python3
"""Fixed first hosted target: unchanged group113,336 exact endpoints."""
import argparse,os,subprocess,types
from common import *
from hosted_identity import validate_identity,verify_hosted_inputs


def main():
 parser=argparse.ArgumentParser();parser.add_argument('--execution-file',type=Path,required=True);args=parser.parse_args()
 watches=verify_hosted_inputs();execution=validate_identity(args.execution_file,LOCAL)
 manifest=read_json(CONTROL/'controls_manifest.json')
 controller=BASE/'grouped/run_gate_hosted.py'
 assert sha(controller)==manifest['files']['controllers/grouped_controller_hosted.py.txt']['sha256']
 raw=controller.read_bytes();gate=types.ModuleType('exact_hosted_group_helper');gate.__file__=str(controller)
 exec(compile(raw,str(controller),'exec'),gate.__dict__)
 assert gate.MEMORY==3*1024**3 and gate.TIMEOUT==1200
 generation=read_json(BASE/'grouped/generation.json')
 row=next(r for r in generation['modules'] if r['module']==LOCAL)
 assert row['source_sha256']==LOCAL_SHA and len(row['endpoints'])==len(set(row['endpoints']))==336
 assert row['kind']=='local' and row['saved_ids']==list(range(19735,19848))
 source=BASE/'grouped'/row['path'];obj=source.with_suffix('.olean')
 folder=BASE/'grouped/logs'/LOCAL.rsplit('.',1)[1]
 assert not obj.exists() and not folder.exists(),'Fresh hosted target required; never replace previous evidence'
 report=gate.prepare(row,{'modules':[row]})
 inventory=read_json(CONTROL/'input_inventory.json')
 assert set(report['import_closure'])==set(inventory['group113_imports'])
 for module,binding in report['import_closure'].items():
  for role in ['source','object']:
   assert binding[role]==inventory['imports'][module][role]
 def add_evidence(value):
  if isinstance(value,list):
   for child in value:add_evidence(child)
  elif isinstance(value,dict):
   if {'path','sha256','bytes'}<=set(value):checked(value);watches.append(value)
   else:
    for child in value.values():add_evidence(child)
 add_evidence(report['import_closure'])
 audit=BASE/'grouped/audits'/('Hosted'+LOCAL.rsplit('.',1)[1]+'.lean')
 audit.parent.mkdir(parents=True,exist_ok=True)
 assert not audit.exists()
 audit.write_text('import '+LOCAL+'\n'+''.join('#check '+e+'\n#print axioms '+e+'\n' for e in row['endpoints']))
 watches.append(info(audit));watches.append(info(args.execution_file))
 dependency=BASE/'grouped/dependencies'/(LOCAL.rsplit('.',1)[1]+'.json')
 report.update(hosted_preparation_manifest=info(CONTROL/'controls_manifest.json'),frozen_metadata_and_evidence=watches,hosted_execution=execution)
 gate.save(dependency,report)
 gate.FROZEN_METADATA.update(generation=sha(BASE/'grouped/generation.json'),dependency=sha(dependency))
 original_frozen=gate.assert_frozen
 def frozen(r,d,expected_object=None):
  for pin in watches:checked(pin)
  assert validate_identity(args.execution_file,LOCAL)==execution
  original_frozen(r,d,expected_object)
 gate.assert_frozen=frozen;frozen(row,dependency)
 version=subprocess.check_output([str(gate.LEAN),'--version'],text=True).strip();assert '4.19.0' in version
 env=dict(os.environ);env['PATH']=str(gate.LEAN.parent)+os.pathsep+env['PATH'];env['LEAN_PATH']=str(gate.OVERLAY);env['LEAN_NUM_THREADS']='1'
 commands=[('compile',[str(gate.LEAN),'-j1','-s65536','-DwarningAsError=true','-o',str(obj),str(source)]),('replay',[str(gate.CHECKER),'--verbose',LOCAL]),('audit',[str(gate.LEAN),'-j1','-s65536','-DwarningAsError=true',str(audit)])]
 stages=[];compiled=None
 for stage,command in commands:
  assert validate_identity(args.execution_file,LOCAL)==execution
  receipt=gate.execute(row,stage,command,dependency,env,execution,audit if stage=='audit' else None,expected_object=compiled)
  if compiled is None:compiled=receipt['object_sha256']
  assert receipt['status']=='PASSED' and receipt['returncode']==0 and receipt['hosted_execution']==execution
  assert receipt['source_sha256']==LOCAL_SHA and receipt['object_sha256']==receipt['observed_object_sha256_after']==compiled
  assert receipt['address_space_limit_bytes']==3*1024**3 and receipt['stack_limit_bytes']==64*1024**2
  assert receipt['timeout_seconds']==1200
  stages.append(receipt)
 frozen(row,dependency,compiled)
 accepted={'schema':'p196-root23-grouped-acceptance-v1','status':'LEAN_KERNEL_CHECKED','module':LOCAL,'kind':'local','saved_ids':row['saved_ids'],'source_sha256':LOCAL_SHA,'object_sha256':compiled,'object_bytes':obj.stat().st_size,'generation_sha256':sha(BASE/'grouped/generation.json'),'dependency_manifest_sha256':sha(dependency),'endpoints':row['endpoints'],'endpoint_count':336,'allowed_axioms':sorted({x for v in stages[-1]['endpoint_axioms'].values() for x in v}),'stage_receipts':{r['stage']:sha(folder/(r['stage']+'.json')) for r in stages},'seconds':{r['stage']:r['seconds'] for r in stages},'lean_version':version,'execution_backend':'github_actions_isolated','hosted_execution':execution}
 gate.save(folder/'ACCEPTED.json',accepted)
 print(json.dumps({'status':'LEAN_KERNEL_CHECKED','module':LOCAL,'endpoint_count':336}))

if __name__=='__main__':main()
