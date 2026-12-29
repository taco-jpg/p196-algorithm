#!/usr/bin/env python3
"""Assemble three disjoint proof jobs without modifying the native driver."""
from pathlib import Path
import ast,copy,hashlib,json,yaml
R=Path('/tmp/p196-2fda-cp162-hosted')
data=json.loads((R/'parallel-controls-input.json').read_text())['controls']
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def exact(path,p):
 b=path.read_bytes();assert pin(b)=={k:p[k] for k in ('blob','sha256','bytes')};return b
raw=exact(R/'hosted053_workflow.yml',data['original_workflow'])
original=yaml.safe_load(raw)
w=copy.deepcopy(original)
w['name']='P196 CP162 independent native batches 053 to 055'
base=original['jobs']['native']
start=next(i for i,s in enumerate(base['steps']) if s.get('name','').startswith('Native gates '))
tail=next(i for i,s in enumerate(base['steps']) if s.get('name')=='Report all original target outcomes')
native_template=base['steps'][start]
upload_template=base['steps'][start+1]
def compact(v):return json.dumps(v,separators=(',',':'))
for n in ('054','055'):
 cfg=json.loads(exact(R/('hosted'+n+'-inputs.json'),data['config_pins'][n]))
 exact(R/('hosted'+n+'_export.py'),data['exporter_pins'][n])
 job=copy.deepcopy(base)
 job['env']['P196_PACKET']=base['env']['P196_PACKET']+'/parallel'+n
 steps=copy.deepcopy(base['steps'][:start])
 for step in steps:
  if step.get('name')=='Preserve exact controls and check syntax':
   run=step['run']
   old_input=compact(data['config_pins']['053']);new_input=compact(data['config_pins'][n])
   old_exp=compact(data['exporter_pins']['053']);new_exp=compact(data['exporter_pins'][n])
   assert run.count(old_input)==1 and run.count(old_exp)==1
   run=run.replace(old_input,new_input).replace(old_exp,new_exp).replace('hosted053_export.py','hosted'+n+'_export.py')
   step['run']=run
 for target in cfg['targets']:
  s=copy.deepcopy(native_template);s['name']='Native gates '+target['key']
  s['run']='python3 "$P196_PACKET/native162_driver.py" target '+target['key']
  steps.append(s)
  s=copy.deepcopy(upload_template);s['name']='Preserve original '+target['key']+' outcome'
  s['with']['name']='p196-2fda-native162-'+target['key']+'-${{ github.run_id }}-${{ github.run_attempt }}'
  s['with']['path']='${{ runner.temp }}/p196-2fda-native162/evidence/'+target['key']
  steps.append(s)
 end=copy.deepcopy(base['steps'][tail:])
 for s in end:
  if s.get('name')=='Verify complete native evidence and export each new object once':
   s['run']=s['run'].replace('hosted053_export.py','hosted'+n+'_export.py')
  if s.get('uses')=='actions/upload-artifact@v4':
   s['with']['path']=s['with']['path'].replace('p196-hosted053-export','p196-hosted'+n+'-export')
 steps.extend(end)
 for s in steps:
  if s.get('uses')=='actions/upload-artifact@v4':
   old_name=s['with']['name'];assert old_name.startswith('p196-2fda-native162-')
   s['with']['name']=old_name.replace('p196-2fda-native162-','p196-2fda-native162-b'+n+'-',1)
 job['steps']=steps
 w['jobs']['native'+n]=job
assert w['jobs']['native']==base
assert w['permissions']==original['permissions'] and w['concurrency']==original['concurrency']
all_targets=[t for n in ('053','054','055') for t in data['source_targets'][n]]
assert len(all_targets)==57
assert len({t['module'] for t in all_targets})==57 and len({t['source']['blob'] for t in all_targets})==57
names=[]
for name,job in w['jobs'].items():
 assert job['runs-on']==base['runs-on'] and job['timeout-minutes']==base['timeout-minutes']
 assert job['steps'][1]==base['steps'][1]
 assert job['steps'][3:7]==base['steps'][3:7]
 for s in job['steps']:
  if s.get('uses')=='actions/upload-artifact@v4':names.append(s['with']['name'])
  if s.get('run','').startswith('python3 - <<'):
   code=s['run'].split("\n",1)[1].split("\nPY",1)[0];ast.parse(code)
assert len(names)==len(set(names))
class Dumper(yaml.SafeDumper):pass
def string(dumper,s):
 return dumper.represent_scalar('tag:yaml.org,2002:str',s,style='|' if '\n' in s else None)
Dumper.add_representer(str,string)
out=yaml.dump(w,Dumper=Dumper,sort_keys=False,allow_unicode=True,width=1000).encode()
assert yaml.safe_load(out)==w
(R/'parallel-native053-055.yml').write_bytes(out)
report={'schema':'p196.parallel-native053-055.control-review.v1','status':'SOURCE_CONTROLS_READY_NOT_LAUNCHED','original_workflow':data['original_workflow'],'workflow':pin(out),'configurations':data['config_pins'],'exporters':data['exporter_pins'],'driver':data['unchanged_driver'],'bootstrap':data['unchanged_bootstrap'],'dedup':data['unchanged_dedup'],'jobs':list(w['jobs']),'original053_job_semantically_exact':True,'all_current_source_modules_disjoint':True,'all_current_source_blobs_disjoint':True,'accepted_provider_pairs_per_isolated_job':335,'provider_compilations':0,'provider_replays':0,'original_native_limits_unchanged':True,'original_guard_per_job_unchanged':True,'verification_function_in_each_exporter_unchanged':True,'unique_artifact_names':len(names),'source_counts':data['source_counts'],'quota_reset_unix_seconds':data['quota_reset_unix_seconds'],'launch_before_reset':False,'source_execution_in_controls_review':0,'actual196_resolved':False,'qualifications':['Three separate hosted runners verify disjoint new target modules; they only restore the same already accepted dependencies.','Original053 source/native job is unchanged; its prior failed run executed no Lean.','054 has thirteen fresh modules;055 has five disclosed lost-evidence reconstructions and29 fresh sources.','Existing duplicate guard, tool identities, strict compilation, official same-object checker and full imported axiom audit are unchanged.','No ref update, native subprocess, object encoding, or workflow dispatch occurs in this helper.']}
(R/'parallel-native053-055-control-review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'workflow':report['workflow'],'jobs':report['jobs'],'targets':len(all_targets),'artifact_names':len(names),'native_invocations':0}))
