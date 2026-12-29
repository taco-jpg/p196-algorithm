from pathlib import Path
import importlib.util,json,os,sys,fcntl,traceback
ROOT=Path('/workspace/scratch/p196-2fda-cp161-recovery')
spec=importlib.util.spec_from_file_location('prior_driver',ROOT/'native-carry-frame001-driver.py')
d=importlib.util.module_from_spec(spec);spec.loader.exec_module(d)
original=ROOT/'native-carry-frame001'
old=json.loads((original/'result.json').read_bytes());plan=json.loads((original/'plan.json').read_bytes())
assert old['status']=='FAILED_REPLAY' and old['stages'][0]['status']=='passed'
assert old['object']['blob']=='4be4bd76a296cedc984b6cd5d47ba71d0a30d886'
assert 'does not exist' in (original/'official-replay.log').read_text()
obj=original/(d.MODULE.split('.')[-1]+'.olean')
assert d.pin(obj.read_bytes())==old['object']
d.RUN=ROOT/'native-carry-frame001-replay-recovery01'
assert not d.RUN.exists();d.RUN.mkdir()
state={'schema':'p196.cp161.same-object-replay-search-path-recovery.v1','status':'RUNNING','module':d.MODULE,'source':old['source'],'object':old['object'],'original_failed_gate':d.pin((original/'result.json').read_bytes()),'reused_original_strict':old['stages'][0],'driver':d.pin(Path(__file__).read_bytes()),'cause':'Checker could not resolve a parent in the first of two search roots. This continuation supplies one exact unified library root. The strictly compiled object is reused unchanged.','new_strict_builds':0,'new_object_encodings':0,'accepted_parent_replays':0,'accepted_parent_builds':0,'stages':[],'decimal196_resolved':False}
d.save('result.json',state)
try:
 man=json.loads((ROOT/'parent-identities-carry-frame.json').read_bytes())
 for row in man['rows']:
  p=ROOT/'carry-frame-parents/lib'/(row['module'].replace('.','/')+'.olean')
  q=d.LIB/(row['module'].replace('.','/')+'.olean')
  assert d.pin(p.read_bytes())==row['object']
  q.parent.mkdir(parents=True,exist_ok=True)
  if q.exists():assert d.pin(q.read_bytes())==row['object']
  else:os.link(p,q)
 d.ENV['LEAN_PATH']=str(d.LIB)
 state['corrected_LEAN_PATH']=d.ENV['LEAN_PATH'];state['same_raw_parent_hardlinks']=85
 d.save('result.json',state)
 replay=d.stage('official-replay',[d.CHECKER['path'],d.MODULE]);state['stages'].append(replay);d.save('result.json',state)
 if replay['status']!='passed':raise RuntimeError('Replay did not pass')
 assert d.pin(obj.read_bytes())==old['object']
 audit=d.RUN/'ImportedAudit.lean'
 audit.write_text('import '+d.MODULE+'\n'+''.join('#check @'+n+'\n#print axioms '+n+'\n' for n in old['endpoints']))
 audit.chmod(0o444)
 a=d.stage('imported-audit',[d.COMPILER['path'],'-j1','-DwarningAsError=true',str(audit)])
 state['stages'].append(a);d.save('result.json',state)
 if a['status']!='passed':raise RuntimeError('Imported audit did not pass')
 state['imported_axioms']=d.axioms(Path(a['log']),old['endpoints'])
 assert state['imported_axioms']==old['build_axioms']
 assert d.pin(obj.read_bytes())==old['object']
 dest=d.LIB/(d.MODULE.replace('.','/')+'.olean');assert d.pin(dest.read_bytes())==old['object']
 state['same_object_unchanged']=True;state['endpoints']=old['endpoints'];state['status']='PASSED'
except BaseException as e:
 state['status']='FAILED';state['original_exception']={'type':type(e).__name__,'message':str(e),'traceback':traceback.format_exc()}
finally:
 errors=[]
 for name,expected in plan['input_files'].items():
  try:
   if d.pin(Path(name).read_bytes())!=expected:errors.append({'path':name,'error':'identity mismatch'})
  except BaseException as e:errors.append({'path':name,'error':str(e)})
 for p,expected in [(d.SOURCES/(d.MODULE.replace('.','/')+'.lean'),old['source']),(obj,old['object'])]:
  try:
   if d.pin(p.read_bytes())!=expected:errors.append({'path':str(p),'error':'identity mismatch'})
  except BaseException as e:errors.append({'path':str(p),'error':str(e)})
 state['terminal_identity_errors']=errors;state['input_files_unchanged']=not errors
 if errors:state['previous_status']=state['status'];state['status']='FAILED_TERMINAL_IDENTITY'
 d.save('result.json',state)
 print(json.dumps({'status':state['status'],'source':state['source'],'object':state['object'],'stages':[{k:s[k] for k in ('name','status','exit_code','elapsed_seconds')} for s in state['stages']],'input_files_unchanged':state['input_files_unchanged']}))
sys.exit(0 if state['status']=='PASSED' else 1)
