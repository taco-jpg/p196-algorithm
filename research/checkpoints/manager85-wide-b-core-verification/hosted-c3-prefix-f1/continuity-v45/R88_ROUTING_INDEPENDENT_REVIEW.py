#!/usr/bin/env python3
"""Independent fixed-route source/data review; no native or host entry."""
import ast,base64,copy,gzip,hashlib,json,os,re,stat,time,traceback
from pathlib import Path,PurePosixPath
R=Path('/workspace/scratch/efe76f9f3d86/manager257_r88_routing_independent');S=Path('/dev/shm/manager257_r88_two_snapshot_routing_r1');P=R/'packet'
checks=[];rejects=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(x):return (json.dumps(x,sort_keys=True,indent=2)+'\n').encode()
def pin(p):
 b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':sha(b)}
def check(k,v):
 checks.append({'label':k,'pass':bool(v)})
 if not v:raise RuntimeError(k)
def save(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():check('unchanged_existing:'+str(p),p.read_bytes()==b)
 else:p.write_bytes(b)
 p.chmod(0o444);return pin(p)
def review():
 b=(S/'publication/COMPLETE_NARROW_ROUTING_LOSSLESS.json').read_bytes();check('published_custody',len(b)==1525155 and sha(b)=='5817b2f44d461cfd77aa2cf41d14f22e9f0182dc3cfb42d20f773d2df46e0e1f')
 w=json.loads(b);b=base64.b64decode(w['data'],validate=True);check('compressed_pin',len(b)==w['compression']['bytes'] and sha(b)==w['compression']['sha256']);b=gzip.decompress(b);check('decoded_pin',len(b)==11990882 and sha(b)=='2cae74e001ac3a0ca7d9d9971d189b7058edd264dc84e749bc434b1ee34747d1')
 d=json.loads(b);seen=set()
 for f in d['files']:
  v=f['content'].encode() if f['encoding'] in ('utf-8','utf8') else base64.b64decode(f['content'],validate=True);check('full_member:'+f['path'],len(v)==f['bytes'] and sha(v)==f['sha256'] and f['path'] not in seen);seen.add(f['path'])
 check('full_roster',len(seen)==55 and len(d['actual_input_locations'])==70)
 a=(S/'preimage/current_location_access.py').read_text();b=(S/'candidate/current_location_access.py').read_text();check('old_exact',sha(a.encode())=='d8eed98fb463320d2302baf5b4a903d186e8c919d56e60f8621cf3c354ab5b91');check('new_exact',sha(b.encode())=='5a6eed7fb1c0dd5f2c279e80f7600c48d033fa594108e86ab2135767a2f3fef3')
 groups=json.loads((S/'POSITIONED_SOURCE_DELTA.json').read_text())['groups'];t=b;check('four_groups',len(groups)==4)
 for g in reversed(groups):
  i=g['offset'];check('exact_inverse_span:'+g['label'],t[i:i+len(g['new'])]==g['new']);t=t[:i]+g['old']+t[i+len(g['new']):]
 check('whole_inverse',t==a)
 old={n.name:n for n in ast.parse(a).body if isinstance(n,ast.FunctionDef)};new={n.name:n for n in ast.parse(b).body if isinstance(n,ast.FunctionDef)};check('only_one_added_function',set(new)-set(old)=={'_failed_snapshot_current_aliases'} and set(old)<=set(new))
 for k,n in old.items():
  if k!='prepare_location_context':check('unchanged_function:'+k,ast.get_source_segment(a,n)==ast.get_source_segment(b,new[k]))
 ns={'hashlib':hashlib,'json':json,'re':re,'stat':stat,'Path':Path,'PurePosixPath':PurePosixPath};dep=S/'dependencies/validate_current_execution.py';names={'need','same','parse','exact_pin','canonical','unique'};nodes=[n for n in ast.parse(dep.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in names];check('six_original_parser_functions',len(nodes)==6);exec(compile(ast.Module(body=nodes,type_ignores=[]),str(dep),'exec'),ns)
 names={'exact_file','record','_failed_snapshot_current_aliases'};constants={'_FAILED_ATTEMPT','_FAILED_BEFORE','_FAILED_AFTER','_FAILED_RECOVERY_PIN'};nodes=[n for n in ast.parse(b).body if isinstance(n,ast.FunctionDef) and n.name in names or isinstance(n,ast.Assign) and any(isinstance(x,ast.Name) and x.id in constants for x in n.targets)];check('three_DATA_functions_four_constants_only',len(nodes)==7);exec(compile(ast.Module(body=nodes,type_ignores=[]),'reviewed_candidate','exec'),ns)
 recovery=save(P/'evidence/ORIGINAL_FAILED_SNAPSHOT_RECOVERY.json',(S/'actual_packet/evidence/ORIGINAL_FAILED_SNAPSHOT_RECOVERY.json').read_bytes());route={'schema':'manager257-r88-exact-two-restored-snapshot-copies-v1','original_archive_custody':recovery,'files':[],'historical_modes_established':False,'native_calls':0};originals={}
 for k in ['_FAILED_BEFORE','_FAILED_AFTER']:
  e=ns[k];src=S/'actual_packet/evidence/original_failed_snapshots'/Path(e['path']).name;st=src.stat();originals[str(src)]=(pin(src),[st.st_ino,st.st_mode,st.st_mtime_ns,st.st_ctime_ns]);cur=save(P/'evidence/original_failed_snapshots'/src.name,src.read_bytes());route['files'].append({'original':e,'current':cur,'historical_mode':None,'current_mode':0o444})
 raw=(S/'actual_packet/metadata/ORIGINAL_BEFORE_SNAPSHOT.json').read_bytes();check('exact_original_mode_snapshot',len(raw)==1688100 and sha(raw)=='42fa149bd5d046f485fc914fe7439b92405027149791eef7f8a9ac6e159828e3');rows={}
 for v in json.loads(raw)['inputs']:rows.setdefault(v['path'],[]).append(v)
 rp=save(P/'route.json',enc(route));aliases,provenance,pins=ns['_failed_snapshot_current_aliases'](str(P),rp,rows);check('exact_two_routes_four_pins',len(aliases)==2 and len(provenance)==2 and len(pins)==4)
 for i,e in enumerate(route['files']):
  check('exact_alias:'+str(i),aliases[i]=={'original_path':e['original']['path'],'current_path':e['current']['path'],'bytes':e['original']['bytes'],'sha256':e['original']['sha256'],'mode':0o444});check('honest_current_provenance:'+str(i),provenance[i]['historical_mode'] is None and provenance[i]['historical_mode_established'] is False and provenance[i]['current_copy']['digest_evidence']=='freshly_hashed' and provenance[i]['current_copy']['fingerprint'][3]==0o444)
 def reject(name,mutate,error,mode_rows=None):
  m=copy.deepcopy(route);mutate(m);mp=save(P/'models'/(name+'.json'),enc(m))
  try:ns['_failed_snapshot_current_aliases'](str(P),mp,rows if mode_rows is None else mode_rows)
  except Exception as exc:check('rejection:'+name,error in str(exc));rejects.append({'label':name,'model':mp,'actual_error':str(exc),'kind':'MUTATED_DATA_MODEL'})
  else:raise RuntimeError('Unexpected acceptance:'+name)
 reject('arbitrary_original',lambda m:m['files'][0]['original'].update(path='/other.json'),'ONLY_FIXED_BEFORE_AND_AFTER_METADATA_RECORDS')
 reject('third_record',lambda m:m['files'].append(m['files'][0]),'EXACT_TWO_RESTORED_FAILURE_SNAPSHOTS')
 reject('false_historical_mode',lambda m:m['files'][0].update(historical_mode=0o600),'HISTORICAL_MODE_UNKNOWN_CURRENT_COPY_READ_ONLY')
 reject('boolean_native',lambda m:m.update(native_calls=False),'EXACT_TWO_SNAPSHOT_ROUTE_NO_HISTORICAL_MODE_CLAIM')
 reject('other_custody',lambda m:m['original_archive_custody'].update(sha256='0'*64),'EXACT_ORIGINAL_SNAPSHOT_RECOVERY_CUSTODY')
 reject('other_current_path',lambda m:m['files'][0]['current'].update(path=str(P/'other.json')),'EXACT_OWNED_SNAPSHOT_COPY_PATH_AND_IDENTITY')
 known=copy.deepcopy(rows);known.setdefault(ns['_FAILED_BEFORE']['path'],[]).append(ns['_FAILED_BEFORE']);reject('known_historical_mode_exception',lambda m:None,'HISTORICAL_MODE_ABSENT_FROM_PINNED_ORIGINAL_SNAPSHOT',known)
 p=Path(route['files'][0]['current']['path']);p.chmod(0o644)
 try:reject('actual_writable_copy',lambda m:None,'CURRENT_ORIGINAL_MODE')
 finally:p.chmod(0o444)
 for name,initial in originals.items():
  p=Path(name);st=p.stat();check('original_untouched:'+p.name,initial==(pin(p),[st.st_ino,st.st_mode,st.st_mtime_ns,st.st_ctime_ns]))
 check('production_source_unchanged',Path('/workspace/scratch/efe76f9f3d86/manager257_r88_inactive_owner_transition/candidate257_v1/current_location_access.py').read_text()==a)
 return {'candidate':pin(S/'candidate/current_location_access.py'),'author_custody':pin(S/'publication/COMPLETE_NARROW_ROUTING_LOSSLESS.json'),'observations':provenance,'route':rp,'original_states':originals}
result={'schema':'manager257-r88-routing-independent-review-v1','native_calls':0,'host_admission_invoked':False,'full_historical_predicate_repeated':False,'input_runtime_payload_rehash_repeated':False,'mathematical_result_claimed':False,'remaining_original_records':10,'reviewer':pin(Path(__file__)),'started_at_ns':time.time_ns()}
try:result.update(evidence=review(),status='PASS_NARROW_SOURCE_DATA_NO_HOST_ADMISSION');code=0
except Exception as e:result.update(status='FAILED_INDEPENDENT_REVIEW',error=repr(e),traceback=traceback.format_exc());code=1
result.update(checks=checks,rejections=rejects,check_count=len(checks),rejection_count=len(rejects),finished_at_ns=time.time_ns(),exit_code=code);out=save(R/'ACTUAL_INDEPENDENT_RESULT.json',enc(result));print(json.dumps({'status':result['status'],'checks':len(checks),'rejects':len(rejects),'output':out,'error':result.get('error')}));raise SystemExit(code)
