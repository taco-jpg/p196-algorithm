"""Native629 data-only preparation. No provider or proof process is imported."""
from pathlib import Path
import copy, hashlib, json, re
BASE=Path(__file__).resolve().parents[2]
ROOT=BASE/'native629_ancestry61'
OLD=BASE/'native628'
INTAKE=BASE/'native628_original_intake'
PREFIX='research/checkpoints/ffba-left-tail-verified52/'
PROVIDER_PREFIX='original628-selected293-byte-provider-20261223'
CONTROL_PREFIX='native629-triple-sources-runtime-controls-20261223'
PREP_PREFIX='native629-author-preparation-20261223'
BRANCH='ci/ffba-triple-sources-repair629-20261223'
ARTIFACT_ID=17935010808
ARTIFACT_BYTES=934934469
ARTIFACT_SHA='e0eaf770eb414f56177a238140c9848a76e8745b5937f3d4f5e2db005df40d18'
ORIGINAL_RUN=52006601934
ORIGINAL_JOB=160798928169
ORIGINAL_HEAD='74fd252870e48417912254816dc6a3d3716a83a7'
MAIN_ROOT='p196_native628_target_pairs_remaining/lean'
RUNTIME_SUFFIX='p196_native628_original627_copy292/runtime/P196_Completion36_Runtime_51818078399.zip'
NEW_PROVIDER_WORK='p196_native629_original628_copy293'
NEW_TARGET_WORK='p196_native629_triple_sources_remaining'
DOWNLOAD_NAME='P196_Original628_52006601934.zip'
PAIR_BYTES=185330882
RUNTIME_BYTES=560416578
TOTAL_BYTES=745747460
CORE_SHA='2c40dde80a3452226d334774c4ce4d8ac962e450104249612ebf618f839fa2cb'
AUTHORITY_COMMIT='1a2dbb05dd62e7144a6ae48383cf6a992833db68'
def require(ok,message):
 if not ok: raise AssertionError(message)
def identity(value):
 raw=value.encode() if isinstance(value,str) else value
 return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
def text(path): return path.read_text(encoding='utf-8')
def js(value): return json.dumps(value,indent=2,ensure_ascii=False)+'\n'
def put(relative,value):
 path=ROOT/relative; require(ROOT in path.parents,'Preparation destination')
 path.parent.mkdir(parents=True,exist_ok=True)
 path.write_text(value if isinstance(value,str) else js(value),encoding='utf-8')
 return path
def read_json(path): return json.loads(text(path))
def literal_map(value,mapping):
 pattern='|'.join(re.escape(k) for k in sorted(mapping,key=len,reverse=True))
 return re.sub(pattern,lambda m:mapping[m.group(0)],value)
def integer_map(value,mapping):
 return re.sub(r'\b[0-9]+\b',lambda m:str(mapping[int(m.group())]) if int(m.group()) in mapping else m.group(),value)
def line_inverse(before,after):
 a=before.splitlines(keepends=True); b=after.splitlines(keepends=True)
 require(len(a)==len(b),'Line counts')
 edits=[{'line':i+1,'before':x,'after':y} for i,(x,y) in enumerate(zip(a,b)) if x!=y]
 forward=a[:]; reverse=b[:]
 for e in edits:
  require(forward[e['line']-1]==e['before'] and reverse[e['line']-1]==e['after'],'Line identity')
  forward[e['line']-1]=e['after']; reverse[e['line']-1]=e['before']
 require(''.join(forward)==after and ''.join(reverse)==before,'Whole inverse')
 return {'before':identity(before),'after':identity(after),'edits':edits,'forward_exact':True,'inverse_exact':True}
CORE_TEXT=text(INTAKE/'core628.json'); CORE=json.loads(CORE_TEXT)
require(identity(CORE_TEXT)['sha256']==CORE_SHA and CORE['accepted_count']==628,'Current628 core')
ACCEPTANCE_TEXT=text(INTAKE/'acceptance628.json'); ACCEPTANCE=json.loads(ACCEPTANCE_TEXT)
require(identity(ACCEPTANCE_TEXT)['sha256']=='b43d9e587d8da83bac170c0bf5414028ff0d2dd9f2032fca98966cceadf6b8f9','Current628 acceptance')
OLD_PLAN_TEXT=text(OLD/'controls/target_plan.json'); OLD_PLAN=json.loads(OLD_PLAN_TEXT)
OLD_SELECTED_TEXT=text(OLD/'provider/selected292_pairs.json'); OLD_SELECTED=json.loads(OLD_SELECTED_TEXT)
SCOPE_TEXT=text(BASE/'native629_root_inputs/ROOT_SCOPE.json'); SCOPE=json.loads(SCOPE_TEXT)
CLOSURE_TEXT=text(BASE/'native629_root_inputs/accepted293_closure.json'); CLOSURE=json.loads(CLOSURE_TEXT)
require(identity(CLOSURE_TEXT)['sha256']=='c3ba572e4c2874be022e0063fb66b53c5ab7d44a496a2a43ed00cfc6f24b012c','Exact Root closure')
PAIRS=CLOSURE['pairs']
require(SCOPE['base']==AUTHORITY_COMMIT and SCOPE['targets']==25 and SCOPE['audits']==105 and SCOPE['selected_pairs']==293,'Root fixed scope')
CANDIDATE=read_json(INTAKE/'root_candidate_binding.json')
require(CANDIDATE['candidate_verified'] and CANDIDATE['commit']==ORIGINAL_HEAD,'Executed628 candidate')
actual={r['path']:r for r in CANDIDATE['files']}
for section,prefix in [('provider','original627-selected292-byte-provider-20261223'),('controls','native628-target-pairs-runtime-controls-20261223')]:
 for p in sorted((OLD/section).rglob('*')):
  if not p.is_file() or '__pycache__' in p.parts: continue
  relative=p.relative_to(OLD/section).as_posix()
  entry=actual.get(PREFIX+prefix+'/'+relative)
  require(entry is not None and identity(p.read_bytes())=={k:entry[k] for k in ['bytes','sha256','git_blob']},'Actual executed628 binding:'+relative)
REPAIR=text(BASE/'triple_sources_repairf6/RootEightPhaseFortyThreeThreeTripleSources.lean')
require(identity(REPAIR)['sha256']=='2bd5d0260f88e7690934cca2d164ca5a6f58c41a1aa124ad3dc2f6a778558555','Current2bd5 source')
TARGETS=copy.deepcopy(OLD_PLAN['targets'][1:])
TARGETS[0].update(source_sha256=identity(REPAIR)['sha256'],source_git_blob=identity(REPAIR)['git_blob'],source_bytes=identity(REPAIR)['bytes'])
peer_config=ROOT/'preparation/repair_peer_binding.json'
REPAIR_PEER=read_json(peer_config) if peer_config.exists() else None
TARGETS[0]['source_review']={
 'status':'COMPLETE_INDEPENDENT_REPAIR_REVIEW_ATTACHED' if REPAIR_PEER else 'PENDING_INDEPENDENT_TAIL_REPAIR_REVIEW_BEFORE_SEAL',
 'path':'adopted_peers/target_01_repair_tail_peer.json',
 'new_gate_native_status':'PENDING_FIRST_EXECUTION_OF_REPAIRED_2BD5',
 'source_only_author_packet':identity((BASE/'triple_sources_repairf6/COMPLETE_AUTHOR_MAP.json').read_bytes()),
 'prior_full_source_review':copy.deepcopy(OLD_PLAN['targets'][1]['source_review']),
 'prior_failed_source':{'source_sha256':OLD_PLAN['targets'][1]['source_sha256'],'source_git_blob':OLD_PLAN['targets'][1]['source_git_blob'],'original_run':ORIGINAL_RUN,'position':2,'compile_status':'EXIT_1_EIGHTEEN_OMEGA_GOALS','checker_status':'UNSTARTED','accepted':False,'original_log':'PERMANENTLY_CLOSED_NO_REACQUISITION'}}
if REPAIR_PEER:
 report=text(BASE/REPAIR_PEER['report_relative'])
 require(identity(report)==REPAIR_PEER['report'],'Exact independent source peer')
 TARGETS[0]['source_review'].update(REPAIR_PEER['report'],checks=REPAIR_PEER['checks'],complete_report_read=True)
AUTHORITY={r['module']:{'ordinal':i+1,**r} for i,r in enumerate(CORE['pairs'])}
needed=set(); prior=set()
def visit(module):
 if not module.startswith('P196.') or module in needed: return
 require(module in AUTHORITY,'Missing accepted dependency:'+module)
 needed.add(module)
 for child in AUTHORITY[module]['imports']: visit(child)
for target in TARGETS:
 require(target['module'] not in AUTHORITY and target['module'] not in prior,'Accepted/duplicate target')
 for dep in target['direct_imports']:
  if dep not in prior: visit(dep)
 prior.add(target['module'])
derived=[r for r in AUTHORITY.values() if r['module'] in needed]
require(derived==PAIRS and CLOSURE['targets']==[t['module'] for t in TARGETS],'Exact independently derived Root293 closure')
require(len(TARGETS)==25 and len(PAIRS)==293 and sum(len(t['expected_audits']) for t in TARGETS)==105,'Fixed25/105/293')
require(TARGETS[1:]==OLD_PLAN['targets'][2:],'Literal old628 target3-26 records')
require(PAIRS[:-1]==read_json(OLD/'controls/accepted292_closure.json')['pairs'] and PAIRS[-1]['ordinal']==628,'Only accepted628 added')
SELECTED=copy.deepcopy(OLD_SELECTED)
for row in SELECTED:
 row['original_location']=MAIN_ROOT; row['provenance']='ORIGINAL628_SELECTED292_INPUT'
 for kind in ['source','object']:
  row[kind]['archive_suffix']=MAIN_ROOT+'/'+row[kind]['relative']
  row[kind]['original_absolute_path']='/home/runner/work/_temp/'+row[kind]['archive_suffix']
  row[kind]['full_archive_member']=None
success=ACCEPTANCE['successful_targets'][0]
new_pair={**PAIRS[-1],'original_location':MAIN_ROOT,'provenance':'ORIGINAL628_ACCEPTED_PREFIX_TARGET'}
for kind,extension,size in [('source','.lean',OLD_PLAN['targets'][0]['source_bytes']),('object','.olean',success['object_bytes'])]:
 relative=new_pair['module'].replace('.','/')+extension; suffix=MAIN_ROOT+'/'+relative
 new_pair[kind]={'relative':relative,'original_absolute_path':'/home/runner/work/_temp/'+suffix,'archive_suffix':suffix,'full_archive_member':None,'bytes':size,'sha256':new_pair[kind+'_sha256'],'mode':'0444'}
require(new_pair['source']['original_absolute_path']==success['original_builder_result']['source'] and new_pair['object']['original_absolute_path']==success['object_path'],'Exact original628 byte paths')
SELECTED.append(new_pair)
require(sum(r['source']['bytes']+r['object']['bytes'] for r in SELECTED)==PAIR_BYTES,'Exact selected proof bytes')
require(ARTIFACT_BYTES+TOTAL_BYTES+64*1024*1024==SCOPE['minimum_disk_free'],'Exact Root transport disk bound')
