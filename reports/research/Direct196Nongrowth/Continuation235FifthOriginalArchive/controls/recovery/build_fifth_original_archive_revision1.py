#!/usr/bin/env python3
"""Stream the selected completed originals; DATA only, no native/provider/ref action."""
import argparse,hashlib,json,zipfile
from pathlib import Path
R=Path('/workspace/scratch/ab208c869d0b');D=R/'recovery/fifth_original_archive/revision1'
PARENT='40b505077ce9d853f6635181974812e5f8470a58'
TREE='d4ffbfbd18767fa2075216a7e07378954ccfb774'
NAME='P196_Odd_Return_and_Paired_Exit_Fifth_Originals_2026-12-24.zip'
RUNS=[
 ('odd_one_ten_r1_attempt2','odd_one_ten_corridor_native/attempt2',[0,0,0]),
 ('paired_prefix_exit_attempt1','paired_prefix_exit_native/attempt1',[0,0,0]),
 ('odd_terminal_departures_attempt1','odd_terminal_departures_native/attempt1',[0,0,0]),
 ('paired_stop_three_room_attempt1','paired_stop_three_room_native/attempt1',[0,0,0]),
 ('actual_paired_exit_attempt2_failed','actual_mirrored_paired_exit_native/attempt2',[0,0,124]),
 ('actual_paired_exit_audit_continuation2','actual_mirrored_paired_exit_native/audit_continuation2',[0,0,0]),
 ('seven_eleven_finite_attempt1_failed','seven_eleven_finite_corridor_native/attempt1',[0,0,124]),
 ('seven_eleven_finite_audit_continuation2_failed','seven_eleven_finite_corridor_native/audit_continuation2',[0,0,-9]),
 ('actual_paired_terminal_attempt1','actual_paired_terminal_native/attempt1',[0,0,0])]
SOURCES=[('odd_five_return','a3ac030493b699ad42055c1125eaf84ec4189fc8'),
 ('opposite_nine_pair_ancestor','0225d8c8ce262720d6239951746af49c9b1d4301'),
 ('twelve_immediate_selected','f3aceb9432e5d5fa9b69a0c90db8c0705c982442'),
 ('twelve_immediate_selected_r1','89aad0ec74c72094b605e6b774bea45457ad7009')]
REVIEWS=['odd_one_ten_corridor_r1_review','odd_terminal_departures_review',
 'paired_prefix_exit_review','paired_prefix_exit_original_review','paired_stop_three_room_review']
CONTROLS=['run_bound_local_original.py','prepare_leaf_original.py','prepare_leaf_original_flexible_paths.py',
 'run_bound_audit_continuation.py','prepare_audit_continuation.py','build_twelve_immediate_selected.py',
 'ODD_ONE_TEN_CORRIDOR_ACTIVATION_2.json','ODD_ONE_TEN_R1_ORIGINAL_LAUNCH.json',
 'PAIRED_PREFIX_EXIT_ACTIVATION_1.json','ODD_TERMINAL_DEPARTURES_ACTIVATION_1.json',
 'PAIRED_STOP_THREE_ROOM_ACTIVATION_1.json','ACTUAL_PAIRED_EXIT_AUDIT_CONTINUATION_2.json',
 'SEVEN_ELEVEN_FINITE_AUDIT_CONTINUATION_2.json','AUDIT_CONTINUATION_2_LAUNCH.json',
 'ACTUAL_PAIRED_TERMINAL_ACTIVATION_1.json','ACTUAL_PAIRED_TERMINAL_ORIGINAL_LAUNCH.json',
 'ROOT_AUDIT_CONTINUATION_REVIEW.json','ACTUAL_PAIRED_ROOM_THREE_ACTIVATION_1.json',
 'build_twelve_immediate_selected_r1.py','build_fifth_original_archive.py','revise_fifth_original_archive.py']

def P(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def file_pin(p):
 size=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(size).encode()+b'\0');n=0
 with p.open('rb') as f:
  while b:=f.read(1048576):s.update(b);g.update(b);n+=len(b)
 assert n==size
 return dict(bytes=n,sha256=s.hexdigest(),git_blob=g.hexdigest())
def save(p,v):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')

def prepare(include_batch=False):
 D.mkdir(exist_ok=True);assert not (D/NAME).exists(),'Never rewrite a sealed archive'
 entries={};records=[];objects=[];shared={}
 def add(n,p,kind):
  assert n not in entries and not n.startswith('/') and '..' not in n.split('/')
  assert p.is_file() and not p.is_symlink(),str(p)
  entries[n]=dict(archive_path=n,local_path=str(p),pin=file_pin(p),kind=kind)
 def bound(d):
  p=Path(d['local_path']);a=file_pin(p)
  for k in ['bytes','sha256','git_blob']:
   if k in d:assert d[k]==a[k],(str(p),k)
  return p
 for label,rel,codes in RUNS:
  d=R/'research_cache'/rel;j=json.loads((d/'RESULT.json').read_text());a=json.loads((d/'ACTIVATION.json').read_text())
  continuation='audit_continuation2' in rel
  assert j['acceptance_credit']==0 and j['old_native']==0
  assert [s['stage'] for s in j['stages']]==['compile','replay','audit']
  assert [s['exit_code'] for s in j['stages']]==codes
  assert j['status']==('FAILED' if codes[-1]!=0 else 'PASS_COMPOSED_ORIGINAL_PENDING_INDEPENDENT_ADMISSION' if continuation else 'PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION')
  assert len({s['object_sha256'] for s in j['stages']})==1
  prior=(R/'research_cache/actual_mirrored_paired_exit_native/attempt2' if label.startswith('actual_') else R/'research_cache/seven_eleven_finite_corridor_native/attempt1') if continuation else d
  for s in j['stages']:
   base=prior if continuation and s['stage']!='audit' else d
   assert json.loads((base/'evidence'/(s['stage']+'.json')).read_text())==s
   assert file_pin(base/'evidence'/(s['stage']+'.log'))['sha256']==s['log_sha256']
   assert s['limits']==dict(memory_bytes=8589934592,cpu_seconds=1200,wall_seconds=1200)
  for p in sorted(d.rglob('*')):
   q=p.relative_to(d)
   if p.is_file() and 'work' not in q.parts and '__pycache__' not in q.parts:add('originals/'+label+'/'+q.as_posix(),p,'original_text_or_receipt')
  absent=[]
  if continuation:
   assert j['new_native_processes']==1 and j['new_compilations']==0 and j['new_replays']==0
   assert json.loads((d/'ORIGINAL_RESULT.json').read_text())==json.loads((prior/'RESULT.json').read_text())
   assert file_pin(bound(a['object']))['sha256']==j['object_sha256']
   shared[a['runtime_control']['local_path']]=bound(a['runtime_control'])
  else:
   stem=d/'work'/j['module'].replace('.','/')
   for ext in ['.lean','.olean','.ilean','.trace']:
    p=Path(str(stem)+ext)
    if p.exists():
     add('originals/'+label+'/work/'+p.relative_to(d/'work').as_posix(),p,'new_target_object' if ext=='.olean' else 'new_target_source_or_trace')
     if ext=='.olean':
      q=file_pin(p);assert q['sha256']==j['stages'][0]['object_sha256'] and q['bytes']==j['stages'][0]['object_bytes']
      objects.append(dict(label=label,module=j['module'],pin=q,local_path=str(p)))
    else:absent.append('work/'+j['module'].replace('.','/')+ext)
   for key in ['stage_helper','runtime_receipt','runtime_control']:
    p=Path(a[key]);shared[str(p)]=p
    if key=='stage_helper':assert file_pin(p)['sha256']==a['stage_helper_sha256']
  for name in ['source','audit','endpoints','driver']:
   if isinstance(a.get(name),dict) and 'local_path' in a[name]:bound(a[name])
  records.append(dict(label=label,original_relative_path=rel,result=j,activation=file_pin(d/'ACTIVATION.json'),exact_target_absences=absent,old_dependency_bodies_excluded=True,acceptance_credit_by_archive=0))
 assert len(objects)==7
 for p in shared.values():
  n='controls/immutable_runtime/'+p.name
  if n in entries:assert entries[n]['pin']==file_pin(p)
  else:add(n,p,'bound_runtime_control_or_helper_text')
 for n in CONTROLS:add('controls/recovery/'+n,R/'recovery'/n,'control_or_launch_record')
 add('controls/recovery/'+Path(__file__).name,Path(__file__),'archive_builder')
 add('recovery/RECOVERY57.json',R/'research_cache/RECOVERY57.json','source_recovery')
 for n in ['ARCHIVE_RECEIPT.json','LIBRARY_RECEIPT.json']:add('previous_archive4/'+n,R/'recovery/fourth_original_archive'/n,'prior_custody_reference_only')
 for n in ['MANIFEST.json','ARCHIVE_RECEIPT.json','LIBRARY_RECEIPT.json']:
  add('previous_archive5_version0/'+n,R/'recovery/fifth_original_archive'/n,'immutable_prior_archive_version_reference')
 sources=[]
 for folder,sha in SOURCES:
  d=R/'research_cache'/folder;q=file_pin(d/'SOURCE_PACKET.json');assert q['git_blob']==sha
  j=json.loads((d/'SOURCE_PACKET.json').read_text());prefix='new_sources/'+j['module'].split('.')[-1]+('/source-repair-r1' if folder.endswith('_r1') else '')
  for n,f in j['files'].items():
   actual=P(f['content'].encode());assert all(actual[k]==f[k] for k in actual),(folder,n)
   if '/' not in n or folder.startswith('twelve_immediate_selected'):
    assert file_pin(d/n)==actual;add(prefix+'/'+n,d/n,'frozen_source_or_data')
  add(prefix+'/SOURCE_PACKET.json',d/'SOURCE_PACKET.json','complete_source_packet')
  for n in ['REPRODUCTION.json','PUBLICATION.json','PUBLICATION_RECEIPTS.json','SOURCE_PACKET_PIN.json']:
   if (d/n).exists() and prefix+'/'+n not in entries:add(prefix+'/'+n,d/n,'source_reproduction_or_publication')
  sources.append(dict(module=j['module'],packet=q,source=j['source'],audit=j['audit'],full_endpoints=j['full_endpoint_count'],status='SOURCE_ONLY_NO_NEW_ADMISSION'))
 reviews=[]
 for folder in REVIEWS+(['continuation_original_batch_review'] if include_batch else []):
  d=R/'research_cache'/folder
  report_paths=sorted((d/'reports').glob('*.json')) if folder=='continuation_original_batch_review' else [d/'REVIEW.json']
  assert len(report_paths)==(4 if folder=='continuation_original_batch_review' else 1)
  report_rows=[]
  for report_path in report_paths:
   j=json.loads(report_path.read_text());assert str(j['status']).startswith('PASS')
   report_rows.append(dict(path=report_path.relative_to(d).as_posix(),pin=file_pin(report_path),status=j['status']))
  assert (d/'INPUTS.json.gzip.base64.txt').exists()
  assert 'gzip.decompress' in (d/'reproduce_review.py').read_text()
  for p in sorted(d.rglob('*')):
   q=p.relative_to(d)
   if p.is_file() and '__pycache__' not in q.parts and p.name!='INPUTS.json':add('reviews/'+folder+'/'+q.as_posix(),p,'complete_independent_review_reproduction')
  reviews.append(dict(folder=folder,reports=report_rows,compressed_complete_inputs=file_pin(d/'INPUTS.json.gzip.base64.txt'),raw_INPUTS_json_not_duplicated=True,status='ALL_INCLUDED_REPORTS_PASS_PENDING_ROOT_ADMISSION'))
 plan=dict(schema='p196-fifth-original-archive-input-plan-v1',parent_commit=PARENT,parent_tree=TREE,accepted_count_unchanged=235,acceptance_credit=0,filename=NAME,records=records,target_objects=objects,source_packets=sources,independent_reviews=reviews,
  excluded_active_originals=[dict(root_session=80725,scope='actual13RoomThree original',qualification='Control/launch metadata only; no active original output is archived.')],
  pending_reviews_not_claimed=['odd_five_return_review','opposite_nine_pair_ancestor_review','twelve_immediate_selected_r1_review','actual_paired_terminal_original_review']+([] if include_batch else ['continuation_original_batch_review']),
  old_dependency_policy='Only original copy/reuse receipts and prior custody locators; no old compiled dependency bodies.',
  execution=dict(native_processes=0,provider_original_acquisitions=0,ref_changes=0,old_accepted_binary_reads=0),entries=[entries[n] for n in sorted(entries)])
 save(D/'ARCHIVE_PLAN.json',plan)
 print(json.dumps(dict(plan=file_pin(D/'ARCHIVE_PLAN.json'),members=len(entries),selected_bytes=sum(x['pin']['bytes'] for x in entries.values()),new_target_objects=len(objects),reviews=len(reviews))))

def seal():
 plan=json.loads((D/'ARCHIVE_PLAN.json').read_text());target=D/NAME;assert not target.exists()
 for e in plan['entries']:assert file_pin(Path(e['local_path']))==e['pin'],e['local_path']
 manifest=dict(plan);manifest['schema']='p196-fifth-original-archive-manifest-v1'
 manifest['status']='COMPLETE_SELECTED_ORIGINAL_BYTES_WITH_SEPARATE_FAILURE_AND_CONTINUATION'
 manifest['files']={e['archive_path']:e['pin'] for e in plan['entries']};del manifest['entries']
 mb=(json.dumps(manifest,ensure_ascii=False,indent=2)+'\n').encode();(D/'MANIFEST.json').write_bytes(mb)
 with zipfile.ZipFile(target,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=6,allowZip64=True) as z:
  for e in plan['entries']:
   info=zipfile.ZipInfo(e['archive_path'],(2026,12,24,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
   h=hashlib.sha256();n=0
   with Path(e['local_path']).open('rb') as f,z.open(info,'w',force_zip64=True) as g:
    while b:=f.read(1048576):g.write(b);h.update(b);n+=len(b)
   assert n==e['pin']['bytes'] and h.hexdigest()==e['pin']['sha256']
  info=zipfile.ZipInfo('MANIFEST.json',(2026,12,24,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16;z.writestr(info,mb)
 expected={e['archive_path']:e['pin'] for e in plan['entries']};expected['MANIFEST.json']=P(mb)
 with zipfile.ZipFile(target) as z:
  assert len(z.namelist())==len(expected) and set(z.namelist())==set(expected)
  for n,p in expected.items():
   h=hashlib.sha256();size=0
   with z.open(n) as f:
    while b:=f.read(1048576):h.update(b);size+=len(b)
   assert size==p['bytes'] and h.hexdigest()==p['sha256'],n
 receipt=dict(schema='p196-fifth-original-archive-receipt-v1',filename=NAME,local_path=str(target),**file_pin(target),entries=len(expected),manifest=P(mb),original_runs=[dict(label=x['label'],module=x['result']['module'],status=x['result']['status']) for x in plan['records']],new_target_objects=7,source_packets=plan['source_packets'],independent_reviews=plan['independent_reviews'],accepted_count_unchanged=235,acceptance_credit=0,validation='Every ZIP member fully streamed back with CRC enforcement and exact length/SHA256; sealed archive will never be rewritten.',execution=plan['execution'])
 save(D/'ARCHIVE_RECEIPT.json',receipt);print(json.dumps(receipt,ensure_ascii=False))

if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('action',choices=['prepare','seal']);a.add_argument('--include-batch-review',action='store_true');x=a.parse_args()
 prepare(x.include_batch_review) if x.action=='prepare' else seal()
