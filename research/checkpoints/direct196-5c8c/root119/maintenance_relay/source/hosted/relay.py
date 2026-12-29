#!/usr/bin/env python3
"""Read one immutable maintenance artifact and emit bounded exact diagnostics."""
from pathlib import Path,PurePosixPath
import base64,hashlib,json,os,stat,sys,zipfile
from io_exact import artifact_zip,pin,relative,write_new,get_json
D=Path(__file__).resolve().parent
P=json.loads((D/'activation_policy.json').read_bytes())
A=P['artifact']
MAX_TOTAL=1024*1024*1024
MAX_MEMBER=256*1024*1024
MAX_DIAGNOSTIC=2*1024*1024
MAX_LOG_TOTAL=8*1024*1024
PREFIX='P196_MAINTENANCE_RELAY_V1 '
OUT=Path(os.environ['RUNNER_TEMP'])/'p196-maintenance-relay'
def frame(x):
 print(PREFIX+json.dumps(x,separators=(',',':'),ensure_ascii=True),flush=True)
def emit(files,context):
 rows=[dict(path=n,**pin(b)) for n,b in files]
 assert len(rows)==len({x['path'] for x in rows}) and len(rows)<=64
 assert sum(x['bytes'] for x in rows)<=MAX_LOG_TOTAL
 frame(dict(kind='BEGIN',schema='p196.maintenance.relay.exact.v1',context=context,files=rows))
 for row,(name,b) in zip(rows,files):
  data=base64.b64encode(b).decode('ascii')
  chunks=[data[i:i+12000] for i in range(0,len(data),12000)] or ['']
  for i,text in enumerate(chunks):
   frame(dict(kind='CHUNK',path=name,index=i,count=len(chunks),sha256=hashlib.sha256(text.encode('ascii')).hexdigest(),data=text))
 frame(dict(kind='END',context=context,files=len(rows),raw_bytes=sum(x['bytes'] for x in rows)))
def safe_info(i):
 relative(i.filename)
 assert not i.flag_bits&1,'Encrypted ZIP member is not allowed'
 assert i.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED)
 mode=i.external_attr>>16
 assert not stat.S_ISLNK(mode)
 assert stat.S_IFMT(mode) in (0,stat.S_IFREG,stat.S_IFDIR)
 assert i.file_size<=MAX_MEMBER and i.compress_size<=A['bytes']
def status_rows(raw):
 out=[];parts=raw.split(b'\0');i=0
 while i<len(parts):
  b=parts[i];i+=1
  if not b:continue
  assert len(b)>=4 and b[2:3]==b' '
  row=dict(status=b[:2].decode('ascii'),path=b[3:].decode('utf-8'))
  relative(row['path'])
  if b'R' in b[:2] or b'C' in b[:2]:
   assert i<len(parts) and parts[i];row['original_path']=parts[i].decode('utf-8');relative(row['original_path']);i+=1
  out.append(row)
 return out
def diagnostics(read,inventory,scope):
 result_raw=read('p196-two-independent-maintenance/result.json')
 assert len(result_raw)<=MAX_DIAGNOSTIC
 result=json.loads(result_raw)
 assert result['proof_compilations']==0 and result['accepted_provider_replays']==0 and result['ref_mutations']==0
 if scope=='original':
  assert result['commit']==A['commit'] and int(result['run_id'])==A['run_id'] and int(result['run_attempt'])==1
  assert result['status']=='FAILED_MAINTENANCE_PRESERVED_NO_NATIVE' and len(result['commands'])==35 and len(result['errors'])==1
 else:
  assert result['commit']==os.environ['GITHUB_SHA'] and int(result['run_id'])==int(os.environ['GITHUB_RUN_ID'])
 files=[('diagnostics/result.json',result_raw)]
 omitted=[]
 def add(member,name,required=False):
  if member not in inventory:
   assert not required,member
   return
  row=inventory[member]
  if row['bytes']>MAX_DIAGNOSTIC:
   omitted.append(dict(member=member,reason='EXCEEDS_BOUNDED_DIAGNOSTIC_FILE_LIMIT',**row));return
  b=read(member);assert pin(b)=={k:row[k] for k in ('bytes','sha256','git_blob')}
  if sum(len(v) for _,v in files)+len(b)>MAX_LOG_TOTAL-1024*1024:
   omitted.append(dict(member=member,reason='EXCEEDS_BOUNDED_DIAGNOSTIC_TOTAL_LIMIT',**row));return
  files.append((name,b))
 for name in ('catalog_outputs.declared.json','working_tree_status.nul'):
  add('p196-two-independent-maintenance/'+name,'diagnostics/'+name,True)
 add('p196-two-independent-activation/guard.json','diagnostics/activation_guard.json',True)
 for row in result['commands']:
  assert isinstance(row['name'],str) and '/' not in row['name'] and '\\' not in row['name']
  if row['exit_code']!=0 or row['wall_timeout']:
   add('p196-two-independent-maintenance/'+row['name']+'.log','diagnostics/'+row['name']+'.log',True)
 status=status_rows(read('p196-two-independent-maintenance/working_tree_status.nul'))
 declared=json.loads(read('p196-two-independent-maintenance/catalog_outputs.declared.json'))
 actual_output_names=set(declared['paths'])
 assert all(isinstance(n,str) and relative(n) for n in actual_output_names)
 changed=[]
 for row in status:
  item=dict(row,declared_catalog_output=row['path'] in actual_output_names)
  member='p196-two-independent-maintenance/generated_files/'+row['path']
  if member in inventory:item['generated_member']=dict(member=member,**inventory[member])
  changed.append(item)
 summary=dict(schema='p196.maintenance.relay.summary.v1',scope=scope,artifact=A if scope=='original' else None,
 original_status=result['status'],errors=result['errors'],
 failed_commands=[x for x in result['commands'] if x['exit_code']!=0 or x['wall_timeout']],
 command_count=len(result['commands']),working_tree_changes=changed,
 generated_diff=inventory.get('p196-two-independent-maintenance/generated.diff'),
 omitted_from_log=omitted,proof_actions=0,
 qualification='Only explicitly framed files are complete in this log. All other exact bytes remain in the complete artifact.')
 summary_raw=(json.dumps(summary,indent=2)+'\n').encode()
 inventory_raw=(json.dumps(dict(schema='p196.maintenance.relay.member-index.v1',scope=scope,members=inventory),indent=2)+'\n').encode()
 assert len(summary_raw)+len(inventory_raw)<=1024*1024
 files += [('diagnostics/summary.json',summary_raw),('diagnostics/member_index.json',inventory_raw)]
 context=dict(scope=scope,relay_run_id=int(os.environ['GITHUB_RUN_ID']),relay_run_attempt=1,relay_commit=os.environ['GITHUB_SHA'],original_artifact_id=A['id'],original_run_id=A['run_id'],original_zip_sha256=A['sha256'])
 for name,b in files:write_new(OUT/scope/name,b)
 emit(files,context)
def original():
 meta=get_json('/actions/artifacts/'+str(A['id']))
 assert meta['workflow_run']['head_sha']==A['commit'] and meta['workflow_run']['head_branch']==P['branch']
 archive=artifact_zip(A,OUT/'download')
 inventory={}
 with zipfile.ZipFile(archive) as z:
  infos=z.infolist()
  assert len(infos)<=128 and len({x.filename for x in infos})==len(infos)
  assert sum(x.file_size for x in infos)<=MAX_TOTAL
  for i in infos:
   safe_info(i)
   assert PurePosixPath(i.filename).parts[0] in ('p196-two-independent-maintenance','p196-two-independent-activation')
   if i.is_dir():continue
   h256=hashlib.sha256();h1=hashlib.sha1(b'blob '+str(i.file_size).encode()+b'\0');size=0
   with z.open(i) as f:
    for b in iter(lambda:f.read(1048576),b''):
     size+=len(b);assert size<=i.file_size;h256.update(b);h1.update(b)
   assert size==i.file_size
   inventory[i.filename]=dict(bytes=size,sha256=h256.hexdigest(),git_blob=h1.hexdigest(),zip_crc32=f'{i.CRC:08x}',compressed_bytes=i.compress_size)
  assert len(inventory)==A['members']
  diagnostics(lambda n:z.read(n),inventory,'original')
 receipt=dict(schema='p196.maintenance.relay.archive-check.v1',artifact=A,actual_members=len(inventory),actual_raw_member_bytes=sum(x['bytes'] for x in inventory.values()),zip_identity_verified=True,all_member_crc_and_hashes_verified=True,proof_actions=0)
 write_new(OUT/'original/archive_check.json',(json.dumps(receipt,indent=2)+'\n').encode())
 frame(dict(kind='ARCHIVE_CHECK',**receipt))
if __name__=='__main__':
 assert os.environ['GITHUB_RUN_ATTEMPT']=='1' and os.environ['GITHUB_JOB']=='relay'
 assert len(sys.argv)==1
 original()
