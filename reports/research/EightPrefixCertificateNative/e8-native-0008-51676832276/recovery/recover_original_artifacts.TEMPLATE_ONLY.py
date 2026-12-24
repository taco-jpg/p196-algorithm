#!/usr/bin/env python3
"""Recover exact original Actions artifacts; no proof or intake execution."""
from pathlib import Path, PurePosixPath
import datetime, hashlib, json, os, resource, stat, sys, time, traceback, urllib.request, zipfile
ROOT=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native/recovery/hosted_native8_51676832276')
SPEC=ROOT/'artifact_download_spec.local.json'
def digest(path):
 h=hashlib.sha256()
 with path.open('rb') as f:
  for chunk in iter(lambda:f.read(1024*1024),b''):h.update(chunk)
 return h.hexdigest()
def save(name,value):
 p=ROOT/name
 with p.open('x') as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
 return {'path':str(p),'bytes':p.stat().st_size,'sha256':digest(p)}
def extract_exact(archive,out):
 assert not os.path.lexists(out),str(out)
 with zipfile.ZipFile(archive) as z:
  infos=z.infolist();names=set();regular=set();total=0
  for i in infos:
   n=i.filename
   assert n and not n.startswith('/') and '\\' not in n and '\x00' not in n,n
   pp=PurePosixPath(n);assert all(p not in ('','.', '..') and ':' not in p for p in pp.parts),n
   assert pp.as_posix()==n.rstrip('/'),n
   assert n not in names,n
   names.add(n);mode=(i.external_attr>>16)&0xffff
   assert stat.S_IFMT(mode) in (0,stat.S_IFREG,stat.S_IFDIR),(n,mode)
   assert not (i.flag_bits&1),n
   assert 0<=i.file_size<=1024**3,n
   total+=i.file_size
   if not i.is_dir():regular.add(pp.as_posix())
  assert total<=4*1024**3,total
  for n in regular:
   assert all(str(p) not in regular for p in PurePosixPath(n).parents if str(p)!='.'),n
  out.mkdir();files=[]
  for i in infos:
   p=out/PurePosixPath(i.filename)
   if i.is_dir():
    p.mkdir(parents=True,exist_ok=True)
    continue
   p.parent.mkdir(parents=True,exist_ok=True)
   assert out.resolve() in p.resolve().parents
   h=hashlib.sha256();size=0
   with z.open(i,'r') as src,p.open('xb') as dst:
    for chunk in iter(lambda:src.read(1024*1024),b''):
     size+=len(chunk);assert size<=i.file_size;h.update(chunk);dst.write(chunk)
   assert size==i.file_size
   mode=(i.external_attr>>16)&0o777
   p.chmod(mode or 0o644)
   files.append({'path':i.filename,'bytes':size,'sha256':h.hexdigest(),'zip_crc32':format(i.CRC,'08x'),'zip_external_attr':i.external_attr})
 return {'root':str(out),'member_count':len(infos),'file_count':len(files),'uncompressed_bytes':total,'safe_paths_and_types':True,'all_member_crc_reads_completed':True,'files':files}
def main():
 assert __debug__
 os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
 resource.setrlimit(resource.RLIMIT_CORE,(0,0))
 resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))
 resource.setrlimit(resource.RLIMIT_CPU,(120,120))
 spec=json.loads(SPEC.read_bytes())
 assert spec['run_id']==51676832276 and spec['run_attempt']==1
 assert {a['id'] for a in spec['artifacts']}=={__ACTUAL_RECEIPT_ARTIFACT_ID__,__ACTUAL_OUTPUT_ARTIFACT_ID__}
 result={'schema':'original-actions-artifact-recovery-v1','run_id':51676832276,'run_attempt':1,'status':'STARTED','proof_invocations':0,'intake_invocations':0,'query_invocations':0,'repack_operations':0,'artifacts':[]}
 start=time.monotonic()
 save('RECOVERY_STARTED.json',{'status':'STARTED','spec_sha256':digest(SPEC),'started_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_sha256':digest(Path(__file__))})
 try:
  for a in sorted(spec['artifacts'],key=lambda x:x['size_in_bytes']):
   aid=a['id'];name=f'original_artifact_{aid}.zip';dest=ROOT/name;partial=ROOT/(name+'.partial')
   assert not os.path.lexists(dest) and not os.path.lexists(partial)
   save(f'DOWNLOAD_STARTED_{aid}.json',{'artifact_id':aid,'bytes':a['size_in_bytes'],'sha256':a['sha256'],'source':'GitHub connector materialized file URI','started_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()})
   url=a['file_uri']['download_url'];assert url.startswith('https://')
   h=hashlib.sha256();size=0;t=time.monotonic()
   with urllib.request.urlopen(url,timeout=180) as source,partial.open('xb') as target:
    for chunk in iter(lambda:source.read(1024*1024),b''):
     size+=len(chunk);assert size<=a['size_in_bytes'];h.update(chunk);target.write(chunk)
   assert size==a['size_in_bytes'] and h.hexdigest()==a['sha256'],(aid,size,h.hexdigest())
   partial.replace(dest)
   download={'artifact_id':aid,'name':a['name'],'path':str(dest),'bytes':size,'sha256':h.hexdigest(),'seconds':time.monotonic()-t,'github_identity_matched':True}
   save(f'DOWNLOAD_RECEIPT_{aid}.json',download)
   output=ROOT/('original_output' if aid==__ACTUAL_OUTPUT_ARTIFACT_ID__ else 'original_upload_receipt')
   extracted=extract_exact(dest,output)
   index=save(f'ORIGINAL_FILES_{aid}.json',extracted)
   result['artifacts'].append(dict(download,extraction_root=str(output),file_index=index,file_count=extracted['file_count'],uncompressed_bytes=extracted['uncompressed_bytes']))
   print(json.dumps({'artifact_id':aid,'status':'ORIGINAL_BYTES_RECOVERED','archive_sha256':h.hexdigest(),'files':extracted['file_count'],'output':str(output)}),flush=True)
  result['status']='ORIGINAL_ARTIFACT_BYTES_VERIFIED_AND_SAFELY_EXTRACTED'
 except BaseException as e:
  result['status']='RECOVERY_FAILED_PRESERVED'
  result['error']=repr(e);result['traceback']=traceback.format_exc()
  raise
 finally:
  result['seconds']=time.monotonic()-start
  pin=save('RECOVERY_RECEIPT.json',result)
  print(json.dumps({'receipt':pin,'status':result['status']}),flush=True)
if __name__=='__main__':main()
