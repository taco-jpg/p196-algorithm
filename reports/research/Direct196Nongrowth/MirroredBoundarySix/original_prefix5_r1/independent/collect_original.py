#!/usr/bin/env python3
"""Collect preserved original evidence without acquiring or executing anything."""
import argparse,hashlib,json,stat,sys,zipfile
from pathlib import Path,PurePosixPath
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def text(p):
 b=p.read_bytes();return {**pin(b),'content':b.decode()}
def audit(event,args):
 if event in {'subprocess.Popen','os.system','os.exec','os.posix_spawn','socket.connect'}:raise RuntimeError('Data collection forbids '+event)
sys.addaudithook(audit)
ap=argparse.ArgumentParser();ap.add_argument('root',type=Path);ap.add_argument('output',type=Path);a=ap.parse_args();root=a.root;directory=root/'original_artifacts/mirrored_six_r1_original_full';archive=root/'original_artifacts/P196_MirroredBoundarySix_R1_52008309224_Original.zip'
archive_pin=pin(archive.read_bytes());assert archive_pin['bytes']==26130249 and archive_pin['sha256']=='98afee39e8b9b0f3b85b05f13b8988b2687ac537793b0ab778781229f20f1100'
files={};blobs={}
with zipfile.ZipFile(archive) as z:
 for info in z.infolist():
  name=info.filename;p=PurePosixPath(name);assert name not in files and not p.is_absolute() and '..' not in p.parts and '\\' not in name and not info.is_dir() and not stat.S_ISLNK(info.external_attr>>16) and not info.flag_bits&1
  raw=z.read(info);actual=directory/name;assert actual.is_file() and not actual.is_symlink();original_pin=pin(raw);actual_pin=pin(actual.read_bytes());assert original_pin==actual_pin and len(raw)==info.file_size
  row={'pin':original_pin,'actual_extracted_pin':actual_pin,'crc32':info.CRC,'compressed_bytes':info.compress_size,'whole_crc_read':True}
  if not name.endswith('.olean'):
   content=raw.decode();sha=original_pin['git_blob'];assert sha not in blobs or blobs[sha]==content;blobs[sha]=content;row['text_blob']=sha
  files[name]=row
assert len(files)==360
authorities={
 'independent_controller_review':text(root/'research_cache/hosted_six_r1_independent/INDEPENDENT_REVIEW.json'),
 'root_activation':text(root/'recovery/MIRRORED_SIX_R1_ACTIVATION.json'),
 'root_original_extraction':text(root/'recovery/MIRRORED_SIX_R1_ORIGINAL_EXTRACTION.json'),
 'original_library_receipt':text(root/'recovery/MIRRORED_SIX_R1_LIBRARY_RECEIPT.json')}
assert authorities['independent_controller_review']['git_blob']=='67e18923157053c942ef9265cc3b2ee844bb90e5'
result={'schema':'p196-original-repaired-six-prefix5-inputs-v1','original_archive':{'path':str(archive),'pin':archive_pin,'members':360,'all_crc_read':True,'local_directory':str(directory),'original_provider_acquisitions_this_review':0},'files':files,'text_blobs':blobs,'authorities':authorities,'collector':{'python_version':sys.version.split()[0],'all_archive_and_extracted_binary_bodies_actually_read':True,'new_native_processes':0,'old_native_processes':0,'provider_original_acquisitions':0,'ref_actions':0,'process_network_audit_hook':True}}
raw=(json.dumps(result,ensure_ascii=False,indent=2)+'\n').encode();a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_bytes(raw);print(json.dumps({'inputs':pin(raw),'archive_files':len(files),'distinct_texts':len(blobs),'native':0}))
