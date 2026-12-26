from pathlib import Path
import json,hashlib,gzip,base64,shutil
R=Path(__file__).resolve().parent;B=R.parent;O=B/'fifteenth-f1-custody-packet';T=O/'text';T.mkdir(parents=True,exist_ok=True)
U=Path('/home/agent/uniform_fifteenth_original_data_0001');V=B/'root-fifteenth-original-reproduction'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def put(n,b):
 p=T/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
rows=json.loads((R/'SELECTED_ORIGINAL_ROWS.json').read_text());binary={}
for x in rows:
 n='selected_originals/'+x['original_path'];b=(R/n).read_bytes();assert all(fp(b)[k]==x[k] for k in ['bytes','sha256','git_blob_sha1'])
 if n.endswith('.olean'):binary[n]=x['git_blob_sha1']
 else:b.decode();put(n,b)
assert len(binary)==1 and len(rows)==12
for n in ['ACTUAL_ARTIFACT_METADATA.json','ACTUAL_JOB_METADATA.json','ACTUAL_RUN_METADATA.json','CLOSED_ORIGINAL_SLOTS.json','ORIGINAL_ARTIFACT_RESERVATION.json','ORIGINAL_ARTIFACT_TOOL_OUTCOME.json','ORIGINAL_ZIP_READBACK.json','SELECTED_ORIGINAL_ROWS.json']:put(n,(R/n).read_bytes())
enc=[]
for p in sorted(U.rglob('*')):
 if not p.is_file() or '__pycache__' in p.parts:continue
 b=p.read_bytes();b.decode();n='original_data_review/'+p.relative_to(U).as_posix()
 if len(b)>1000000:
  z=gzip.compress(b,mtime=0);e=base64.b64encode(z)+b'\n';name=n+'.gz.base64';put(name,e)
  enc.append({'original_path':n,'encoded_file':name,'raw':fp(b),'gzip':fp(z),'encoded':fp(e),'raw_git_upload_claimed':False,'gzip_mtime':0})
 else:put(n,b)
assert (U/'FIFTEENTH_ORIGINAL_DATA_CHECKS.json').read_bytes()==(V/'FIFTEENTH_ORIGINAL_DATA_CHECKS.json').read_bytes()
assert (U/'ORIGINAL_DATA_BINDINGS.json').read_bytes()==(V/'ORIGINAL_DATA_BINDINGS.json').read_bytes()
put('ENCODED_DATA_REPORTS.json',(json.dumps({'schema':1,'encoding':'canonical single-line base64 plus LF of deterministic gzip','entries':enc},indent=2)+'\n').encode())
put('ROOT_REPRODUCTION.json',(V/'REPRODUCTION.json').read_bytes())
put('BUILD_CUSTODY_PACKET.py',Path(__file__).read_bytes())
put('README.md',b'# Original Fifteenth selected custody\n\nP196 remains UNDECIDED. Exactly twelve original members are retained, including the complete original compiled object. Root reproduced all10614 DATA checks against both already-held complete original ZIPs. The full carriers are saved in Library version7, not represented as Git files here. Text and binary whole readback is required before native admission.\n\nLarge DATA reports are preserved as exact deterministic gzip/base64 carriers with all raw identities and no raw-Git-upload claim. The saved checker only reads original bytes. Complete raw data and the original checker failure/correction are retained. LOG0 and ART1 are closed; no original acquisition is repeated.\n')
m={'schema':1,'status':'ORIGINAL_SELECTED_CUSTODY_PENDING_GIT_READBACK','P196':'UNDECIDED','selected_original_members':12,'selected_original_binary_objects':1,'data_checks':10614,'complete_root_reproduction_exact':True,'root_reproduction_report':fp((V/'FIFTEENTH_ORIGINAL_DATA_CHECKS.json').read_bytes()),'complete_original_carriers':{'library_file_id':'libfile_8b22e77cc93c8191a384d642e0cc9a40','version':7,'archive_sha256':'7d4ab72cb4c4a00cbcd76be920b0d37af78ca75d9044d6304347a4889e87a2b1','outer':fp((R/'ORIGINAL_ARTIFACT.zip').read_bytes()),'inner':fp((R/'ORIGINAL_INNER.zip').read_bytes())},'binary_files':binary,'original_acquisitions':{'LOG':0,'ART':1,'ART_closed':True},'native_admission_pending':True}
put('CUSTODY_MANIFEST.json',(json.dumps(m,indent=2)+'\n').encode())
(O/'BINARY_INPUTS.json').write_text(json.dumps(binary,indent=2)+'\n')
print(json.dumps({'files':sum(f.is_file() for f in T.rglob('*')),'binary':binary,'encoded_reports':len(enc)}))
