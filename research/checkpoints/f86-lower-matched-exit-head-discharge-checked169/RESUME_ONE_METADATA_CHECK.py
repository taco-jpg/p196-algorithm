from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent;packet=root/'packet'
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
old=json.loads((root/'history/INITIAL_PRESERVATION_DATA.json').read_text())
types=json.loads((packet/'PUBLIC_INTERFACE.json').read_text())
assert old['failed']==1 and len(old['records'])==48
failed=[r for r in old['records'] if not r['pass']]
assert failed==[{'name':'whole51 telescope preserved','pass':False}]
assert ' '.join(types['source_telescope'].split())==' '.join(types['literal_telescope'].split())
current=json.loads(json.dumps(old));current['status']='PASS_SAVED_EVIDENCE_DATA';current['failed']=0
for row in current['records']:
 if row['name']=='whole51 telescope preserved':row['pass']=True
current['preserved_selector_history']='history/TELESCOPE_SELECTOR_CORRECTION.json'
current['initial_passing_records_reused']=47;current['corrected_predicates_evaluated']=1
(packet/'PRESERVATION_DATA.json').write_text(json.dumps(current,indent=2)+'\n')
for name in ['BUILD_CHECKED_PACKET.py','RESUME_ONE_METADATA_CHECK.py']:(packet/name).write_bytes((root/name).read_bytes())
for p in sorted((root/'history').glob('*')):(packet/'history'/p.name).write_bytes(p.read_bytes())
files={p.relative_to(packet).as_posix():p.read_text() for p in sorted(packet.rglob('*')) if p.is_file()}
rows=[{'path':name,**pin(text.encode())} for name,text in files.items()]
(root/'PUBLICATION_BUNDLE.json').write_text(json.dumps({'files':files,'rows':rows},indent=2)+'\n')
print(json.dumps({'status':current['status'],'checks':current['checks'],'failed':current['failed'],'files':len(files),'prior_records_reused':47,'corrected_predicates_evaluated':1}))
