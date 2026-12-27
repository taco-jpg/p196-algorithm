from pathlib import Path
import json,hashlib
R=Path(__file__).resolve().parent;O=R.parent/'three-zero-f1-custody-packet';T=O/'text';T.mkdir(parents=True,exist_ok=True)
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def put(n,b):
 p=T/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
rows=json.loads((R/'SELECTED_ORIGINAL_ROWS.json').read_text());binary={}
for r in rows:
 n='selected_originals/'+r['original_path'];b=(R/n).read_bytes();assert all(fp(b)[k]==r[k] for k in ['bytes','sha256','git_blob_sha1'])
 if n.endswith('.olean'):binary[n]=r['git_blob_sha1']
 else:b.decode();put(n,b)
assert len(rows)==18 and len(binary)==2
for n in ['ACTUAL_ARTIFACT_METADATA.json','ACTUAL_JOB_METADATA.json','ACTUAL_RUN_METADATA.json','CLOSED_ORIGINAL_SLOTS.json','ORIGINAL_ARTIFACT_RESERVATION.json','ORIGINAL_ARTIFACT_TOOL_OUTCOME.json','ORIGINAL_ZIP_READBACK.json','SELECTED_ORIGINAL_ROWS.json']:put(n,(R/n).read_bytes())
run=json.loads((R/'selected_originals/r64-fourteen-three-zero-cut-native/evidence/run.json').read_text());assert run['status']=='passed' and run['native_processes_started']==6 and len(run['targets'])==2 and len(run['stages'])==6
assert all(s['returncode']==0 and s['status']=='passed' for s in run['stages'])
manifest={'schema':1,'status':'EXACT_ORIGINAL_SELECTED_BYTES_PENDING_FULL_DATA_REVIEW','P196':'UNDECIDED','original_head':'e544234ae062f8cd81dfd683bb16dd33e19eb1bd','run':52024986989,'job':160857813308,'attempt':1,'artifact':17941874139,'selected_original_members':18,'complete_binary_objects':2,'complete_carriers':{'outer':fp((R/'ORIGINAL_ARTIFACT.zip').read_bytes()),'inner':fp((R/'ORIGINAL_INNER.zip').read_bytes()),'crc_members':2644,'durable_Library_inclusion_pending':True},'original_slots':{'LOG':0,'ART':1,'ART_closed':True},'observed_original_scope':run['scope'],'observed_original_stages':6,'original_stage_returncodes':[s['returncode'] for s in run['stages']],'full_original_DATA_review_pending':True,'formal_native_admission_pending':True,'raw_job_log_requested':False,'binary_paths':binary}
put('CUSTODY_MANIFEST.json',(json.dumps(manifest,indent=2)+'\n').encode());put('BUILD_SELECTED_CUSTODY.py',Path(__file__).read_bytes())
put('README.md',b'# Exact generic and ThreeZeroCut original byte custody\n\nP196 remains UNDECIDED. This packet preserves eighteen selected original members, including both complete original Lean objects, all six original stage logs, source and literal audits, runtime/bootstrap output, active pins, original intake and run records. Whole outer/inner ZIP identities and all2644 CRC members were read. LOG0 and ART1 are closed.\n\nThis publication records exact original bytes while the complete saved-original DATA review proceeds independently. It makes no formal native-admission claim. A subsequent verification receipt and admission must bind these same original objects and both full public types. Full carriers are held locally with durable Library inclusion pending at this cut; no download token is published.\n')
(O/'BINARY_INPUTS.json').write_text(json.dumps(binary,indent=2)+'\n')
print(json.dumps({'text_files':sum(p.is_file() for p in T.rglob('*')),'binary_files':binary}))
