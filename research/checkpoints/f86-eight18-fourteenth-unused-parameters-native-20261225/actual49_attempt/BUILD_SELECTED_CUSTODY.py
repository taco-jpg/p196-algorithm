from pathlib import Path
import json,hashlib,zipfile
R=Path(__file__).resolve().parent;O=R.parent/'thirteenth-f1-custody-packet';T=O/'text';T.mkdir(parents=True,exist_ok=True)
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def put(n,b):
 p=T/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
Z=zipfile.ZipFile(R/'ORIGINAL_INNER.zip');prefix='r64-eight18-thirteenth-reflexivity-native/';boot='r64-eight18-thirteenth-reflexivity-bootstrap/'
selected=sorted(str(p.relative_to(R/'selected_originals')) for p in (R/'selected_originals').rglob('*') if p.is_file())
assert len(selected)==16
extra=[n for n in Z.namelist() if '/' not in n]+[prefix+'evidence/imports/intake.json',prefix+'evidence/imports/accepted_imports.json',boot+'gate_pins.json']
selected=sorted(set(selected+extra));assert len(selected)==27
rows=[];binary={}
for n in selected:
 b=Z.read(n);local=R/'selected_originals'/n;local.parent.mkdir(parents=True,exist_ok=True)
 if local.exists():assert local.read_bytes()==b
 else:local.write_bytes(b)
 row={'original_path':n,**fp(b)};rows.append(row)
 if n.endswith('.olean'):binary['selected_originals/'+n]=row['git_blob_sha1']
 else:b.decode();put('selected_originals/'+n,b)
assert len(binary)==2
(R/'SELECTED_ORIGINAL_ROWS.json').write_text(json.dumps(rows,indent=2)+'\n')
for n in ['ACTUAL_ARTIFACT_METADATA.json','ACTUAL_JOB_METADATA.json','ACTUAL_RUN_METADATA.json','CLOSED_ORIGINAL_SLOTS.json','ORIGINAL_ARTIFACT_RESERVATION.json','ORIGINAL_ARTIFACT_TOOL_OUTCOME.json','ORIGINAL_ZIP_READBACK.json','SELECTED_ORIGINAL_ROWS.json']:put(n,(R/n).read_bytes())
run=json.loads(Z.read(prefix+'evidence/run.json'));assert run['source_commit']=='0fc34613ca3976f04d8abe8151bc84bba21d8288'
assert run['status']=='failed' and run['native_processes_started']==7 and len(run['targets'])==2 and len(run['stages'])==7
assert all(s['returncode']==0 and s['status']=='passed' for s in run['stages'][:6])
assert run['stages'][6]['returncode']==1 and run['stages'][6]['stage']=='compile'
assert run['accepted_import_count']==49 and run['old_source_compilations']==run['old_replays']==0
manifest={'schema':1,'status':'EXACT_ORIGINAL_SELECTED_BYTES_PENDING_FULL_DATA_REVIEW','P196':'UNDECIDED','original_head':run['source_commit'],'run':52028941647,'job':160870449541,'attempt':1,'artifact':17944101848,'selected_original_members':len(rows),'complete_binary_objects':2,'complete_carriers':{'outer':fp((R/'ORIGINAL_ARTIFACT.zip').read_bytes()),'inner':fp((R/'ORIGINAL_INNER.zip').read_bytes()),'crc_members':3260,'durable_Library_inclusion_pending':True},'original_slots':{'LOG':0,'ART':1,'ART_closed':True},'observed_original_scope':run['scope'],'observed_original_stages':7,'successful_prefix_stages':6,'original_stage_returncodes':[s['returncode'] for s in run['stages']],'full_original_DATA_review_pending':True,'formal_native_admission_pending':True,'raw_job_log_requested':False,'binary_paths':binary,'qualification':'Aggregate run failed at the third source compile. Both first modules completed compile, official replay, and full public audit; their formal admission requires the independent saved-original DATA review. The failed third module is not accepted.'}
put('CUSTODY_MANIFEST.json',(json.dumps(manifest,indent=2)+'\n').encode());put('BUILD_SELECTED_CUSTODY.py',Path(__file__).read_bytes())
put('README.md',b'# Exact original Thirteenth and FourteenExclusion prefix custody\n\nP196 remains UNDECIDED. This packet preserves27 selected original members, including both complete original Lean objects, all seven original stage logs, three sources and literal audits, full runtime/bootstrap output, active pins, export manifest, original intake and run records. Complete outer/inner ZIP identities are recorded; the independently checked original carrier contains3260 CRC members. LOG0 remains unrequested and ART1 is permanently closed.\n\nThe third compile failed. Neither its partial output nor the aggregate run is accepted. This exact-byte custody publication precedes formal admission of the successful first two modules and preserves their full17/14/five contracts. No original input is rerun. Full saved carriers await the next durable Library replacement; no session or signed download URL is published.\n')
(O/'BINARY_INPUTS.json').write_text(json.dumps(binary,indent=2)+'\n')
print(json.dumps({'text_files':sum(p.is_file() for p in T.rglob('*')),'binary_files':binary,'selected_original_members':len(rows)}))
