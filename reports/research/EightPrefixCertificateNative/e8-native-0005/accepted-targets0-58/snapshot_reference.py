from pathlib import Path
import json,hashlib,zipfile,stat
b=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native');g=b/'history/e8-native-0004';out=b/'stage_publications/native4-targets0-2';out.mkdir(parents=True,exist_ok=False)
names=['source_pins.json','native_context.json','accepted_input_source_pins.json','accepted_input_intake_receipt.json','accepted_input_modules.json','gate_controller.py','gate_utility.py','intake_source.py'];targets=[]
for j in range(3):
 t=json.loads((g/f'target-{j}.json').read_bytes());assert t['status']=='passed'
 for k in ['build','replay','endpoint_audit']:assert t[k]['exit_code']==0 and not t[k]['wall_timeout']
 mod=t['module'].replace('.','/');names.extend([f'target-{j}.json',f'strict-build-{j}.json',f'strict-build-{j}.log',f'official-same-object-replay-{j}.json',f'official-same-object-replay-{j}.log',f'audit-imported-endpoints-{j}.json',f'audit-imported-endpoints-{j}.log',f'AuditTarget{j}.lean','payload/sources/'+mod+'.lean','payload/lib/'+mod+'.olean']);targets.append(t)
payload={n:(g/n).read_bytes() for n in names};manifest={n:{'bytes':len(d),'sha256':hashlib.sha256(d).hexdigest()} for n,d in payload.items()};summaries=[]
for j,t in enumerate(targets):
 mod=t['module'].replace('.','/');assert manifest['payload/sources/'+mod+'.lean']['sha256']==t['source_sha256'];assert manifest['payload/lib/'+mod+'.olean']['sha256']==t['object_sha256']
 for k in ['build','replay','endpoint_audit']:assert manifest[Path(t[k]['log']).name]['sha256']==t[k]['log_sha256']
 summaries.append({'module':t['module'],'source_sha256':t['source_sha256'],'object_sha256':t['object_sha256'],'receipt_sha256':manifest[f'target-{j}.json']['sha256'],'endpoints':t['endpoints'],'axioms':t['axioms'],'exits':{k:t[k]['exit_code'] for k in ['build','replay','endpoint_audit']},'seconds':{k:t[k]['seconds'] for k in ['build','replay','endpoint_audit']}})
summary={'schema':'e8-native-completed-targets-snapshot-v1','status':'THREE_TARGETS_ACCEPTED_BATCH_CONTINUES','native_run_id':'e8-native-0004','native_source_commit':'ca4394844394286abb5daa162452886132d84eeb','native_source_tree':'450b05d9826da75ecf5bc3f225b8204f85588254','targets':summaries,'original_input_pairs':162,'accepted_pairs_now_at_least':165,'scope':'Original exact target sources/objects and all three completed proof stages. Not a terminal full-batch transport artifact. No later target acceptance is inferred.','P196':'UNDECIDED'}
payload['SNAPSHOT.json']=(json.dumps(summary,indent=2)+'\n').encode();manifest['SNAPSHOT.json']={'bytes':len(payload['SNAPSHOT.json']),'sha256':hashlib.sha256(payload['SNAPSHOT.json']).hexdigest()};payload['FILES.json']=(json.dumps(manifest,indent=2)+'\n').encode();zp=out/'accepted_targets0-2.zip'
with zipfile.ZipFile(zp,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for n,d in sorted(payload.items()):
  i=zipfile.ZipInfo(n,(2026,12,23,0,0,0));i.create_system=3;i.external_attr=(stat.S_IFREG|0o644)<<16;i.compress_type=zipfile.ZIP_DEFLATED;z.writestr(i,d)
with zipfile.ZipFile(zp) as z:
 assert len(z.namelist())==len(payload)
 for n,d in payload.items():assert z.read(n)==d
for n in names:assert (g/n).read_bytes()==payload[n]
for n in ['SNAPSHOT.json','FILES.json']:(out/n).write_bytes(payload[n])
summary['archive_bytes']=zp.stat().st_size;summary['archive_sha256']=hashlib.sha256(zp.read_bytes()).hexdigest();summary['archive_path']=str(zp);(out/'publication.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary))

