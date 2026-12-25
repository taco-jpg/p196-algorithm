#!/usr/bin/env python3
"""Freeze actual failure2 and new mathematical sources; no native execution."""
import base64,gzip,hashlib,json,zipfile
from pathlib import Path
CP=Path(__file__).resolve().parent
ROOT=CP.parents[2]
B=CP/'standalone_twoincoming_staging'
D=CP/'draft'
F=CP/'standalone_oddblock_retry_staging/native_failure_02'
rows={}
def pin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def add(p,dest=None):
 b=p.read_bytes();rel=dest or p.relative_to(ROOT).as_posix()
 rows[rel]=dict(path=rel,mode='100644',type='blob',content=b.decode(),**pin(b))

c0=json.loads((B/'packet/control.json').read_text())
assert c0['root_review']['approved'] is True
assert pin((B/'packet/control.json').read_bytes())['sha256']=='d76a2c58fed4001b99ce852ec792d7081d5f6de1954ead511a98bd1791f18731'
for q in sorted(B.iterdir()):
 if q.is_file() and q.suffix in {'.json','.py','.patch','.yml'}:add(q)
for q in sorted((B/'pre_release').rglob('*')):
 if q.is_file():add(q)
add(B/'preflight/evidence/preparation.json')
for q in sorted((B/'packet').rglob('*')):
 if not q.is_file():continue
 rel=q.relative_to(B/'packet').as_posix()
 if rel=='control.json' or rel in {'gate.py','publish_receipt.py','ImportedExpandedAudit.lean'} or rel.startswith('sources/'):
  add(q)
 else:
  actual=pin(q.read_bytes());assert actual==c0['packet_files'][rel]
  dest=q.relative_to(ROOT).as_posix();rows[dest]=dict(path=dest,mode='100644',type='blob',sha=actual['git_blob'])
add(B/'workflow.yml','.github/workflows/research-serotine8-nongrowth-overflow.yml')

new_names=[
 'TwoIncoming1110Prefix.v2.frontier-review.json','Actual196TwoIncomingPrefix.runtime-review.json',
 'Original1110FifthScalar.runtime-review.json',
 'Original1110FifthPhysical.lean.txt','Original1110FifthPhysical.audit.lean.txt','Original1110FifthPhysical.proof-notes.json',
 'check_fifth_seven_control.py','fifth_seven_control_2527910000.json']
for n in new_names:add(D/n)
for pat in ['Original1110FifthPhysical.*review*.json','FifthSeven*']:
 for q in sorted(D.glob(pat)):
  if q.is_file():add(q)

root=F/'root_observed';root.mkdir(exist_ok=True)
zpath=F/'serotine8_oddblock_51689181277_original.zip'
zpin=pin(zpath.read_bytes())
assert zpin['bytes']==27833621 and zpin['sha256']=='88bbde22b818c44a8e67ead7655d239e908bc35e08e23a55cc722d548e8ca1c2'
prefix='_temp/r8-oddblock-retry-run/'
observed=[]
with zipfile.ZipFile(zpath) as z:
 names=z.namelist()
 select=[prefix+'result.json',prefix+'progress.json',prefix+'targets/P196.Direct196Nongrowth.Original1110OddBlockWitness/evidence/compile.json',prefix+'targets/P196.Direct196Nongrowth.Original1110OddBlockWitness/evidence/compile.log']
 for n in select:
  if n not in names:observed.append(dict(member=n,present=False));continue
  raw=z.read(n);dest=root/n[len(prefix):];dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
  observed.append(dict(member=n,present=True,**pin(raw)));add(dest)
 failure=json.loads(z.read(select[2]));assert failure['status']=='TIMEOUT' and failure['exit_code']==124 and failure['seconds']==1200.027416073
 assert z.read(select[3])==b''
 inventory=[dict(path=i.filename,bytes=i.file_size,compressed_bytes=i.compress_size,crc32=i.CRC) for i in z.infolist()]
(root/'artifact_inventory_metadata.json').write_text(json.dumps(inventory,indent=2)+'\n');add(root/'artifact_inventory_metadata.json')
(root/'intake.json').write_text(json.dumps(dict(status='ORIGINAL_SECOND_COMPILE_TIMEOUT_NO_NEW_ACCEPTANCE',artifact=zpin,artifact_id=17811646778,run=51689181277,job=159783129746,source_commit='ba257319ffd6c0e36bb02d1e5b0cd93313126e48',observed_members=observed,seconds=1200.027416073,exit_code=124,log_empty=True,actual_failed_declaration='UNKNOWN_EMPTY_LOG',generic_clock_factoring_already_present=True),indent=2)+'\n');add(root/'intake.json')
for n in ['job.log','jobs.json','artifacts.json']:add(F/n)
for pat in ['*review*.json','artifact_intake.json']:
 for q in sorted(F.glob(pat)):add(q)

cleanup=CP/'duplicate_old_import_cleanup_02.json'
raw=cleanup.read_bytes();transport=CP/'duplicate_old_import_cleanup_02.json.gz.b64.txt'
transport.write_text(base64.b64encode(gzip.compress(raw,mtime=0)).decode()+'\n');add(transport)
manifest=CP/'duplicate_old_import_cleanup_02.transport.json'
manifest.write_text(json.dumps(dict(original_filename=cleanup.name,original=pin(raw),transport=pin(transport.read_bytes()),encoding='base64 of gzip(mtime=0) of exact original JSON',decode="gzip.decompress(base64.b64decode(Path(transport).read_bytes()))",removed_files=1967,removed_bytes=218821699,unmatched=0),indent=2)+'\n');add(manifest);add(CP/'prune_duplicate_old_imports.py')

c=json.loads((CP/'CONTINUATION_31.json').read_text())
c.update(schema='serotine8-original196-continuation-v32',source_parent='1e7d5d88150ab8eee329a63bce51746cda20b823',source_parent_tree='07cc489a82217f7d4405852f2cf49a17edec5564',latest_serotine_cursor=5521)
c['selective_oddblock_retry'].update(status='TERMINAL_SECOND_WITNESS_COMPILE_TIMEOUT_NO_NEW_ACCEPTANCE',run=51689181277,job=159783129746,artifact_id=17811646778,artifact=zpin,exit_code=124,seconds=1200.027416073,log_bytes=0,actual_stage_subprocess='FIRST_FRESH_WITNESS_COMPILE',current_failure_diagnosis='No failing declaration is identified by the empty log. Generic-clock factoring already exists in7235-byte source; do not repeat that repair. Original two compile/replay products are preserved; full4 audit and witness object still absent.')
c['pending_two_actual_edges'].update(status='FROZEN_ROOT_APPROVED_TWO_MODULE_THREE_ENDPOINT_NATIVE_PENDING',reviews={n:pin((D/n).read_bytes()) for n in new_names[:2]},packet_control=pin((B/'packet/control.json').read_bytes()),workflow=pin((B/'workflow.yml').read_bytes()),controller_review=pin((B/'controller_review.json').read_bytes()),root_review=pin((B/'root_final_review.json').read_bytes()),actual_single_preparation=pin((B/'preflight/evidence/preparation.json').read_bytes()),native_plan=dict(compiles=2,official_same_object_replays=2,complete_three_endpoint_audits=1,old_native=0),activation='Pending immutable full readback, fresh same-branch ref, zero candidate-head runs and same-route terminal check. No extra source in this cohort.')
c['pending_forward_fifth_support'].update(status='COMPLETE_SCALAR_AND_PHYSICAL_SOURCE_NATIVE_PENDING',physical_obligation='Complete two-endpoint physical source now binds all three ports to the same actual successive full words; accepted complete grammar supplies the low third output. Actual196 endpoint intersects with the same-row two-incoming bound.',new_pins={n:pin((D/n).read_bytes()) for n in new_names[2:6]})
c['fifth_seven_sharpness_control']=dict(status='ONE_EXACT_ORDINARY_ARITHMETIC_HISTORY_PASSES_LEAN_SOURCE_PENDING',seed=2527910000,orbit=[2527910000,2528107252,5055125504,9110341009,18111771128,100229482309,1003514404310,1137558557311],widths=[10,10,10,10,11,12,13,13],clock='0001110',all_mod11_zero=True,mod9=[8,7,5,1,2,4,8,7],first_palindrome=7,target_time=3,target_profile=[18,1,1,1,7,7,1,1,1,18],significance='Fifth7 survives three actual incoming nongrowth steps, all stated modular conditions and the1110 first-palindrome tail. It cannot be excluded by those premises alone. No actual196 integer-orbit membership is claimed.',pins={n:pin((D/n).read_bytes()) for n in new_names[6:]},coordination_events=[5499,5511])
c['checkpoint_publication_policy']='Actual sources, fixed controls, reviews, failed-process evidence and exact cleanup receipt preserved. This candidate changes the sole finite workflow to already-reviewed2/3 scope; the prior retry is terminal. No main change and no mathematical acceptance by publication.'
(CP/'CONTINUATION_32.json').write_text(json.dumps(c,indent=2,sort_keys=True)+'\n');add(CP/'CONTINUATION_32.json');add(Path(__file__))
payload=CP/'checkpoint32_publication_payload.json';payload.write_text(json.dumps(list(rows.values()),ensure_ascii=False))
print(json.dumps(dict(rows=len(rows),payload=pin(payload.read_bytes()),continuation=pin((CP/'CONTINUATION_32.json').read_bytes()))))
