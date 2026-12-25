"""Version the established source assembler; no proof or intake execution."""
from pathlib import Path
import ast,hashlib,json,re
HERE=Path(__file__).resolve().parent
old=HERE.parent/'completion23_source_preparation/frozen/source_transport/assemble.py'
assert hashlib.sha256(old.read_bytes()).hexdigest()=='0219a32c35cb5b3d7ebe365b19cad181fc60c69edc1753e35883cb5e5723c51c'
s=old.read_text(); c=json.loads((HERE/'context_binding.json').read_bytes())
def one(a,b):
    global s
    assert s.count(a)==1,(a,s.count(a));s=s.replace(a,b)
def many(a,b):
    global s
    assert a in s,a;s=s.replace(a,b)
for a,b in [('completion23','__NEXT__'),('completion22','completion23'),('__NEXT__','completion24'),
            ('Completion23','__NEXT__'),('Completion22','Completion23'),('__NEXT__','Completion24'),
            ('source23','__NEXT__'),('source22','source23'),('__NEXT__','source24'),
            ('original23','__NEXT__'),('original22','original23'),('__NEXT__','original24'),
            ('accepted337','accepted352'),('accepted9','accepted15')]:s=s.replace(a,b)
many('bcb6ba2f29971c04a54a67043661bfba7663a1ad33bfa1cbacc3ff42fbcdcd77',c['accepted352_core_sha256'])
many('aceb78c006bd73d417ffc90df49daba74bc1ac5b1cc8c46bac1e08d5fc891d42','e7bac3c2e46115d6bb5769ab49d4a4f8eaf1d757ea64388f69ce32e6fa0aae1a')
many('b2fa6bff658023f511cccaff90cc4e2a86923f4dd42e8b30ecaef7d7d8885a55',c['original_gate_sha256'])
many('6dba7203b4e75d532d8fbd6c0667ec94a33b88f20a490962f367f51bddee6866',c['completion23_original_bindings_sha256'])
one("len(accepted)==337,'Core count'","len(accepted)==352,'Core count'")
one("len(nonpasses)==16 and gate['new_objects_checked']==9 and gate['endpoint_audits_checked']==20","len(nonpasses)==16 and gate['new_objects_checked']==15 and gate['endpoint_audits_checked']==33")
one("==5,'Five actual failures required'","==4,'Four actual failures required'")
one("blocked_count==11,'Eleven actual blocked sources required'","blocked_count==12,'Twelve actual blocked sources required'")
many("INPUT/'failures22'","INPUT/'failures23'")
one("blocked_count=sum(r['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS' for r in nonpasses)","blocked_count=sum(r['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS' for r in nonpasses)\npreventive_count=sum(bool(r.get('preventive_delta')) for r in plan['previous_targets'])\nunchanged_blocked_count=blocked_count-preventive_count")
one("repaired=record['status']=='FAILED_NOT_ACCEPTED'","repaired=record['status']=='FAILED_NOT_ACCEPTED'\n    preventive=bool(entry.get('preventive_delta'))\n    need(not(repaired and preventive),'Actual failure misclassified as preventive')")
one("'scope':'repaired_actual_failure' if repaired else 'unchanged_original_blocked_target'","'scope':'repaired_actual_failure' if repaired else 'preventive_original_blocked_target' if preventive else 'unchanged_original_blocked_target'")
one("    else:\n        need(entry['source_sha256']==before['source_sha256'],'Blocked source changed')", "    elif preventive:\n        need(record['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS','Preventive source was not originally blocked')\n        need(entry['source_sha256']!=before['source_sha256'],'Preventive delta is empty')\n        need(lexer.imports(read(entry['source_path'],entry['source_sha256']).decode())==before['imports'],'Preventive imports differ')\n        for r in entry['reviews']:adopted.append(review(r['path'],r['sha256'],short+'_preventive_'+r['sha256'][:12]+'.json'))\n        for f in entry['history_files']:cp(f['path'],'lineage/preventive_blocked/'+short+'/'+f['archive_path'],f['sha256'])\n        put('lineage/preventive_blocked/'+short+'/original_blocked_record.json',enc(record))\n        put('lineage/preventive_blocked/'+short+'/source.before.lean.txt',read(OLD/before['source_path'],before['source_sha256']))\n        provenance['preventive_origin']=entry['origin']\n        provenance['observed_own_compile_failure']=False\n        provenance['missing_imports_at_original_attempt']=record['missing_imports']\n    else:\n        need(entry['source_sha256']==before['source_sha256'],'Blocked source changed')")
start=s.index('# Exact accepted import tuples')
stop=s.index('need(all(coverage.get',start)
s=s[:start]+'''# Metadata continuity only. No accepted object is copied or executed.
prior=json.loads(read(OLD/'accepted337_core.json','bcb6ba2f29971c04a54a67043661bfba7663a1ad33bfa1cbacc3ff42fbcdcd77'))
prior_rows={r['module']:r for r in prior['pairs']}
need(len(prior_rows)==337 and all(accepted.get(m)==r for m,r in prior_rows.items()),'Original337 tuples changed')
new_passes=[r for r in gate['targets'] if r['status']=='PASSED']
need(len(new_passes)==15 and set(accepted)-set(prior_rows)=={r['module'] for r in new_passes},'Accepted15 union differs')
for r in new_passes:
    row=accepted[r['module']];before=old_rows[r['module']]
    need(row['source_sha256']==r['source_sha256']==before['source_sha256'] and row['object_sha256']==r['object_sha256'],'Original accepted15 tuple differs')
    need(row['imports']==before['imports'],'Original accepted15 import order differs')
for module in direct:
    row=accepted[module]
    need(all(re.fullmatch('[0-9a-f]{64}',row[k]) for k in ['source_sha256','object_sha256']),'Malformed accepted tuple')
    need(isinstance(row['imports'],list),'Malformed accepted import list')
''' + s[stop:]
library_line=next(line for line in s.splitlines() if line.startswith('library_raw='))
one(library_line,"library_raw=read(TERM/'accepted15_library_preservation_receipt.json','"+c['accepted15_library_preservation_receipt_sha256']+"')")
one("put('context/selection_plan.json',enc(plan))","put('context/selection_plan.json',enc(plan))\nput('context/source_assembly_binding.json',read(HERE/'context_binding.json'))\nput('context/root_original_evidence_review.json',read(TERM/'root_original_evidence_review.json','"+c['root_original_evidence_review_sha256']+"'))")
one("put('source_transport/stage_inputs.py',read(HERE/'stage_inputs.py'))","put('source_transport/stage_inputs.py',read(HERE/'stage_inputs.py'))\nput('source_transport/add_reviewed_late_sources.py',read(HERE/'add_reviewed_late_sources.py'))\nfor optional_name in ['blocked_preventive_sources.json','optional_reviewed_sources.json']:\n    if (HERE/optional_name).exists():put('context/'+optional_name,read(HERE/optional_name))")
for a,b in [('51696466392',str(c['original_run'])),('159807220276',str(c['original_job'])),('17813351885',str(c['original_artifact'])),('d7fe0882ea9e69de10b25057f3538d35953da4f342311e9be4b4d1f43f2b0bd5',c['original_artifact_sha256'])]:many(a,b)
for a,b in [("'original_passes':9","'original_passes':15"),("'original_endpoint_audits':20","'original_endpoint_audits':33"),("'original_failed':5","'original_failed':4"),("'original_blocked':11","'original_blocked':12"),("'previous_accepted_count':328","'previous_accepted_count':337"),("'new_original_passes':9","'new_original_passes':15"),("'new_original_endpoint_audits':20","'new_original_endpoint_audits':33"),("'accepted_count':337","'accepted_count':352"),("'accepted_pairs':337","'accepted_pairs':352")]:one(a,b)
many('Exact337 core; prior328 continuity plus original accepted15 gate/source/import tuples.','Exact352 core; prior337 continuity plus original accepted15 gate/source/import tuples.')
many('Exact337 supplies accepted dependencies','Exact352 supplies accepted dependencies')
one("'ten_ten_whole_prefix_follow_on_selected':True","'local_head_controls_are_not_physical_return_witnesses':True")
one("'previously_blocked_targets':blocked_count","'previously_blocked_targets':blocked_count,'unchanged_blocked_targets':unchanged_blocked_count,'reviewed_preventive_blocked_deltas':preventive_count")
one("'actual_failure_sources_receipts_logs_preserved':repaired_count","'actual_failure_sources_receipts_logs_preserved':repaired_count,'reviewed_preventive_blocked_deltas':preventive_count")
many("{blocked_count} unchanged blocked targets","{unchanged_blocked_count} unchanged blocked targets, {preventive_count} reviewed preventive blocked deltas")
start=s.index("'findings':['Only the sixteen")
stop=s.index(",'limitations':",start)
s=s[:start]+"'findings':[f'Only the sixteen original Completion23 nonpasses and {len(plan[\"new_targets\"])} independently reviewed new sources are selected.','All four actual failed sources, full original diagnostics and reviewed proof-only successors are retained.',f'The original blocked set contains {unchanged_blocked_count} unchanged sources and {preventive_count} explicitly reviewed preventive deltas. No own compilation failure is invented for a blocked source.','The fifteen original successes are supplied exclusively through exact352; no accepted source is scheduled for a new proof.','Every selected import closes over exact352 and the topologically ordered new sources. The full116-file predecessor packet remains immutable.','Head, closing-prefix and late-prefix consumers retain the SAME original Q, genuine widths, guard directions and actual shared-column carries.','The three local head controls and conditional word-algebra helpers do not assert physical-cap or full-return existence.','Historical template08b3 has its separate original acceptance receipt; it is not inserted into the actual dependency closure.']"+s[stop:]
# Fail closed on stale cohort facts while preserving legitimate prior337 bindings.
for stale in ['completion22','Completion22','original22','source22','accepted9','accepted328','Exact337 supplies','previous_accepted_count\":328']:
    assert stale not in s,stale
ast.parse(s)
(HERE/'assemble.py').write_text(s)
print('Prepared Completion24 data-only assembler; no proof or intake executed.')
