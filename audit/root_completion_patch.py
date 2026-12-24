#!/usr/bin/env python3
"""Guarded organization reconciliation of the exact ebec source scope."""
import argparse, copy, hashlib, json, pathlib, re, subprocess
p=argparse.ArgumentParser()
for key in ('root','tooling-log','rules-report','data-file'):
    p.add_argument('--'+key,type=pathlib.Path,required=True)
a=p.parse_args(); root=a.root.resolve()
parent='f58b929398c1b373881d6bbc1c5786f645c6ff60'
research='ebecf62e083034c8faae625e69c190530974ed38'
binding='docs/audit/final_intake_binding.json'
paths=['README.md','docs/CURRENT_STATE.md','docs/RESEARCH_GUIDE.md','docs/VERIFICATION.md','docs/PRESERVATION.md','docs/audit/preservation_changes.json','docs/verification_evidence.json','docs/MAINTENANCE.md']
old={}
for name in paths:
    raw=(root/name).read_bytes()
    assert raw==subprocess.check_output(['git','-C',str(root),'show',parent+':'+name]),'Unexpected owned edit: '+name
    old[name]=raw.decode()
out=dict(old); d=json.loads(a.data_file.read_bytes())
assert len(d['added'])==48 and len(d['commits'])==16 and len(d['generated'])==9
bb=(root/binding).read_bytes(); b=json.loads(bb)
assert hashlib.sha256(bb).hexdigest()=='5083d1056adb5f77fe9d01fcd9708ee920b7c0825b3b4acbb2c89f5234e6d0cc'
assert b['status']=='passed' and b['organization_parent_commit']==parent and b['current_upstream_commit']==research
assert b['current_scope']=={'active_lean_modules':6791,'endpoint_registrations':12084,'registered_projects':544,'unique_endpoint_names':11487,'missing_modules':[],'missing_project_contracts':[]}
assert b['no_new_compilation_claimed'] and not b['pending_modules'] and not b['pending_endpoint_registrations']
assert b['dependency_review']['all_existing_sources_and_contracts_unchanged']
assert b['dependency_review']['new_group_accepted_keys_match_fresh_replay']
assert b['dependency_review']['selected_dependency_closures_current']
lb=a.tooling_log.read_bytes(); log=lb.decode(); m=re.search(r'Ran (\d+) tests in ([\d.]+)s',log)
assert m and int(m[1])>=135 and log.rstrip().endswith('OK'),'Complete tooling pass required'
rb=a.rules_report.read_bytes(); r=json.loads(rb)
assert r['status']=='passed' and not r['errors'] and r['phases']['rules']['status']=='passed'
assert len(r['source_modules_sha256'])==6791 and r['registered_projects']==544 and r['registered_endpoint_entries']==12084
for name,expected in b['verification_tools_sha256'].items():
    assert hashlib.sha256((root/name).read_bytes()).hexdigest()==expected,name
out['README.md'],n=re.subn(r'(?m)^\*\*Verified active scope:\*\*[^\n]+',lambda _:d['banner'],out['README.md']); assert n==1
out['README.md'],n=re.subn(r'(?m)^\*\*Preserved research intake:\*\*[^\n]+',lambda _:d['intake_banner'],out['README.md']); assert n==1
for name in ('docs/CURRENT_STATE.md','docs/RESEARCH_GUIDE.md'):
    assert out[name].count(d['old_section'])==1
    assert old['docs/VERIFICATION.md'].count(d['old_section'])==1
    out[name]=out[name].replace(d['old_section'],d['new_section'],1)
out['docs/VERIFICATION.md']=out['docs/VERIFICATION.md'].replace('# Verification evidence\n\n','# Verification evidence\n\n'+d['new_section']+'\n\n',1).replace('## Completed active-source evidence at 485abd03','## Historical completed source evidence at 485abd03',1)
table='| Canonical family | Verified contribution | Remaining mathematical boundary |\n| --- | --- | --- |\n'
assert out['docs/RESEARCH_GUIDE.md'].count(table)==1
out['docs/RESEARCH_GUIDE.md']=out['docs/RESEARCH_GUIDE.md'].replace(table,table+d['family_rows'],1)
needle='[completed current binding](audit/post_review_proof_binding.json)\nfor the documented 6,784-module union'
assert out['docs/MAINTENANCE.md'].count(needle)==1
out['docs/MAINTENANCE.md']=out['docs/MAINTENANCE.md'].replace(needle,'[latest completed binding](audit/final_intake_binding.json)\nfor the documented 6,791-module scope at ebecf62e',1)
out['docs/PRESERVATION.md']=out['docs/PRESERVATION.md'].rstrip()+'''

## Bounded reconciliation through ebecf62e

The completed organization snapshot f58b929398c1b373881d6bbc1c5786f645c6ff60 retains its independent audit 和 immutable 6,784-module proof binding. The [new source-intake ledger](audit/final_intake_sources.json) records all 48 additional upstream paths 和 nine generated-file revisions in the exact ebecf62e source scope. Failed elaborations, resource failures, source-recovery records 和 original numeric controls remain preserved. Scoped source-map notes retain the original report bodies.

The [completed extension](audit/final_intake_binding.json) reconciles seven added Lean modules 和 53 endpoint registrations. The positive-sample fresh-proof run completed its proof gates before a later nonforce publication race; its subsequently reused keys were matched to that fresh successful replay. This history is not relabeled as an entirely successful workflow. The OuterThird49 receipts separately preserve fresh replay 和 later exact-key reuse.

Current-state pages now state the exact source cutoff; research published later is outside this frozen binding until separately reconciled. Earlier completed/pending boundaries remain in the canonical verification history. No proof, executable registry contract, source archive or acceptance rule was changed by this reconciliation.
'''

e=json.loads(old['docs/verification_evidence.json'])
assert e['current_active_scope']['completed_lean_modules']==6784 and e['current_active_scope']['pending_modules']==0
assert 'completed_f58_scope' not in e
e['completed_f58_scope']=copy.deepcopy(e['current_active_scope'])
e['completed_f58_organization_checks']=copy.deepcopy(e['current_organization_checks'])
e['completed_f58_active_binding']=copy.deepcopy(e['completed_active_evidence_binding'])
e['completed_f58_organization_audit']={'commit':parent,'tree':'a17097a7149205f7be320ba7ce1fd30386c995b8','run_id':51575367158,'job_id':159403943341,'status':'passed','independent_full_report_sha256':'3ac2fcf78d171f2a0f3adedc754438369ade1bd59bf90fb6a787850290ee8933','compact_receipt_sha256':'2a7ded48266dd3c15c252e36a6a752815cbd6cd2939000af630ee9c1d1966838','reference_count':13053,'reference_errors':0,'unresolved_literal_paths':0,'legacy_phase_message_note':'One retained compact phase string stated an older pending count; the structured binding and validated source coverage establish6784 completed and0 pending in that exact scope.'}
e['current_base_commit']=research
e['organization_review_scope_commit']=research
scope=e['current_active_scope']
scope.update({'active_lean_modules':6791,'completed_lean_modules':6791,'registered_groups':544,'completed_registered_groups':544,'endpoint_registrations':12084,'completed_endpoint_registrations':12084,'unique_endpoint_names':11487,'additional_modules':7,'additional_endpoint_registrations':53,'pending_modules':0,'pending_endpoint_registrations':0,'latest_source_binding':binding,'preceding_complete_binding':'docs/audit/post_review_proof_binding.json','review_scope_commit':research,'proof_coverage_status':'completed-source-bound-evidence-union','fresh_full_build_claimed_by_this_record':False,'later_additions_outside_this_review':True,'historical_archive_full_verification_complete':False})
scope.pop('preceding_pending_binding',None)
e['completed_active_evidence_binding']={'status':'passed','binding_path':binding,'binding_sha256':hashlib.sha256(bb).hexdigest(),'target_organization_commit':parent,'source_commit':research,'composition_run_id':51577589062,'composition_job_id':159411348555,'new_compilation_claimed':False,'published_completion_commit':None,'verified_baseline':b['verified_baseline'],'completed_gate_receipts':[{key:g[key] for key in ('project','role','run_id','job_id','report_path','report_sha256','fresh_replays','accepted_keys')} for g in b['completed_current_gates']]}
c=e['current_organization_checks']
c.update({'source_rules_integrated_upstream_commit':research,'source_rules_worktree_base_commit':r['source_commit'],'source_rules_lean_modules':6791,'source_rules_registered_groups':544,'source_rules_status':'passed','source_rules_prove_compilation':False,'source_rules_report_sha256':hashlib.sha256(rb).hexdigest(),'tooling_regression_tests':int(m[1]),'tooling_regression_seconds':float(m[2]),'tooling_regression_status':'passed','tooling_log_sha256':hashlib.sha256(lb).hexdigest()})
for name in c['tooling_inputs']:
    c['tooling_inputs'][name]=hashlib.sha256((root/name).read_bytes()).hexdigest()
workflow='.github/workflows/verify.yml'
assert subprocess.check_output(['git','-C',str(root),'hash-object',workflow],text=True).strip()=='4b1212f44706d204d02f5c3402eab42d29220f15','Unexpected verify workflow edit'
out['docs/verification_evidence.json']=json.dumps(e,indent=2,sort_keys=True)+'\n'
intake_path='docs/audit/final_intake_sources.json'
assert not (root/intake_path).exists(),'Do not overwrite an earlier intake ledger'
intake={'schema':'p196-organization-source-intake-v1','status':'exact-source-intake-reconciled','organization_parent_commit':parent,'source_commit':research,'upstream_added_files':d['added'],'upstream_generated_revisions':d['generated'],'concurrent_commits':d['commits'],'identity_scope':'Original incoming upstream Git blobs, before scoped organizational annotations; current bytes are accounted for by the generated catalog.','completed_binding':binding,'completed_binding_sha256':hashlib.sha256(bb).hexdigest(),'completed_source_scope':b['current_scope'],'preceding_intake':'docs/audit/post_review_intake.json','later_research_outside_this_scope':True,'P196_resolved':False}
out[intake_path]=json.dumps(intake,indent=2,sort_keys=True)+'\n'
pres=json.loads(old['docs/audit/preservation_changes.json'])
assert pres['integration_parent']=='485abd0364fe5188b996da7f0bf326c3b5fc8a7c'
assert len(pres['concurrent_research_commits'])==166
assert not (set(d['commits']) & set(pres['concurrent_research_commits']))
pres['concurrent_research_commits'].extend(d['commits'])
pres['integration_parent']=research
assert parent not in pres['integrated_organization_commits']
pres['integrated_organization_commits'].append(parent)
updated=[]
for row in pres['changes']:
    name=row['current_path']
    if name in out and name!='docs/audit/preservation_changes.json':
        row['current_sha256']=hashlib.sha256(out[name].encode()).hexdigest(); updated.append(name)
assert updated==['README.md'],('Unexpected original-file update scope',updated)
out['docs/audit/preservation_changes.json']=json.dumps(pres,indent=2,sort_keys=True)+'\n'
for name,body in out.items():
    (root/name).write_text(body,encoding='utf-8')
print(json.dumps({'status':'applied','organization_parent':parent,'source_commit':research,'files':[{'path':name,'sha256':hashlib.sha256((root/name).read_bytes()).hexdigest()} for name in out],'tooling_tests':int(m[1]),'rules_report_sha256':hashlib.sha256(rb).hexdigest(),'completed_binding_sha256':hashlib.sha256(bb).hexdigest(),'pending_modules':0},sort_keys=True))
