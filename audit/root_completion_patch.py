#!/usr/bin/env python3
"""Reconcile the final three-source intake against the audited published snapshot."""
import argparse, copy, hashlib, json, os, pathlib, re, subprocess
p=argparse.ArgumentParser()
for name in ('root','tooling-log','rules-report','data-file'):
    p.add_argument('--'+name,type=pathlib.Path,required=True)
a=p.parse_args(); root=a.root.resolve(); d=json.loads(a.data_file.read_bytes())
parent=d['organization_parent']; source=d['source_commit']; previous=d['base_commit']
assert (parent,source,previous)==('06cb407aabc0d84d11b574b14bdc66c34f7188d5','1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86','94b921834d08a668fdba67f352c8781d37457b70')
def sha(raw):return hashlib.sha256(raw).hexdigest()
def git(*args):return subprocess.check_output(['git','-C',str(root),*args])
paths=['README.md','docs/CURRENT_STATE.md','docs/RESEARCH_GUIDE.md','docs/VERIFICATION.md','docs/MAINTENANCE.md','docs/PRESERVATION.md','docs/verification_evidence.json','docs/audit/preservation_changes.json']
out={}
for name in paths:
    raw=(root/name).read_bytes()
    assert raw==git('show',parent+':'+name),'Unexpected owned edit: '+name
    out[name]=raw.decode()
e=json.loads(out['docs/verification_evidence.json'])
pres=json.loads(out['docs/audit/preservation_changes.json'])
assert e['current_active_scope']['completed_lean_modules']==6812 and e['current_active_scope']['pending_modules']==0
assert pres['integration_parent']==previous and len(pres['concurrent_research_commits'])==215
pb=(root/d['preceding_binding']).read_bytes()
assert sha(pb)==d['preceding_binding_sha256']
assert pb==git('show',parent+':'+d['preceding_binding'])
br=(root/d['binding_path']).read_bytes(); b=json.loads(br)
assert b['status']=='passed' and b['organization_parent_commit']==parent and b['current_upstream_commit']==source
assert b['current_scope']==d['scope']=={'active_lean_modules':6815,'registered_projects':549,'endpoint_registrations':12138,'unique_endpoint_names':11541,'missing_modules':[],'missing_project_contracts':[]}
assert b['verified_baseline']['binding_path']==d['preceding_binding'] and b['verified_baseline']['binding_sha256']==sha(pb)
assert b['verified_baseline']['published_commit']==parent
assert b['no_new_compilation_claimed'] is True and not b['pending_modules'] and not b['pending_endpoint_registrations']
assert set(v['project'] for v in b['completed_current_gates'])=={'Actual196NativeSuffixCore','W20ScalarT240OuterJoint53To61'}
assert (len(d['commits']),len(d['added']),len(d['generated']),len(d['modified']))==(14,43,11,0)
expected={}
for kind in ('added','generated'):
    for row in d[kind]:
        assert row['path'] not in expected
        expected[row['path']]='A' if kind=='added' else 'M'
        assert git('rev-parse',source+':'+row['path']).decode().strip()==row['git_blob_sha']
rawdelta=git('diff','--name-status','--no-renames','-z',previous,source).decode().rstrip('\0').split('\0')
assert {rawdelta[i+1]:rawdelta[i] for i in range(0,len(rawdelta),2)}==expected
actual_commits=git('rev-list',previous+'..'+source).decode().split()
assert len(actual_commits)==14 and set(actual_commits)==set(d['commits'])
lb=a.tooling_log.read_bytes(); log=lb.decode(); m=re.search(r'Ran (\d+) tests in ([\d.]+)s',log)
assert m and int(m[1])==147 and log.rstrip().endswith('OK')
assert sha(lb)==d['previous_audit']['tooling_log_sha256']==e['current_organization_checks']['tooling_log_sha256']
for name,expected_hash in e['current_organization_checks']['tooling_inputs'].items():
    assert sha((root/name).read_bytes())==expected_hash,'Cannot reuse tooling evidence after change: '+name
rb=a.rules_report.read_bytes(); rules=json.loads(rb)
assert rules['status']=='passed' and not rules['errors'] and rules['phases']['rules']['status']=='passed'
assert (len(rules['source_modules_sha256']),rules['registered_projects'],rules['registered_endpoint_entries'])==(6815,549,12138)
for name,expected_hash in b['verification_tools_sha256'].items():assert sha((root/name).read_bytes())==expected_hash
for old,new in ((d['old_banner'],d['banner']),(d['old_intake_banner'],d['intake_banner'])):
    assert out['README.md'].count(old)==1
    out['README.md']=out['README.md'].replace(old,new,1)
for name in ('docs/CURRENT_STATE.md','docs/RESEARCH_GUIDE.md'):
    assert out[name].count(d['old_section'])==1
    out[name]=out[name].replace(d['old_section'],d['new_section'],1)
assert out['docs/VERIFICATION.md'].count(d['old_section'])==1
out['docs/VERIFICATION.md']=out['docs/VERIFICATION.md'].replace('# Verification evidence\n\n','# Verification evidence\n\n'+d['new_section']+'\n\n',1).replace('## Completed source evidence through 94b92183','## Historical completed source evidence through 94b92183',1)
table='| Canonical family | Verified contribution | Remaining mathematical boundary |\n| --- | --- | --- |\n'
assert out['docs/RESEARCH_GUIDE.md'].count(table)==1
out['docs/RESEARCH_GUIDE.md']=out['docs/RESEARCH_GUIDE.md'].replace(table,table+d['family_rows'],1)
needle='[latest completed binding](audit/final_concurrent_intake_binding.json)\nfor the documented 6,812-module scope at 94b92183'
assert out['docs/MAINTENANCE.md'].count(needle)==1
out['docs/MAINTENANCE.md']=out['docs/MAINTENANCE.md'].replace(needle,'[latest completed binding](audit/end_head_intake_binding.json)\nfor the documented 6,815-module scope at 1ee8e0cb',1)

out['docs/PRESERVATION.md']=out['docs/PRESERVATION.md'].rstrip()+'''

## Publication-head reconciliation through 1ee8e0cb

The [latest intake ledger](audit/end_head_intake_sources.json) accounts for all 43 added paths 和 eleven generated revisions in the final 14-commit source delta. The published 06cb407a organization snapshot, its complete independent audit, its immutable 6,812-module binding 和 all earlier research histories remain preserved. The added object archive receives a complete member-level integrity audit.

The [latest binding](audit/end_head_intake_binding.json) checks the three new formal modules 和 six registered endpoints against their actual canonical receipts, source bytes, dependencies 和 accepted replay identities. The NativeSuffix composition result remains generic; the Joint53–61 result remains a necessary cap restriction. Current report/checkpoint status notes link the successful reconciliation while retaining the previous pending wording as history.

Two further publication workflows reuse the canonical OUTPUTS tuple. All explicit research staging paths 和 proof gates remain unchanged. The archive guide now distinguishes the original successful helper bytes from the one-byte EOF normalization already recorded in the preceding audit; its executable AST is unchanged.

The 147-test tooling evidence is reused only after every recorded tooling input 和 the original test-log digest match the passed snapshot. Source rules, catalogs, references, checkpoints, preservation 和 the complete independent tree audit are checked for the new integrated state.
'''
assert 'completed_06cb_scope' not in e
e['completed_06cb_scope']=copy.deepcopy(e['current_active_scope'])
e['completed_06cb_active_binding']=copy.deepcopy(e['completed_active_evidence_binding'])
e['completed_06cb_organization_checks']=copy.deepcopy(e['current_organization_checks'])
e['completed_06cb_organization_audit']={'commit':parent,'tree':'9e52ef6e913ac39600890ee7059b619460076139','run_id':51585764406,'job_id':159438636767,'status':'passed','full_report_sha256':d['previous_audit']['full_report_sha256'],'compact_receipt_sha256':'7ca6538d5afb93dc5c6645790ba99a4d5f8e48093d4fa40bda8e50ce3a3a2c30','reference_count':13231,'reference_errors':0,'unresolved_literal_paths':0}
e['current_base_commit']=source; e['organization_review_scope_commit']=source
e['current_active_scope'].update({'active_lean_modules':6815,'completed_lean_modules':6815,'registered_groups':549,'completed_registered_groups':549,'endpoint_registrations':12138,'completed_endpoint_registrations':12138,'unique_endpoint_names':11541,'additional_modules':3,'additional_endpoint_registrations':6,'pending_modules':0,'pending_endpoint_registrations':0,'latest_source_binding':d['binding_path'],'preceding_complete_binding':d['preceding_binding'],'review_scope_commit':source,'proof_coverage_status':'completed-source-bound-evidence-union','fresh_full_build_claimed_by_this_record':False,'later_additions_outside_this_review':True,'historical_archive_full_verification_complete':False})
e['completed_active_evidence_binding']={'status':'passed','binding_path':d['binding_path'],'binding_sha256':sha(br),'target_organization_commit':parent,'source_commit':source,'composition_run_id':int(os.environ['GITHUB_RUN_ID']),'new_compilation_claimed':False,'published_completion_commit':None,'verified_baseline':copy.deepcopy(b['verified_baseline']),'completed_gate_receipts':copy.deepcopy(b['completed_current_gates'])}
publishers=[];assert len(d['publishers'])==2
for row in d['publishers']:
    name=row['path']
    assert git('rev-parse',source+':'+name).decode().strip()==row['before_git_blob']
    assert git('hash-object',name).decode().strip()==row['after_git_blob'],'Unexpected publisher bytes: '+name
    record=copy.deepcopy(row);record['after_sha256']=sha((root/name).read_bytes());publishers.append(record)
assert e['catalog_publisher_consolidation']['total_reviewed_workflows']==24
e['catalog_publisher_consolidation'].update({'end_head_publishers':publishers,'total_reviewed_workflows':26,'end_head_source_commit':source})
normalizations=copy.deepcopy(d['previous_audit']['archive_helper_eof_normalizations'])
assert len(normalizations)==3
for row in normalizations:
    assert row['removed_bytes']==1 and row['ast_equivalent'] is True
    assert sha((root/row['path']).read_bytes())==row['after_sha256']
e['archive_serial_execution_integration']['eof_normalizations']=normalizations
e['archive_serial_execution_integration']['normalization_evidence_commit']=parent
e['archive_serial_execution_integration']['original_successful_helper_sha256']='6af4304edc5dd6d23f64c53b37ca8c36ac4afadd47f9e0c8cb12dca77b474b53'
c=e['current_organization_checks']
c.update({'source_rules_integrated_upstream_commit':source,'source_rules_worktree_base_commit':rules['source_commit'],'source_rules_lean_modules':6815,'source_rules_registered_groups':549,'source_rules_endpoint_registrations':12138,'source_rules_status':'passed','source_rules_prove_compilation':False,'source_rules_report_sha256':sha(rb),'tooling_regression_tests':147,'tooling_regression_status':'passed','tooling_regression_seconds':float(m[2]),'tooling_log_sha256':sha(lb),'tooling_evidence_reused':True,'tooling_evidence_source_commit':parent,'tooling_evidence_run_id':51585764406,'tooling_evidence_job_id':159438636767,'tooling_inputs_unchanged_since_completed_run':True})
out['docs/verification_evidence.json']=json.dumps(e,indent=2,sort_keys=True)+'\n'
ledger_path='docs/audit/end_head_intake_sources.json'
assert not (root/ledger_path).exists()
ledger={'schema':'p196-organization-source-intake-v1','status':'exact-source-intake-reconciled','organization_parent_commit':parent,'source_commit':source,'preceding_source_commit':previous,'upstream_added_files':d['added'],'upstream_generated_revisions':d['generated'],'upstream_nongenerated_revisions':[],'concurrent_commits':d['commits'],'identity_scope':'Original upstream identities before scoped organizational status annotations; canonical file catalog records current bytes.','completed_binding':d['binding_path'],'completed_binding_sha256':sha(br),'completed_source_scope':b['current_scope'],'preceding_intake':'docs/audit/final_concurrent_intake_sources.json','later_research_outside_this_scope':True,'P196_resolved':False}
out[ledger_path]=json.dumps(ledger,indent=2,sort_keys=True)+'\n'
assert not set(d['commits']) & set(pres['concurrent_research_commits'])
pres['concurrent_research_commits'].extend(d['commits']);pres['integration_parent']=source
assert parent not in pres['integrated_organization_commits']
pres['integrated_organization_commits'].append(parent)
for row in pres['changes']:
    if row['current_path']=='README.md':row['current_sha256']=sha(out['README.md'].encode())
out['docs/audit/preservation_changes.json']=json.dumps(pres,indent=2,sort_keys=True)+'\n'
for name,body in out.items():(root/name).write_text(body,encoding='utf-8')
print(json.dumps({'status':'applied','organization_parent':parent,'source_commit':source,'current_scope':b['current_scope'],'completed_binding_sha256':sha(br),'preceding_binding_sha256':sha(pb),'tooling_tests':147,'tooling_evidence_reused_from_run':51585764406,'tooling_log_sha256':sha(lb),'source_rules_report_sha256':sha(rb),'publisher_workflows':26,'pending_modules':0,'files':[{'path':name,'sha256':sha((root/name).read_bytes())} for name in out]},sort_keys=True))
