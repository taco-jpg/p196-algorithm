#!/usr/bin/env python3
"""Reconcile the latest publication intake against the audited published snapshot."""
import argparse, copy, hashlib, json, os, pathlib, re, subprocess
p=argparse.ArgumentParser()
for name in ('root','tooling-log','rules-report','data-file'):
    p.add_argument('--'+name,type=pathlib.Path,required=True)
a=p.parse_args(); root=a.root.resolve(); d=json.loads(a.data_file.read_bytes())
parent=d['organization_parent']; source=d['source_commit']; previous=d['base_commit']
assert (parent,source,previous)==('acf9249cd35f436167b9431e5bf6e112cf6c20d3','696a4dd23f2105cf35316b542ea4966293a0efa6','e4b55a89c9b44d6113286f0e20449848e0c7d1a0')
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
assert e['current_active_scope']['completed_lean_modules']==6825 and e['current_active_scope']['pending_modules']==0
assert pres['integration_parent']==previous and len(pres['concurrent_research_commits'])==250
pb=(root/d['preceding_binding']).read_bytes()
assert sha(pb)==d['preceding_binding_sha256']
assert pb==git('show',parent+':'+d['preceding_binding'])
br=(root/d['binding_path']).read_bytes(); b=json.loads(br)
assert b['status']=='passed' and b['organization_parent_commit']==parent and b['current_upstream_commit']==source
assert b['current_scope']==d['scope']=={'active_lean_modules':6858,'registered_projects':560,'endpoint_registrations':12213,'unique_endpoint_names':11616,'missing_modules':[],'missing_project_contracts':[]}
assert b['verified_baseline']['binding_path']==d['preceding_binding'] and b['verified_baseline']['binding_sha256']==sha(pb)
assert b['verified_baseline']['published_commit']==parent
assert b['no_new_compilation_claimed'] is True and not b['pending_modules'] and not b['pending_endpoint_registrations']
assert len(b['completed_current_gates'])==1
gate=b['completed_current_gates'][0]
assert (gate['project'],gate['source_commit'],gate['run_id'],gate['job_id'])==('F86CapStructuralRepair2',source,51594031307,159466137004)
assert (gate['modules'],gate['endpoints'],gate['fresh_replays'],gate['accepted_keys'])==(43,75,43,0)
assert (gate['added_modules'],gate['added_endpoints'])==(33,34)
assert set(gate['added_projects'])==set(d['added_projects']) and len(gate['projects'])==11
assert (b['added_module_count'],b['added_endpoint_registrations'])==(33,34)
assert gate['report_path']=='reports/research/F86CapStructuralRepair2/verification.json'
assert sha((root/gate['report_path']).read_bytes())==gate['report_sha256']
assert (len(d['commits']),len(d['added']),len(d['generated']),len(d['modified']))==(2,90,10,0)
expected={}
for kind in ('added','generated'):
    for row in d[kind]:
        assert row['path'] not in expected
        expected[row['path']]='A' if kind=='added' else 'M'
        assert git('rev-parse',source+':'+row['path']).decode().strip()==row['git_blob_sha']
rawdelta=git('diff','--name-status','--no-renames','-z',previous,source).decode().rstrip('\0').split('\0')
assert {rawdelta[i+1]:rawdelta[i] for i in range(0,len(rawdelta),2)}==expected
actual_commits=git('rev-list',previous+'..'+source).decode().split()
assert len(actual_commits)==2 and set(actual_commits)==set(d['commits'])
lb=a.tooling_log.read_bytes(); log=lb.decode(); m=re.search(r'Ran (\d+) tests in ([\d.]+)s',log)
assert m and int(m[1])==147 and log.rstrip().endswith('OK')
assert sha(lb)==d['previous_audit']['tooling_log_sha256']==e['current_organization_checks']['tooling_log_sha256']
for name,expected_hash in e['current_organization_checks']['tooling_inputs'].items():
    assert sha((root/name).read_bytes())==expected_hash,'Cannot reuse tooling evidence after change: '+name
rb=a.rules_report.read_bytes(); rules=json.loads(rb)
assert rules['status']=='passed' and not rules['errors'] and rules['phases']['rules']['status']=='passed'
assert (len(rules['source_modules_sha256']),rules['registered_projects'],rules['registered_endpoint_entries'])==(6858,560,12213)
for name,expected_hash in b['verification_tools_sha256'].items():assert sha((root/name).read_bytes())==expected_hash
for old,new in ((d['old_banner'],d['banner']),(d['old_intake_banner'],d['intake_banner'])):
    assert out['README.md'].count(old)==1
    out['README.md']=out['README.md'].replace(old,new,1)
for name in ('docs/CURRENT_STATE.md','docs/RESEARCH_GUIDE.md'):
    assert out[name].count(d['old_section'])==1
    out[name]=out[name].replace(d['old_section'],d['new_section'],1)
assert out['docs/VERIFICATION.md'].count(d['old_section'])==1
out['docs/VERIFICATION.md']=out['docs/VERIFICATION.md'].replace('# Verification evidence\n\n','# Verification evidence\n\n'+d['new_section']+'\n\n',1).replace('## Completed source evidence through e4b55a89','## Historical completed source evidence through e4b55a89',1)
table='| Canonical family | Verified contribution | Remaining mathematical boundary |\n| --- | --- | --- |\n'
assert out['docs/RESEARCH_GUIDE.md'].count(table)==1
out['docs/RESEARCH_GUIDE.md']=out['docs/RESEARCH_GUIDE.md'].replace(table,table+d['family_rows'],1)
needle='[latest completed binding](audit/publication_tail_binding.json)\nfor the documented 6,825-module scope at e4b55a89'
assert out['docs/MAINTENANCE.md'].count(needle)==1
out['docs/MAINTENANCE.md']=out['docs/MAINTENANCE.md'].replace(needle,'[latest completed binding](audit/concurrent_publication_binding.json)\nfor the documented 6,858-module scope at 696a4dd2',1)

out['docs/PRESERVATION.md']=out['docs/PRESERVATION.md'].rstrip()+'\n\n'+d['preservation_section'].rstrip()+'\n'
assert 'completed_e4b_organization_scope' not in e
e['completed_e4b_organization_scope']=copy.deepcopy(e['current_active_scope'])
e['completed_e4b_organization_active_binding']=copy.deepcopy(e['completed_active_evidence_binding'])
e['completed_e4b_organization_organization_checks']=copy.deepcopy(e['current_organization_checks'])
e['completed_e4b_organization_organization_audit']={'commit':parent,'tree':d['previous_audit']['expected_tree'],'run_id':51595270442,'job_id':159470302316,'status':'passed','full_report_sha256':d['previous_audit']['full_report_sha256'],'compact_receipt_sha256':'6e2ec63cb883122534795b5a0de8faa362c7c277de407db0d29fee970b7b7e25','reference_count':13378,'reference_errors':0,'unresolved_literal_paths':0}
e['current_base_commit']=source; e['organization_review_scope_commit']=source
e['current_active_scope'].update({'active_lean_modules':6858,'completed_lean_modules':6858,'registered_groups':560,'completed_registered_groups':560,'endpoint_registrations':12213,'completed_endpoint_registrations':12213,'unique_endpoint_names':11616,'additional_modules':33,'additional_endpoint_registrations':34,'pending_modules':0,'pending_endpoint_registrations':0,'latest_source_binding':d['binding_path'],'preceding_complete_binding':d['preceding_binding'],'review_scope_commit':source,'proof_coverage_status':'completed-source-bound-evidence-union','fresh_full_build_claimed_by_this_record':False,'later_additions_outside_this_review':True,'historical_archive_full_verification_complete':False})
e['completed_active_evidence_binding']={'status':'passed','binding_path':d['binding_path'],'binding_sha256':sha(br),'target_organization_commit':parent,'source_commit':source,'composition_run_id':int(os.environ['GITHUB_RUN_ID']),'new_compilation_claimed':False,'published_completion_commit':None,'verified_baseline':copy.deepcopy(b['verified_baseline']),'completed_gate_receipts':copy.deepcopy(b['completed_current_gates'])}
publishers=[];assert len(d['publishers'])==1
for row in d['publishers']:
    name=row['path']
    assert git('rev-parse',source+':'+name).decode().strip()==row['before_git_blob']
    assert git('hash-object',name).decode().strip()==row['after_git_blob'],'Unexpected publisher bytes: '+name
    record=copy.deepcopy(row);record['after_sha256']=sha((root/name).read_bytes());publishers.append(record)
assert e['catalog_publisher_consolidation']['total_reviewed_workflows']==31
e['catalog_publisher_consolidation'].update({'concurrent_publication_publishers':publishers,'total_reviewed_workflows':32,'concurrent_publication_source_commit':source})
normalizations=copy.deepcopy(e['archive_serial_execution_integration']['eof_normalizations'])
assert len(normalizations)==3
for row in normalizations:
    assert row['removed_bytes']==1 and row['ast_equivalent'] is True
    assert sha((root/row['path']).read_bytes())==row['after_sha256']
e['archive_serial_execution_integration']['eof_normalizations']=normalizations
e['archive_serial_execution_integration']['original_successful_helper_sha256']='6af4304edc5dd6d23f64c53b37ca8c36ac4afadd47f9e0c8cb12dca77b474b53'
c=e['current_organization_checks']
c.update({'source_rules_integrated_upstream_commit':source,'source_rules_worktree_base_commit':rules['source_commit'],'source_rules_lean_modules':6858,'source_rules_registered_groups':560,'source_rules_endpoint_registrations':12213,'source_rules_status':'passed','source_rules_prove_compilation':False,'source_rules_report_sha256':sha(rb),'tooling_regression_tests':147,'tooling_regression_status':'passed','tooling_regression_seconds':float(m[2]),'tooling_log_sha256':sha(lb),'tooling_evidence_reused':True,'tooling_evidence_source_commit':parent,'tooling_evidence_run_id':51585764406,'tooling_evidence_job_id':159438636767,'tooling_inputs_unchanged_since_completed_run':True})
out['docs/verification_evidence.json']=json.dumps(e,indent=2,sort_keys=True)+'\n'
ledger_path='docs/audit/concurrent_publication_sources.json'
assert not (root/ledger_path).exists()
ledger={'schema':'p196-organization-source-intake-v1','status':'exact-source-intake-reconciled','organization_parent_commit':parent,'source_commit':source,'preceding_source_commit':previous,'upstream_added_files':d['added'],'upstream_generated_revisions':d['generated'],'upstream_nongenerated_revisions':[],'concurrent_commits':d['commits'],'identity_scope':'Original upstream identities before scoped organizational status annotations; canonical file catalog records current bytes.','completed_binding':d['binding_path'],'completed_binding_sha256':sha(br),'completed_source_scope':b['current_scope'],'preceding_intake':'docs/audit/publication_tail_sources.json','later_research_outside_this_scope':True,'P196_resolved':False}
out[ledger_path]=json.dumps(ledger,indent=2,sort_keys=True)+'\n'
assert not set(d['commits']) & set(pres['concurrent_research_commits'])
pres['concurrent_research_commits'].extend(d['commits']);pres['integration_parent']=source
assert parent not in pres['integrated_organization_commits']
pres['integrated_organization_commits'].append(parent)
for row in pres['changes']:
    if row['current_path']=='README.md':row['current_sha256']=sha(out['README.md'].encode())
out['docs/audit/preservation_changes.json']=json.dumps(pres,indent=2,sort_keys=True)+'\n'
for name,body in out.items():(root/name).write_text(body,encoding='utf-8')
print(json.dumps({'status':'applied','organization_parent':parent,'source_commit':source,'current_scope':b['current_scope'],'completed_binding_sha256':sha(br),'preceding_binding_sha256':sha(pb),'tooling_tests':147,'tooling_evidence_reused_from_run':51585764406,'tooling_log_sha256':sha(lb),'source_rules_report_sha256':sha(rb),'publisher_workflows':32,'pending_modules':0,'files':[{'path':name,'sha256':sha((root/name).read_bytes())} for name in out]},sort_keys=True))
