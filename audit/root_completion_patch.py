#!/usr/bin/env python3
"""Finalize reviewed maintenance, completed source evidence, and preservation."""
import argparse, copy, hashlib, json, os, pathlib, re, subprocess
p=argparse.ArgumentParser()
for key in ('root','tooling-log','rules-report','data-file','publisher-report'):
    p.add_argument('--'+key,type=pathlib.Path,required=True)
a=p.parse_args(); root=a.root.resolve(); d=json.loads(a.data_file.read_bytes())
parent='723de060d971a5dc65649eeb9c4253952b74794a'
research='120654292790a5aa424a0a1052594cfe6ac83430'
binding='docs/audit/maintenance_intake_binding.json'
paths=['README.md','docs/CURRENT_STATE.md','docs/RESEARCH_GUIDE.md','docs/VERIFICATION.md','docs/PRESERVATION.md','docs/audit/preservation_changes.json','docs/verification_evidence.json','docs/MAINTENANCE.md']
old={}
for name in paths:
    raw=(root/name).read_bytes()
    assert raw==subprocess.check_output(['git','-C',str(root),'show',parent+':'+name]),'Unexpected owned edit: '+name
    old[name]=raw.decode()
out=dict(old)
assert len(d['added'])==18 and len(d['commits'])==6 and len(d['generated'])==8
bb=(root/binding).read_bytes(); b=json.loads(bb)
assert hashlib.sha256(bb).hexdigest()==d['binding_sha256']
assert b['status']=='passed' and b['organization_parent_commit']==parent and b['current_upstream_commit']==research
assert b['verified_baseline']['published_commit']==parent
assert b['verified_baseline']['binding_sha256']=='5083d1056adb5f77fe9d01fcd9708ee920b7c0825b3b4acbb2c89f5234e6d0cc'
assert b['current_scope']=={'active_lean_modules':6793,'endpoint_registrations':12092,'registered_projects':545,'unique_endpoint_names':11495,'missing_modules':[],'missing_project_contracts':[]}
assert b['no_new_compilation_claimed'] and not b['pending_modules'] and not b['pending_endpoint_registrations']
assert all(b['dependency_review'][key] for key in ('all_existing_sources_and_contracts_unchanged','new_group_all_selected_keys_from_fresh_replay','selected_dependency_closures_current'))
lb=a.tooling_log.read_bytes(); log=lb.decode(); m=re.search(r'Ran (\d+) tests in ([\d.]+)s',log)
assert m and int(m[1])>=147 and log.rstrip().endswith('OK'),'Complete maintenance tooling pass required'
rb=a.rules_report.read_bytes(); r=json.loads(rb)
assert r['status']=='passed' and not r['errors'] and r['phases']['rules']['status']=='passed'
assert len(r['source_modules_sha256'])==6812 and r['registered_projects']==547 and r['registered_endpoint_entries']==12132
for name,expected in b['verification_tools_sha256'].items():
    assert hashlib.sha256((root/name).read_bytes()).hexdigest()==expected,name
publisher=json.loads(a.publisher_report.read_bytes())
assert publisher['status']=='applied' and (publisher['publisher_count'],publisher['staging_calls'],publisher['conflict_allowlists'])==(22,30,8)
assert len(publisher['after_sha256'])==23 and 'AGENTS.md' in publisher['after_sha256']
for name,expected in publisher['after_sha256'].items():
    assert hashlib.sha256((root/name).read_bytes()).hexdigest()==expected,'Publisher output differs: '+name
assert d['publisher_validation']['status']=='passed' and d['publisher_validation']['publishers']==22
for name,expected in d['publisher_validation']['after_sha256'].items():
    assert publisher['after_sha256'][name]==expected,'Publisher fixture and applied output differ: '+name
full_path=d['full_report']['path']; fb=(root/full_path).read_bytes(); f=json.loads(fb)
assert hashlib.sha256(fb).hexdigest()=='8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d'
assert f['status']=='passed' and f['mode']=='full' and not f['errors']
assert f['source_commit']=='92af573a93dc23479019fd189ca711318fb086a1'
assert f['source_tree_sha256']=='f6798c8477d65220dd708ba0a756d637dace248f1bc4e545636da3337494dac8'

assert f['registry_sha256']=='27109b1d3f1abe3096876a7fd8e0a21c185f7256a3a532e95bba8a2643442c63'
assert len(f['source_modules_sha256'])==6784 and len(f['requested_build_modules'])==6784
assert (f['registered_projects'],f['registered_endpoint_entries'])==(542,12031)
assert f['toolchain']==(root/'lean/lean-toolchain').read_text().strip()
assert f['verification_script_sha256']==hashlib.sha256((root/'tools/verify.py').read_bytes()).hexdigest()
for name,expected in f['verification_support_sha256'].items():
    assert re.fullmatch(r'[A-Za-z0-9_.]+',name)
    assert hashlib.sha256((root/'tools'/name).read_bytes()).hexdigest()==expected
for module,expected in f['source_modules_sha256'].items():
    assert module.startswith('P196.') and re.fullmatch(r'[A-Za-z0-9_.]+',module)
    path=root/'lean'/(module.replace('.','/')+'.lean')
    assert hashlib.sha256(path.read_bytes()).hexdigest()==expected,'Full baseline source changed: '+module
for phase in ('rules','build','kernel_replay','axioms'): assert f['phases'][phase]['status']=='passed'
k=f['phases']['kernel_replay']
assert k['incomplete_count']==0 and k['module_count']==6784 and k['requested_replay_count']==463 and k['accepted_unchanged_count']==6321
assert set(k['accepted_module_keys'])==set(f['source_modules_sha256'])
assert f['phases']['build']['returncode']==0 and f['phases']['axioms']['endpoint_entries_checked']==12031
allowed={'Classical.choice','Quot.sound','propext'}
assert set(f['allowed_axioms'])==allowed and len(f['endpoint_audits'])==542
assert sum(len(rec['requested']) for rec in f['endpoint_audits'].values())==12031
for rec in f['endpoint_audits'].values():
    assert set(rec['requested'])==set(rec['observed_axioms'])
    for axioms in rec['observed_axioms'].values(): assert set(axioms)<=allowed
for key,new in (('old_banner','banner'),('old_intake_banner','intake_banner')):
    assert out['README.md'].count(d[key])==1
    out['README.md']=out['README.md'].replace(d[key],d[new],1)
for name in ('docs/CURRENT_STATE.md','docs/RESEARCH_GUIDE.md'):
    assert out[name].count(d['old_section'])==1 and old['docs/VERIFICATION.md'].count(d['old_section'])==1
    out[name]=out[name].replace(d['old_section'],d['new_section'],1)
out['docs/VERIFICATION.md']=out['docs/VERIFICATION.md'].replace('# Verification evidence\n\n','# Verification evidence\n\n'+d['new_section']+'\n\n',1).replace('## Completed source evidence through ebecf62e','## Historical completed source evidence through ebecf62e',1)
table='| Canonical family | Verified contribution | Remaining mathematical boundary |\n| --- | --- | --- |\n'
assert out['docs/RESEARCH_GUIDE.md'].count(table)==1
out['docs/RESEARCH_GUIDE.md']=out['docs/RESEARCH_GUIDE.md'].replace(table,table+d['family_rows'],1)
needle='[latest completed binding](audit/final_intake_binding.json)\nfor the documented 6,791-module scope at ebecf62e'
assert out['docs/MAINTENANCE.md'].count(needle)==1
out['docs/MAINTENANCE.md']=out['docs/MAINTENANCE.md'].replace(needle,'[latest completed binding](audit/maintenance_intake_binding.json)\nfor the documented 6,793-module scope at 12065429',1)
assert '## Publishing the complete generated catalog' not in out['docs/MAINTENANCE.md']
out['docs/MAINTENANCE.md']=out['docs/MAINTENANCE.md'].rstrip()+'\n\n'+d['publisher_section']+'\n'
out['docs/PRESERVATION.md']=out['docs/PRESERVATION.md'].rstrip()+'''

## Final maintenance reconciliation through 12065429

The independently audited 723de060d971a5dc65649eeb9c4253952b74794a organization snapshot is preserved. The [maintenance source ledger](audit/maintenance_intake_sources.json) records all 18 further upstream paths 和 eight generated-file revisions. The two new QueryAssignments sources retain their exact successful checks, while four current/historical manifests distinguish the accepted proof from its failed numeric 和 namespace-repair history.

The independently reviewed publisher consolidation replaces 30 copied staging lists 和 eight generated-conflict allowlists across 22 workflows with the existing canonical OUTPUTS tuple. Every explicit report path 和 original proof gate remains. An isolated Git fixture checked a future output containing a space while unrelated documents 和 Lean sources stayed unstaged. The contributor rule now requires the same canonical list.

The archive action now reuses the exact serial elaboration helper that recovered K7C003. Its original proof sources, canonical Lake configuration, verifier, fingerprints, kernel replay 和 axiom policy remain unchanged; the separate scratch profile 和 actual delegated calls are retained. The archive workflow also watches that helper path. Ten targeted profile/action tests are part of the complete maintenance suite. This repair does not assert that the other 22 packages passed.

The raw full-active 92af report is retained unchanged 和 independently matched against all 6,784 current baseline sources, current verifier/toolchain 和 the exact reported endpoint/axiom coverage. Its successful verify job is kept distinct from its separately failed organization job. The later nine modules retain their own completed evidence; no new full expanded-tree build is asserted.
'''

e=json.loads(old['docs/verification_evidence.json'])
assert e['current_active_scope']['completed_lean_modules']==6791 and e['current_active_scope']['pending_modules']==0
assert 'completed_723de_scope' not in e
e['completed_723de_scope']=copy.deepcopy(e['current_active_scope'])
e['completed_723de_organization_checks']=copy.deepcopy(e['current_organization_checks'])
e['completed_723de_active_binding']=copy.deepcopy(e['completed_active_evidence_binding'])
e['completed_723de_organization_audit']={'commit':parent,'tree':'d29c86c6c981add3bb821c202a12a23c85a6ae5b','run_id':51579138401,'job_id':159416516778,'status':'passed','independent_full_report_sha256':'a95fd9dc02bbe50baa3a406763d773df0fea60e987d492696ab9257d27475aa1','compact_receipt_sha256':'271ce085de94b9842837b9a5bd10e4d187d49c5a680ddb5daa5b13943ec0f076','reference_count':13115,'reference_errors':0,'unresolved_literal_paths':0}
e['current_base_commit']=research; e['organization_review_scope_commit']=research
scope=e['current_active_scope']
scope.update({'active_lean_modules':6793,'completed_lean_modules':6793,'registered_groups':545,'completed_registered_groups':545,'endpoint_registrations':12092,'completed_endpoint_registrations':12092,'unique_endpoint_names':11495,'additional_modules':2,'additional_endpoint_registrations':8,'pending_modules':0,'pending_endpoint_registrations':0,'latest_source_binding':binding,'preceding_complete_binding':'docs/audit/final_intake_binding.json','review_scope_commit':research,'proof_coverage_status':'completed-source-bound-evidence-union','fresh_full_build_claimed_by_this_record':False,'later_additions_outside_this_review':True,'historical_archive_full_verification_complete':False})
e['completed_active_evidence_binding']={'status':'passed','binding_path':binding,'binding_sha256':hashlib.sha256(bb).hexdigest(),'target_organization_commit':parent,'source_commit':research,'composition_run_id':51579143506,'composition_job_id':159416532969,'new_compilation_claimed':False,'published_completion_commit':None,'verified_baseline':b['verified_baseline'],'completed_gate_receipts':[{key:g[key] for key in ('project','role','run_id','job_id','report_path','report_sha256','fresh_replays','accepted_keys')} for g in b['completed_current_gates']]}
e['corroborating_full_active_92af']=copy.deepcopy(d['full_report'])
e['corroborating_full_active_92af'].update({'current_source_hashes_independently_matched':6784,'current_verification_tools_and_toolchain_match':True,'endpoint_axiom_lists_independently_checked':12031,'verify_job_conclusion':'success','organization_job_conclusion':'failure','overall_workflow_success_claimed':False,'expanded_tree_full_build_claimed':False})
e['catalog_publisher_consolidation']={'status':'passed','applied_report':publisher,'independent_fixture':d['publisher_validation'],'reviewed_exact_original_inputs':22,'unreviewed_mutated_inputs_rejected':22,'sole_alternate_input_git_blob':'567a481a33c26e705852e9e8151befea40402e89','canonical_output_source':'research_catalog.OUTPUTS','mathematical_source_edits':False}
e['archive_serial_execution_integration']={'status':'reviewed-and-tested','overlay_commit':'fb5df1300497e3a936ff17eb5bddf15e5fb3f877','helper':'tools/archive_serial_profile.py','helper_sha256':hashlib.sha256((root/'tools/archive_serial_profile.py').read_bytes()).hexdigest(),'scope':'Only the selected staged lake build uses a separate weakLeanArgs=-DElab.async=false profile. Canonical source bytes, original configuration, fingerprints, replay and axioms remain unchanged.','proven_recovery_package':'K7C003','proven_recovery_run_id':51557017437,'all_packages_verified':False,'completed_packages_in_retained_collection':9,'total_packages':31,'completed_archived_modules':1781,'total_archived_modules':34867}
c=e['current_organization_checks']
c.update({'source_rules_integrated_upstream_commit':research,'source_rules_worktree_base_commit':r['source_commit'],'source_rules_lean_modules':6793,'source_rules_registered_groups':545,'source_rules_status':'passed','source_rules_prove_compilation':False,'source_rules_report_sha256':hashlib.sha256(rb).hexdigest(),'tooling_regression_tests':int(m[1]),'tooling_regression_seconds':float(m[2]),'tooling_regression_status':'passed','tooling_log_sha256':hashlib.sha256(lb).hexdigest()})
for name in list(c['tooling_inputs'])+['tools/archive_serial_profile.py','tools/archive_k7c003_diagnostic.py','tools/test_archive_serial_profile.py','tools/test_archive_serial_action.py']:
    c['tooling_inputs'][name]=hashlib.sha256((root/name).read_bytes()).hexdigest()
workflow='.github/workflows/verify.yml'
assert subprocess.check_output(['git','-C',str(root),'hash-object',workflow],text=True).strip()=='4b1212f44706d204d02f5c3402eab42d29220f15','Unexpected active verify workflow edit'
out['docs/verification_evidence.json']=json.dumps(e,indent=2,sort_keys=True)+'\n'
intake_path='docs/audit/maintenance_intake_sources.json'
assert not (root/intake_path).exists(),'Do not overwrite earlier intake evidence'
intake={'schema':'p196-organization-source-intake-v1','status':'exact-source-intake-reconciled','organization_parent_commit':parent,'source_commit':research,'upstream_added_files':d['added'],'upstream_generated_revisions':d['generated'],'concurrent_commits':d['commits'],'identity_scope':'Original upstream Git identities before scoped organizational annotations; current bytes are recorded by the canonical file catalog.','completed_binding':binding,'completed_binding_sha256':hashlib.sha256(bb).hexdigest(),'completed_source_scope':b['current_scope'],'preceding_intake':'docs/audit/final_intake_sources.json','later_research_outside_this_scope':True,'P196_resolved':False}
out[intake_path]=json.dumps(intake,indent=2,sort_keys=True)+'\n'
pres=json.loads(old['docs/audit/preservation_changes.json'])
assert pres['integration_parent']=='ebecf62e083034c8faae625e69c190530974ed38'
assert len(pres['concurrent_research_commits'])==182
assert not (set(d['commits']) & set(pres['concurrent_research_commits']))
pres['concurrent_research_commits'].extend(d['commits']); pres['integration_parent']=research
assert parent not in pres['integrated_organization_commits']
pres['integrated_organization_commits'].append(parent)
updated=[]
for row in pres['changes']:
    name=row['current_path']
    if name in out and name!='docs/audit/preservation_changes.json':
        row['current_sha256']=hashlib.sha256(out[name].encode()).hexdigest(); updated.append(name)
    elif name=='AGENTS.md':
        assert row['current_sha256']==publisher['before_sha256'][name]
        row['current_sha256']=publisher['after_sha256'][name]
        row['reason']+=' Reuse the canonical generated-output tuple in publication workflows; preserve their existing proof gates and explicit source/report staging.'
        updated.append(name)
assert set(updated)=={'README.md','AGENTS.md'},('Unexpected preservation update scope',updated)
out['docs/audit/preservation_changes.json']=json.dumps(pres,indent=2,sort_keys=True)+'\n'

# Reconcile the bounded concurrent intake after preserving the 120654 receipt.
post=d['post_intake']; latest=post['source_commit']
assert latest=='94b921834d08a668fdba67f352c8781d37457b70'
assert post['base_commit']==research
assert (len(post['commits']),len(post['added']),len(post['generated']),len(post['modified']))==(27,68,11,5)
expected_delta={}
for kind in ('added','generated','modified'):
    for row in post[kind]:
        assert row['path'] not in expected_delta
        expected_delta[row['path']]='A' if kind=='added' else 'M'
        observed=subprocess.check_output(['git','-C',str(root),'rev-parse',latest+':'+row['path']],text=True).strip()
        assert observed==row['git_blob_sha'],('Concurrent source identity differs',row['path'])
parts=subprocess.check_output(['git','-C',str(root),'diff','--name-status','--no-renames','-z',research,latest]).decode().rstrip('\0').split('\0')
assert len(parts)%2==0
observed_delta={parts[i+1]:parts[i] for i in range(0,len(parts),2)}
assert observed_delta==expected_delta,'Concurrent source delta differs'
observed_commits=subprocess.check_output(['git','-C',str(root),'rev-list',research+'..'+latest],text=True).split()
assert set(observed_commits)==set(post['commits']) and len(observed_commits)==27
latest_binding=post['binding_path']; pbraw=(root/latest_binding).read_bytes(); pb=json.loads(pbraw)
assert pb['status']=='passed' and pb['current_upstream_commit']==latest
assert pb['organization_parent_commit']==parent and pb['current_scope']==post['scope']
assert pb['verified_baseline']['binding_path']==binding
assert pb['verified_baseline']['binding_sha256']==hashlib.sha256(bb).hexdigest()
assert pb['no_new_compilation_claimed'] is True
assert not pb['pending_modules'] and not pb['pending_endpoint_registrations']
assert set(g['project'] for g in pb['completed_current_gates'])=={'W20ScalarT240FifthDomains','W20ScalarT240OuterSecondDomains'}
assert (len(r['source_modules_sha256']),r['registered_projects'],r['registered_endpoint_entries'])==(6812,547,12132)
for before,after in ((d['banner'],post['banner']),(d['intake_banner'],post['intake_banner'])):
    assert out['README.md'].count(before)==1
    out['README.md']=out['README.md'].replace(before,after,1)
for name in ('docs/CURRENT_STATE.md','docs/RESEARCH_GUIDE.md'):
    assert out[name].count(d['new_section'])==1
    out[name]=out[name].replace(d['new_section'],post['new_section'],1)
out['docs/VERIFICATION.md']=out['docs/VERIFICATION.md'].replace('# Verification evidence\n\n','# Verification evidence\n\n'+post['new_section']+'\n\n',1)
out['docs/VERIFICATION.md']=out['docs/VERIFICATION.md'].replace('## Completed source evidence through 12065429','## Historical completed source evidence through 12065429',1)
assert out['docs/RESEARCH_GUIDE.md'].count(table)==1
out['docs/RESEARCH_GUIDE.md']=out['docs/RESEARCH_GUIDE.md'].replace(table,table+post['family_rows'],1)
maintenance_needle='[latest completed binding](audit/maintenance_intake_binding.json)\nfor the documented 6,793-module scope at 12065429'
assert out['docs/MAINTENANCE.md'].count(maintenance_needle)==1
out['docs/MAINTENANCE.md']=out['docs/MAINTENANCE.md'].replace(maintenance_needle,'[latest completed binding](audit/final_concurrent_intake_binding.json)\nfor the documented 6,812-module scope at 94b92183',1)
out['docs/PRESERVATION.md']=out['docs/PRESERVATION.md'].rstrip()+'''

## Concurrent intake through 94b92183

The [final concurrent intake ledger](audit/final_concurrent_intake_sources.json) preserves the complete 27-commit delta after 12065429: 68 added paths, five additive manifest revisions 和 eleven generated catalog revisions. Its two object archives are separately streamed 和 accounted for; they do not expand the completed historical math_v7 compilation claim. Original accepted Fifth-domain 和 Outer53/57 reports, failed attempts, rejected inlet uniqueness 和 frozen source copies remain available.

The [completed concurrent binding](audit/final_concurrent_intake_binding.json) matches the 19 new modules 和 40 registered endpoints to their original successful fresh replay records 和 current accepted-key receipts. The five upstream manifest revisions are retained exactly, with strict adapters validating their current 和 historical scope. The earlier 6,793-module receipt remains unchanged. No new Lean compilation is claimed by the reconciliation.

The two newly introduced publication workflows join the same canonical generated-output staging convention. Their exact upstream 和 reviewed output identities are retained in the current verification evidence. Original proof gates 和 explicitly staged research paths remain.
'''
e['completed_120654_scope']=copy.deepcopy(e['current_active_scope'])
e['completed_120654_active_binding']=copy.deepcopy(e['completed_active_evidence_binding'])
e['current_base_commit']=latest
e['organization_review_scope_commit']=latest
e['current_active_scope'].update({'active_lean_modules':6812,'completed_lean_modules':6812,'registered_groups':547,'completed_registered_groups':547,'endpoint_registrations':12132,'completed_endpoint_registrations':12132,'unique_endpoint_names':11535,'additional_modules':19,'additional_endpoint_registrations':40,'pending_modules':0,'pending_endpoint_registrations':0,'latest_source_binding':latest_binding,'preceding_complete_binding':binding,'review_scope_commit':latest,'proof_coverage_status':'completed-source-bound-evidence-union','fresh_full_build_claimed_by_this_record':False,'later_additions_outside_this_review':True,'historical_archive_full_verification_complete':False})
e['completed_active_evidence_binding']={'status':'passed','binding_path':latest_binding,'binding_sha256':hashlib.sha256(pbraw).hexdigest(),'target_organization_commit':parent,'source_commit':latest,'composition_run_id':int(os.environ['GITHUB_RUN_ID']),'new_compilation_claimed':False,'published_completion_commit':None,'verified_baseline':pb['verified_baseline'],'completed_gate_receipts':copy.deepcopy(pb['completed_current_gates'])}
extra_publishers=[]
assert len(post['publishers'])==2
for row in post['publishers']:
    name=row['path']
    assert subprocess.check_output(['git','-C',str(root),'rev-parse',latest+':'+name],text=True).strip()==row['before_git_blob']
    actual=subprocess.check_output(['git','-C',str(root),'hash-object',name],text=True).strip()
    assert actual==row['after_git_blob'],('Concurrent publisher differs',name)
    rec=copy.deepcopy(row)
    rec['after_sha256']=hashlib.sha256((root/name).read_bytes()).hexdigest()
    extra_publishers.append(rec)
e['catalog_publisher_consolidation']['subsequent_publishers']=extra_publishers
e['catalog_publisher_consolidation']['total_reviewed_workflows']=24
e['catalog_publisher_consolidation']['subsequent_source_commit']=latest
c['source_rules_integrated_upstream_commit']=latest
c['source_rules_lean_modules']=6812
c['source_rules_registered_groups']=547
c['source_rules_endpoint_registrations']=12132
out['docs/verification_evidence.json']=json.dumps(e,indent=2,sort_keys=True)+'\n'
post_intake_path='docs/audit/final_concurrent_intake_sources.json'
assert not (root/post_intake_path).exists()
post_ledger={'schema':'p196-organization-source-intake-v1','status':'exact-source-intake-reconciled','organization_parent_commit':parent,'source_commit':latest,'preceding_source_commit':research,'upstream_added_files':post['added'],'upstream_manifest_revisions':post['modified'],'upstream_generated_revisions':post['generated'],'concurrent_commits':post['commits'],'identity_scope':'Original upstream Git identities; canonical catalog records current organizational annotations.','completed_binding':latest_binding,'completed_binding_sha256':hashlib.sha256(pbraw).hexdigest(),'completed_source_scope':pb['current_scope'],'preceding_intake':intake_path,'later_research_outside_this_scope':True,'P196_resolved':False}
out[post_intake_path]=json.dumps(post_ledger,indent=2,sort_keys=True)+'\n'
assert pres['integration_parent']==research and len(pres['concurrent_research_commits'])==188
assert not set(post['commits']) & set(pres['concurrent_research_commits'])
pres['concurrent_research_commits'].extend(post['commits'])
pres['integration_parent']=latest
for row in pres['changes']:
    if row['current_path']=='README.md':
        row['current_sha256']=hashlib.sha256(out['README.md'].encode()).hexdigest()
out['docs/audit/preservation_changes.json']=json.dumps(pres,indent=2,sort_keys=True)+'\n'
research=latest


# Current guides must reflect the newly completed Fifth-domain successor.
for name in ('docs/CURRENT_STATE.md','docs/RESEARCH_GUIDE.md'):
    pairs=[
      ('The separate fifth-column full certificate 和 actual-row consumer remain unfinished.',
       'The full Fifth finite certificate 和 actual-row consumer are now completed in [FifthDomains](../reports/W20ScalarT240FifthDomains.md), under the original cap hypotheses. No accepted cap or production-search application is supplied.'),
      ('The full finite certificate 和 actual 240-row consumer remain separate obligations; representative probes do not certify the whole graph.',
       'The representative probes retain their limited original scope. The later [FifthDomains](../reports/W20ScalarT240FifthDomains.md) completes the full finite certificate 和 actual 240-row consumer under the original cap hypotheses.')
    ]
    for before,after in pairs:
        assert out[name].count(before)==1,('Stale Fifth overview differs',name,before)
        out[name]=out[name].replace(before,after,1)
before='The separately retained finite graph is computed evidence; its finite certificate, complete walk consumer 和 any application to the live search remain separate obligations.'
after='The separately retained finite graph remains computed evidence. The later [FifthDomains](../reports/W20ScalarT240FifthDomains.md) supplies its checked finite certificate 和 actual 240-row consumer under the original cap hypotheses. Application to the production search remains a separate obligation.'
assert out['docs/CURRENT_STATE.md'].count(before)==1
out['docs/CURRENT_STATE.md']=out['docs/CURRENT_STATE.md'].replace(before,after,1)
before='Its saved finite graph 和 proposed deletion-rank consumer remain separate from the completed physical theorem.'
after='The later [FifthDomains](../reports/W20ScalarT240FifthDomains.md) supplies the checked finite certificates 和 actual 240-row consumer using the physical theorem. A production-search application 和 an accepted cap remain separate obligations.'
assert out['docs/RESEARCH_GUIDE.md'].count(before)==1
out['docs/RESEARCH_GUIDE.md']=out['docs/RESEARCH_GUIDE.md'].replace(before,after,1)

for name,body in out.items(): (root/name).write_text(body,encoding='utf-8')
print(json.dumps({'status':'applied','organization_parent':parent,'source_commit':research,'files':[{'path':name,'sha256':hashlib.sha256((root/name).read_bytes()).hexdigest()} for name in out],'tooling_tests':int(m[1]),'rules_report_sha256':hashlib.sha256(rb).hexdigest(),'completed_binding_sha256':hashlib.sha256(pbraw).hexdigest(),'preceding_binding_sha256':hashlib.sha256(bb).hexdigest(),'full_baseline_sources_rechecked':6784,'publisher_inputs':24,'current_source_modules':6812,'concurrent_modules_bound':19,'pending_modules':0},sort_keys=True))
