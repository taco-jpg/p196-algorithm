#!/usr/bin/env python3
"""Reconcile the published organization inventory without extending proof coverage."""
import argparse,copy,hashlib,json,pathlib,re,subprocess
p=argparse.ArgumentParser()
for k in ['root','tooling-log','rules-report']:p.add_argument('--'+k,type=pathlib.Path,required=True)
a=p.parse_args();root=a.root.resolve()
publication='92af573a93dc23479019fd189ca711318fb086a1';source='485abd0364fe5188b996da7f0bf326c3b5fc8a7c';review='3ba5c2c903d9b7de563205a02b98fd0303fc27ab';audited='9e18b921e36886b9faf4ada7b24b6445e2094483'
binding='docs/audit/post_review_binding.json'
paths=['README.md','docs/CURRENT_STATE.md','docs/RESEARCH_GUIDE.md','docs/VERIFICATION.md','docs/PRESERVATION.md','docs/audit/preservation_changes.json','docs/verification_evidence.json','docs/audit/post_review_intake.json']
old={}
for name in paths:
 raw=(root/name).read_bytes();assert raw==subprocess.check_output(['git','-C',str(root),'show',publication+':'+name]),name;old[name]=raw.decode()
record=json.loads((root/binding).read_text());assert record['status']=='pending-additional-proof-verification' and record['input_identity_status']=='passed'
assert len(record['pending_modules'])==15 and len(record['pending_endpoint_registrations'])==48
log=a.tooling_log.read_text();m=re.search(r'Ran (\d+) tests in ([\d.]+)s',log);assert m and int(m[1])>=134 and log.rstrip().endswith('OK')
rb=a.rules_report.read_bytes();rules=json.loads(rb);assert rules['status']=='passed' and not rules['errors'] and rules['phases']['rules']['status']=='passed'
assert len(rules['source_modules_sha256'])==6784 and rules['registered_projects']==542 and rules['registered_endpoint_entries']==12031
out=dict(old)
line='**Organization inventory reconciled through 485abd03:** 6,784 active Lean modules, 542 groups, 12,031 endpoint registrations and 11,434 distinct names. Completed exact-source proof evidence covers the preserved 6,769-module 0409 snapshot. The fifteen newer modules and 48 registrations are [pending independent proof-evidence binding](docs/audit/post_review_binding.json). The earlier eleven-module review remains [immutable](docs/audit/pending_intake_binding.json). Later additions are outside this dated inventory until refreshed. See the [verification record](docs/VERIFICATION.md); historical archive compilation remains incomplete.'
out['README.md'],n=re.subn(r'(?m)^\*\*Organization review at 3ba5c2c9:\*\*[^\n]+',lambda _:line,out['README.md']);assert n==1
notice='**Reconciled concurrent-source intake:** the [post-review ledger](docs/audit/post_review_intake.json) preserves all nineteen sources added before publication at 92af573a and records their exact upstream identities. The canonical indexes now include that intake. This inventory reconciliation does not extend the completed Lean evidence.'
out['README.md'],n=re.subn(r'(?m)^\*\*Concurrent-source intake:\*\*[^\n]+',lambda _:notice,out['README.md']);assert n==1
section="""## Postpublication inventory reconciliation at 485abd03

The published organization at 92af573a preserved nineteen concurrently added paths. This reconciliation inventories the exact research parent 485abd0364fe5188b996da7f0bf326c3b5fc8a7c together with the organization changes: 6,784 active Lean modules, 542 groups, 12,031 registrations and 11,434 distinct endpoint names. The [new intake binding](audit/post_review_binding.json) independently identifies every current source and registry contract while retaining completed 6,769-module proof coverage. Fifteen newer modules and 48 registrations remain pending independent proof-evidence binding; no new Lean compilation is claimed.

The four additions since the preceding review belong to [PeriodicCapReturn](../results/PeriodicCapReturn.md), three modules and seventeen registrations, and [Actual196UniversalStateConstraint](../reports/research/Actual196UniversalStateConstraint/README.md), one module and two registrations. Their original mathematical scopes and upstream evidence remain unchanged. The [publication ledger](audit/post_review_intake.json) and [earlier eleven-module intake](audit/pending_intake_binding.json) preserve the prior boundary. The canonical indexes now account for all nineteen added paths; later research is outside this dated inventory until refreshed.

"""
for name in ['docs/CURRENT_STATE.md','docs/RESEARCH_GUIDE.md','docs/VERIFICATION.md']:
 i=out[name].index('\n## ');out[name]=out[name][:i]+'\n'+section+out[name][i:]
out['docs/PRESERVATION.md']=out['docs/PRESERVATION.md'].rstrip()+'\n\nThe postpublication reconciliation retains every path in the nineteen-file intake at research commit 485abd0364fe5188b996da7f0bf326c3b5fc8a7c and the exact prior organization publication 92af573a93dc23479019fd189ca711318fb086a1. Seven additional research commits bring the preserved concurrent history to 166 commits and 397 added Lean modules since f022. No existing mathematical source is edited. The original nineteen-file ledger remains the provenance record, with its catalog state explicitly advanced to reconciled; the fifteen pending modules do not extend completed proof coverage.\n'
ledger=json.loads(old['docs/audit/post_review_intake.json'])
assert ledger['status']=='preserved-pending-catalog-reconciliation' and ledger['concurrent_source_commit']==source and len(ledger['added_files'])==19
ledger['initial_publication_status']=ledger['status'];ledger['status']='catalog-reconciled'
ledger['published_organization_commit']=publication;ledger['reconciled_through_source_commit']=source
ledger['current_pending_module_count']=15;ledger['current_pending_endpoint_registrations']=48;ledger['pending_proof_binding']=binding
ledger['catalog_scope']='The fourteen canonical indexes account for the complete published organization and all nineteen preserved concurrent paths through source commit '+source+'. Earlier reviewed sources remain intact. Inventory reconciliation does not accept any new proof; fifteen modules and 48 registrations retain the explicit independent-evidence boundary.'
out['docs/audit/post_review_intake.json']=json.dumps(ledger,indent=2,sort_keys=True)+'\n'
pres=json.loads(old['docs/audit/preservation_changes.json']);commits=ledger['concurrent_commits']
assert pres['integration_parent']==review and len(commits)==7 and not(set(commits)&set(pres['concurrent_research_commits']))
pres['concurrent_research_commits'].extend(commits);assert len(pres['concurrent_research_commits'])==166
pres['integration_parent']=source
for commit in [audited,publication]:
 assert commit not in pres['integrated_organization_commits'];pres['integrated_organization_commits'].append(commit)
rows=[r for r in pres['changes'] if r['path']=='README.md'];assert len(rows)==1
rows[0]['current_sha256']=hashlib.sha256(out['README.md'].encode()).hexdigest()
out['docs/audit/preservation_changes.json']=json.dumps(pres,indent=2,sort_keys=True)+'\n'
e=json.loads(old['docs/verification_evidence.json']);assert e['current_base_commit']==review and e['current_active_scope']['active_lean_modules']==6780
assert 'organization_review_3ba5_scope' not in e
e['organization_review_3ba5_scope']=copy.deepcopy(e['current_active_scope'])
e['organization_review_3ba5_checks']=copy.deepcopy(e['current_organization_checks'])
e['organization_review_3ba5_audit']={'commit':audited,'tree':'2df459092d2f4c94c021f0b86c3800943f758ddf','run_id':51570413816,'job_id':159387480622,'audit_status':'passed','workflow_conclusion':'success','independent_full_report_sha256':'335fe678e8386a1ff22210964b0c4d628143950c265eae82cb66e024058351f1','fresh_reference_report_sha256':'7bde3616dc4309e7eb137eacaf1609037f65be8a8fd8b23dd43db6a4a5c2d62d','proof_coverage_status':'pending-additional-proof-verification'}
e['current_base_commit']=source;e['organization_review_scope_commit']=source
e['post_review_publication']={'commit':publication,'tree':'945f8877e56a78cca2d1b622aab1ebc64e675340','research_parent':source,'organization_parent':audited,'added_paths_preserved':19,'catalog_status':'reconciled','proof_coverage_extended':False}
c=e['current_active_scope'];c.update(review_scope_commit=source,active_lean_modules=6784,registered_groups=542,endpoint_registrations=12031,unique_endpoint_names=11434,pending_modules=15,pending_endpoint_registrations=48,latest_source_binding=binding,preceding_pending_binding='docs/audit/pending_intake_binding.json')
c=e['current_organization_checks'];c.update({'source_rules_integrated_upstream_commit':source,'source_rules_worktree_base_commit':rules['source_commit'],'source_rules_lean_modules':6784,'source_rules_registered_groups':542,'source_rules_status':'passed','source_rules_prove_compilation':False,'source_rules_report_sha256':hashlib.sha256(rb).hexdigest(),'tooling_regression_tests':int(m[1]),'tooling_regression_seconds':float(m[2]),'tooling_regression_status':'passed','tooling_log_sha256':hashlib.sha256(a.tooling_log.read_bytes()).hexdigest()})
for name in c['tooling_inputs']:c['tooling_inputs'][name]=hashlib.sha256((root/name).read_bytes()).hexdigest()
out['docs/verification_evidence.json']=json.dumps(e,indent=2,sort_keys=True)+'\n'
for name in paths:(root/name).write_text(out[name],encoding='utf-8')
print(json.dumps({'status':'applied','published_organization_commit':publication,'review_scope_commit':source,'proof_coverage_status':record['status'],'files':[{'path':name,'sha256':hashlib.sha256((root/name).read_bytes()).hexdigest()} for name in paths],'tooling_tests':int(m[1])},sort_keys=True))
