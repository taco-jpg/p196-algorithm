#!/usr/bin/env python3
"""Guarded current-evidence documentation completion."""
import argparse, copy, hashlib, json, pathlib, re, subprocess
p=argparse.ArgumentParser()
for key in ('root','tooling-log','rules-report'): p.add_argument('--'+key,type=pathlib.Path,required=True)
a=p.parse_args();root=a.root.resolve()
parent='dc10e2473f67a1036dd4ae8b387e51621dd0a0ff'
research='485abd0364fe5188b996da7f0bf326c3b5fc8a7c'
binding='docs/audit/post_review_proof_binding.json'
paths=["README.md","docs/CURRENT_STATE.md","docs/RESEARCH_GUIDE.md","docs/PRESERVATION.md","docs/audit/preservation_changes.json","docs/VERIFICATION.md","docs/MAINTENANCE.md","docs/verification_evidence.json","docs/audit/post_review_intake.json"]
old={}
for name in paths:
 raw=(root/name).read_bytes()
 assert raw==subprocess.check_output(['git','-C',str(root),'show',parent+':'+name]),'Unexpected owned edit: '+name
 old[name]=raw.decode()
out=dict(old)

bb=(root/binding).read_bytes();b=json.loads(bb)
assert hashlib.sha256(bb).hexdigest()=='8c1a87655e916cf48f3a4398dce71c7725927159bb0c48aa39414f7c27e29fd9'
assert b['status']=='passed' and b['organization_parent_commit']==parent
assert b['current_scope']=={'active_lean_modules':6784,'endpoint_registrations':12031,'registered_projects':542,'unique_endpoint_names':11434,'missing_modules':[],'missing_project_contracts':[]}
assert b['kernel_lineage']['all_final_keys_traced_to_fresh_successful_replay']
assert b['kernel_lineage']['fresh_replays_by_round']==[24,120,1] and b['new_compilation_claimed'] is False
lb=a.tooling_log.read_bytes();log=lb.decode();m=re.search(r'Ran (\d+) tests in ([\d.]+)s',log)
assert m and int(m[1])>=134 and log.rstrip().endswith('OK'),'Complete tooling pass required'
rb=a.rules_report.read_bytes();r=json.loads(rb)
assert r['status']=='passed' and not r['errors'] and r['phases']['rules']['status']=='passed'
assert len(r['source_modules_sha256'])==6784 and r['registered_projects']==542 and r['registered_endpoint_entries']==12031
banner="**Verified active scope:** all **6,784 active Lean modules**, across **542 groups**, **12,031 endpoint registrations** and **11,434 distinct names**, are covered by completed exact-source compilation, official kernel replay and registered-endpoint axiom evidence. The [completed current binding](docs/audit/post_review_proof_binding.json) closes the previous fifteen-module gap by validating already completed canonical reports. This is a composed evidence union, not a newly executed single full-repository build. The [verification record](docs/VERIFICATION.md) retains every earlier boundary; historical archive compilation remains incomplete."
out['README.md'],n=re.subn(r'(?m)^\*\*Organization inventory reconciled through 485abd03:\*\*[^\n]+',lambda _:banner,out['README.md']);assert n==1
out['README.md'],n=re.subn(r'(?m)^\*\*Reconciled concurrent-source intake:\*\*[^\n]+',lambda _:"**Preserved research intake:** the [post-review ledger](docs/audit/post_review_intake.json) retains all nineteen concurrent source identities. The canonical indexes include them, and the separate completed proof binding now covers all fifteen formerly pending modules. Both earlier pending receipts remain immutable historical records.",out['README.md']);assert n==1
phrase='the original folded-word invariant requires at least 20 total DFA states'
assert out['README.md'].count(phrase)==1
out['README.md']=out['README.md'].replace(phrase,'the original Closed/Safe folded-word invariant accepting the actual 196 seed requires at least 21 total DFA states').replace('[state bound](reports/research/Actual196FoldedDFAMinimumStates/README.md)','[state bound](reports/research/Actual196TwentyOneStateLowerBound/README.md)',1)

completed="""## Completed active-source evidence at 485abd03

All **6,784 active Lean modules**, **542 groups**, **12,031 endpoint registrations** and **11,434 distinct names** are covered by the [completed exact-source evidence union](audit/post_review_proof_binding.json). It preserves the completed 6,769-module baseline and closes the fifteen-module, forty-eight-registration gap using the actual canonical artifacts. No Lean source, executable registry contract, toolchain or canonical verifier changed during this reconciliation.

The retained [first](../reports/research/PeriodicCapReturn/verification_round_0001.json), [second](../reports/research/PeriodicCapReturn/verification_round_0002.json) and [final](../reports/research/PeriodicCapReturn/verification.json) reports trace 24, 120 and 1 fresh official kernel replays. The final round covers 145 selected modules and 385 endpoint audits; all 144 reused keys are traced to earlier fresh successful checks. These wider report counts are not additional discoveries. Exact dependency closures, source hashes, configurations and endpoint ownership match the published tree.

The earlier [eleven-module pending receipt](audit/pending_intake_binding.json) and [fifteen-module pending receipt](audit/post_review_binding.json) preserve their historical states before artifact collection. Those states are superseded by the completed binding. The [verification history](VERIFICATION.md) retains the original snapshots. This evidence union does not claim a newly executed single full-repository build or completion of the historical archive. The archive has nine verified packages and twenty-two missing or unverified packages under its separate recorded contract.

"""
pattern=r'## Postpublication inventory reconciliation at 485abd03[\s\S]*?(?=## Original W20|## Completed 0409)'
history=re.search(pattern,old['docs/VERIFICATION.md']);assert history
for name in ('docs/CURRENT_STATE.md','docs/RESEARCH_GUIDE.md'):
 found=re.search(pattern,old[name]);assert found and found.group().strip()==history.group().strip()
 out[name]=out[name][:found.start()]+completed+out[name][found.end():]
out['docs/VERIFICATION.md']=out['docs/VERIFICATION.md'].replace('# Verification evidence\n\n','# Verification evidence\n\n'+completed,1).replace('## Postpublication inventory reconciliation at 485abd03','## Historical pending inventory reconciliation at 485abd03',1).replace('## Organization review at 3ba5c2c9','## Historical pending organization review at 3ba5c2c9',1)
families="""## Latest completed result scopes

| Canonical family | Verified contribution | Remaining mathematical boundary |
| --- | --- | --- |
| [Twenty-one-state bound](../reports/research/Actual196TwentyOneStateLowerBound/README.md) | At least 21 total pair-reading DFA states under the original Closed, Safe and actual-196 seed-acceptance premises. | No satisfying DFA, optimality result or decision of P196. |
| [Universal state constraint](../reports/research/Actual196UniversalStateConstraint/README.md) | For every finite state count, the two stated state equalities cannot both hold under the original invariant premises. | Neither equality is separately ruled out; no invariant instance is constructed. |
| [OuterThird51](../reports/W20ScalarT240OuterThird51.md) | In original accepted capsB of width at least three, the outer coefficient at zero-based index 2 differs from 9 at actual times 51, 131 and 211. | The actual carry/head/edge constraints remain essential; no cap witness is supplied. |
| [RootPairTwo](../results/UniformLeftRootPairTwo.md) | For original rotation-zero returning left caps of width at least three with tail1(Q0)=2, tail2(Q0) lies in [0,7] or [10,16]. | Necessary restriction only, retaining the actual opening edges and coherent carries. |
| [Periodic cap returns](../results/PeriodicCapReturn.md) | Open 456-step blocks transport actual seams with gains 3 and 18. Complete positive literal periods divisible by 76, with all cap/tile premises and closing edges, imply the conditional all-time conclusion for a,k>=2. The spatial-three mass law forces three to divide a returning right cap's 228-step lap count; the 684-row handoff retains edge 683-to-0. | No complete cap witness, concrete decimal Lychrel seed or conclusion about the particular orbit of 196 is supplied. |

The exact source and endpoint maps remain in the [research index](RESEARCH_INDEX.md); these descriptions do not replace the registered theorem contracts.

"""
out['docs/RESEARCH_GUIDE.md']=out['docs/RESEARCH_GUIDE.md'].replace('## Original W20 acceptance API and finite native-sample constraints',families+'## Original W20 acceptance API and finite native-sample constraints',1)

needle="""\x60python3 tools/check_lean_evidence.py\x60 checks whether current mathematical inputs
still match the recorded full-CI source snapshot; it does not run Lean or certify
changed inputs."""
replacement="""\x60python3 tools/check_lean_evidence.py\x60 intentionally compares against the
[historical single-run input manifest](audit/lean_input_manifest.json). It does
not run Lean or evaluate the later composed evidence union. Valid later additions
therefore produce an identity mismatch against that older snapshot; this alone
is not a failed Lean proof. Use the [completed current binding](audit/post_review_proof_binding.json)
for the documented 6,784-module union and its exact retained canonical reports.
The historical manifest remains unchanged rather than being relabeled as a new
single full run."""
assert out['docs/MAINTENANCE.md'].count(needle)==1
out['docs/MAINTENANCE.md']=out['docs/MAINTENANCE.md'].replace(needle,replacement,1)
out['docs/PRESERVATION.md']=out['docs/PRESERVATION.md'].rstrip()+"""

## Completed current proof-evidence binding

The [published inventory reconciliation](https://github.com/taco-jpg/p196-algorithm/commit/dc10e2473f67a1036dd4ae8b387e51621dd0a0ff) retained all research and passed its independent whole-tree audit. The [completed proof binding](audit/post_review_proof_binding.json) now preserves the three exact canonical PeriodicCapReturn reports and closes the remaining fifteen-module evidence gap. Both earlier pending receipts retain their original bytes. The repeated pending-inventory paragraphs in the current-state and research guides have been consolidated into their existing canonical verification history; no unique mathematical content was removed.

The required CI repair adds only the pinned historical commit ac6c154bdc8d5c9a4dafc08ffba9e34579f28476 to the normal organization checkout, so its preserved pre-repair Negatives manifest can be validated. The Lean job, concurrency policy, full-gate selection and acceptance criteria remain unchanged. Existing full-gate requirements for workflow changes still apply. This documentation update makes no claim that the newly triggered workflow has already completed.
"""
e=json.loads(old['docs/verification_evidence.json'])
assert e['current_active_scope']['pending_modules']==15 and e['current_active_scope']['active_lean_modules']==6784
assert 'completed_485_pending_scope' not in e
e['completed_485_pending_scope']=copy.deepcopy(e['current_active_scope'])
e['completed_485_organization_checks']=copy.deepcopy(e['current_organization_checks'])
e['completed_485_organization_audit']={'commit':parent,'tree':'41c3b6ce32bb40fafdef8d187ab67739adb4a38b','run_id':51572395283,'job_id':159394022518,'status':'passed','independent_full_report_sha256':'2532b670475ec80c76ee43611ba7be37b2f2d05eb03768522e70d9470ec2d9a7','fresh_reference_report_sha256':'422962f606368b5e338a7a80a0edb48155f696afa6ecc2ad2f09a20f56b5dad6','fresh_reference_count':13033,'reference_errors':0,'unresolved_literal_paths':0}
e['current_active_scope'].update({'completed_lean_modules':6784,'completed_registered_groups':542,'completed_endpoint_registrations':12031,'pending_modules':0,'pending_endpoint_registrations':0,'latest_source_binding':binding,'preceding_pending_binding':'docs/audit/post_review_binding.json','proof_coverage_status':'completed-source-bound-evidence-union','additional_modules':15,'additional_endpoint_registrations':48,'fresh_full_build_claimed_by_this_record':False,'historical_archive_full_verification_complete':False})
e['completed_active_evidence_binding']={'status':'passed','binding_path':binding,'binding_sha256':hashlib.sha256(bb).hexdigest(),'target_organization_commit':parent,'source_commit':research,'canonical_run_id':51560865234,'canonical_job_id':159355525963,'artifact_id':17760578561,'artifact_zip_sha256':b['canonical_execution']['artifact_zip_sha256'],'kernel_lineage':b['kernel_lineage'],'new_compilation_claimed':False,'published_completion_commit':None}
c=e['current_organization_checks']
c.update({'source_rules_integrated_upstream_commit':research,'source_rules_worktree_base_commit':r['source_commit'],'source_rules_lean_modules':6784,'source_rules_registered_groups':542,'source_rules_status':'passed','source_rules_prove_compilation':False,'source_rules_report_sha256':hashlib.sha256(rb).hexdigest(),'tooling_regression_tests':int(m[1]),'tooling_regression_seconds':float(m[2]),'tooling_regression_status':'passed','tooling_log_sha256':hashlib.sha256(lb).hexdigest()})
for name in c['tooling_inputs']:
 c['tooling_inputs'][name]=hashlib.sha256((root/name).read_bytes()).hexdigest()
workflow='.github/workflows/verify.yml'
assert subprocess.check_output(['git','-C',str(root),'hash-object',workflow],text=True).strip()=='4b1212f44706d204d02f5c3402eab42d29220f15','Unexpected workflow edit'
c['historical_source_fetch_repair']={'path':workflow,'git_blob':'4b1212f44706d204d02f5c3402eab42d29220f15','required_commit':'ac6c154bdc8d5c9a4dafc08ffba9e34579f28476','canonical_gate_selection_unchanged':True,'normal_ci_completion_claimed':False}
out['docs/verification_evidence.json']=json.dumps(e,indent=2,sort_keys=True)+'\n'

intake=json.loads(old['docs/audit/post_review_intake.json'])
assert intake['current_pending_module_count']==15 and intake['current_pending_endpoint_registrations']==48
assert 'initial_pending_evidence_scope' not in intake
intake['initial_pending_evidence_scope']={key:copy.deepcopy(intake[key]) for key in ('completed_proof_modules','reviewed_pending_proof_modules','additional_modules_pending_independent_evidence','current_pending_module_count','current_pending_endpoint_registrations','pending_proof_binding')}
for key in ('reviewed_pending_proof_modules','additional_modules_pending_independent_evidence'):
 del intake[key]
intake.update({'status':'catalog-and-proof-evidence-reconciled','completed_proof_modules':6784,'current_pending_module_count':0,'current_pending_endpoint_registrations':0,'pending_proof_binding':None,'completed_proof_binding':binding,'proof_binding_sha256':hashlib.sha256(bb).hexdigest(),'catalog_scope':'The fourteen canonical indexes account for the published organization and all nineteen preserved concurrent paths through source 485abd0364fe5188b996da7f0bf326c3b5fc8a7c. The independent completed binding covers all 6784 active modules and closes the historical fifteen-module/48-registration gap using retained canonical reports. Initial pending scope and original source identities remain recorded; the historical archive is separate.'})
out['docs/audit/post_review_intake.json']=json.dumps(intake,indent=2,sort_keys=True)+'\n'
pres=json.loads(old['docs/audit/preservation_changes.json'])
assert pres['integration_parent']==research and len(pres['concurrent_research_commits'])==166
assert parent not in pres['integrated_organization_commits']
pres['integrated_organization_commits'].append(parent)
updated=[]
for row in pres['changes']:
 name=row['current_path']
 if name in out and name!='docs/audit/preservation_changes.json':
  row['current_sha256']=hashlib.sha256(out[name].encode()).hexdigest();updated.append(name)
 elif name==workflow:
  row['current_sha256']=hashlib.sha256((root/name).read_bytes()).hexdigest();updated.append(name)
assert set(updated)=={'README.md',workflow},'Unexpected preservation replacement scope'
out['docs/audit/preservation_changes.json']=json.dumps(pres,indent=2,sort_keys=True)+'\n'
for name in paths:
 (root/name).write_text(out[name],encoding='utf-8')
print(json.dumps({'status':'applied','organization_parent':parent,'source_commit':research,
 'files':[{'path':name,'sha256':hashlib.sha256((root/name).read_bytes()).hexdigest()} for name in paths],
 'tooling_tests':int(m[1]),'rules_report_sha256':hashlib.sha256(rb).hexdigest(),
 'completed_binding_sha256':hashlib.sha256(bb).hexdigest(),'pending_modules':0},sort_keys=True))
