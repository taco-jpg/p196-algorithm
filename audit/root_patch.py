#!/usr/bin/env python3
"""Patch seven overview files for the explicitly pinned organization review."""
import argparse,copy,hashlib,json,pathlib,re,subprocess
p=argparse.ArgumentParser()
for k in ['root','tooling-log','rules-report']:p.add_argument('--'+k,type=pathlib.Path,required=True)
a=p.parse_args();root=a.root.resolve();base='3ba5c2c903d9b7de563205a02b98fd0303fc27ab';org='e3a98aeb77c8d10287966b006b1b9e89cd71cd9d';binding='docs/audit/pending_intake_binding.json'
paths=['README.md','docs/CURRENT_STATE.md','docs/RESEARCH_GUIDE.md','docs/VERIFICATION.md','docs/PRESERVATION.md','docs/audit/preservation_changes.json','docs/verification_evidence.json'];old={}
for name in paths:
 raw=(root/name).read_bytes();assert raw==subprocess.check_output(['git','-C',str(root),'show',org+':'+name]),name;old[name]=raw.decode()
record=json.loads((root/binding).read_text());assert record['status']=='pending-additional-proof-verification' and record['input_identity_status']=='passed'
assert len(record['pending_modules'])==11 and len(record['pending_endpoint_registrations'])==29
log=a.tooling_log.read_text();m=re.search(r'Ran (\d+) tests in ([\d.]+)s',log);assert m and int(m[1])>=133 and log.rstrip().endswith('OK')
rb=a.rules_report.read_bytes();rules=json.loads(rb);assert rules['status']=='passed' and not rules['errors'] and rules['phases']['rules']['status']=='passed'
assert len(rules['source_modules_sha256'])==6780 and rules['registered_projects']==540 and rules['registered_endpoint_entries']==12012
out=dict(old)
line='**Organization review at 3ba5c2c9:** 6,780 active Lean modules, 540 groups, 12,012 endpoint registrations and 11,415 distinct names. Completed exact-source proof evidence covers the preserved 6,769-module 0409 snapshot. The eleven newer modules and 29 registrations are [pending independent proof-evidence binding](docs/audit/pending_intake_binding.json). Later additions are outside this review until the indexes are refreshed. See the [verification record](docs/VERIFICATION.md); historical archive compilation remains incomplete.'
out['README.md'],n=re.subn(r'(?m)^\*\*Current verified scope:\*\*[^\n]+',lambda _:line,out['README.md']);assert n==1
section="""## Organization review at 3ba5c2c9

This review is pinned to research commit 3ba5c2c903d9b7de563205a02b98fd0303fc27ab: 6,780 active Lean modules, 540 groups, 12,012 registrations and 11,415 distinct endpoint names. The [intake record](audit/pending_intake_binding.json) retains completed 6,769-module 0409 proof coverage unchanged and lists eleven newer modules and 29 registrations awaiting independent current-input evidence binding. Later additions are outside this review until reconciliation; no new compilation or full-current-tree proof pass is claimed.

The additions are [Actual196TwentyOneStateLowerBound](../reports/research/Actual196TwentyOneStateLowerBound/README.md), eight modules and 24 registrations; [UniformLeftRootPairTwo](../results/UniformLeftRootPairTwo.md), one module and three registrations; and [W20ScalarT240OuterThird51](../reports/W20ScalarT240OuterThird51.md), two modules and two registrations. Their exact upstream sources, original reports, bounded hypotheses, failed attempts and recovery history remain intact. The research catalog records each scope and relationship to P196. Static inventory and source rules do not accept a new mathematical claim.

"""
for name in ['docs/CURRENT_STATE.md','docs/RESEARCH_GUIDE.md']:
 i=out[name].index('\n## ');out[name]=out[name][:i]+'\n'+section+out[name][i:]
h='## Current tree and completed native-sample / W20 acceptance extensions';assert h in out['docs/VERIFICATION.md']
out['docs/VERIFICATION.md']=out['docs/VERIFICATION.md'].replace(h,'## Completed 0409 snapshot: native-sample / W20 acceptance extensions',1).replace('The current tree preserves research through','That completed snapshot preserves research through',1).replace('# Verification evidence\n\n','# Verification evidence\n\n'+section,1)
out['docs/PRESERVATION.md']=out['docs/PRESERVATION.md'].rstrip()+'\n\nOrganization review at [3ba5c2c9](https://github.com/taco-jpg/p196-algorithm/commit/3ba5c2c903d9b7de563205a02b98fd0303fc27ab) preserves fifteen further commits: 159 concurrent commits and 393 added Lean modules since f022. The [audited 0409 snapshot](https://github.com/taco-jpg/p196-algorithm/commit/e3a98aeb77c8d10287966b006b1b9e89cd71cd9d) remains a parent. Eleven newer Lean files retain exact upstream bytes and an explicit pending independent-evidence boundary. Completed 6,769-module proof coverage is unchanged; later additions are outside this review until refreshed.\n'
pres=json.loads(old['docs/audit/preservation_changes.json']);commits=["1c163053f3a759d09aeb169ad8045d210017c242","6264acc497222d2b86e847ddc266c1434bc87a42","12f8bf03806ee9bc94887ca270a3c57fe4085020","0892c7373726a11de479364441f7ba5d6a19dbf1","08764a4cbd1bc519d2085d8c09ff95b9d1cb1656","232fc2a24bfc3fcfe92077a41f323a2b64fce699","fa5d3d5940a4eb42e712869dc3fa9cba05bf5e3f","721f187bbdb3cd23337a328bdb2890904f0b407d","ac6c154bdc8d5c9a4dafc08ffba9e34579f28476","dd106cd8c8873e38494b5f844541bc37a31ba803","cdf2f24cf0205d1c19700f3314e4067f48974aa0","f1848ce6dbdaf3585ba8025b8ad23565f6432b6e","602d43ed8679233466d2ff7e4427373759d9b19a","679f0fd3b83168d6055bae55d3933a1ebafd38e7","3ba5c2c903d9b7de563205a02b98fd0303fc27ab"]
assert pres['integration_parent']=='0409bfc07c294fedce1efb1ea9cdbd6d319e76ce' and len(commits)==15 and not(set(commits)&set(pres['concurrent_research_commits']))
pres['concurrent_research_commits'].extend(commits);assert len(pres['concurrent_research_commits'])==159
pres['integration_parent']=base;assert org not in pres['integrated_organization_commits'];pres['integrated_organization_commits'].append(org)
rows=[r for r in pres['changes'] if r['path']=='README.md'];assert len(rows)==1
rows[0]['current_sha256']=hashlib.sha256(out['README.md'].encode()).hexdigest()
out['docs/audit/preservation_changes.json']=json.dumps(pres,indent=2,sort_keys=True)+'\n'
e=json.loads(old['docs/verification_evidence.json']);assert e['current_base_commit']=='0409bfc07c294fedce1efb1ea9cdbd6d319e76ce'
assert e['current_active_scope']['active_lean_modules']==6769 and 'completed_0409_scope' not in e
e['completed_0409_scope']=copy.deepcopy(e['current_active_scope']);e['completed_0409_organization_checks']=copy.deepcopy(e['current_organization_checks'])
e['completed_0409_audit']={'commit':org,'tree':'fc957f28167da3e214fe9fe5b1745dabdba0a598','run_id':51568012292,'job_id':159379419259,'audit_status':'passed','workflow_conclusion':'failure','failure_scope':'Git tree publication HTTP403 after all validation gates passed; exact audited tree subsequently published through the connector.','independent_full_report_sha256':'3bca733ebed2242171e93d5c7880b01b239b8bf7059176124ee22051eacfc85d','fresh_reference_report_sha256':'52f17fdbcc4aa9d289a645d77d97612cd83de8f3935be88787aef04963c9a591'}
e['current_base_commit']=base;e['organization_review_scope_commit']=base
e['current_active_scope']={'review_scope_commit':base,'active_lean_modules':6780,'registered_groups':540,'endpoint_registrations':12012,'unique_endpoint_names':11415,'completed_lean_modules':6769,'completed_registered_groups':537,'completed_endpoint_registrations':11983,'pending_modules':11,'pending_endpoint_registrations':29,'proof_coverage_status':'pending-additional-proof-verification','latest_source_binding':binding,'preceding_complete_binding':'docs/audit/native_acceptance_intake_binding.json','fresh_full_build_claimed_by_this_record':False,'historical_archive_full_verification_complete':False,'later_additions_outside_this_review':True}
c=e['current_organization_checks'];c.update({'source_rules_integrated_upstream_commit':base,'source_rules_worktree_base_commit':rules['source_commit'],'source_rules_lean_modules':6780,'source_rules_registered_groups':540,'source_rules_status':'passed','source_rules_prove_compilation':False,'source_rules_report_sha256':hashlib.sha256(rb).hexdigest(),'tooling_regression_tests':int(m[1]),'tooling_regression_seconds':float(m[2]),'tooling_regression_status':'passed','tooling_log_sha256':hashlib.sha256(a.tooling_log.read_bytes()).hexdigest()})
for name in c['tooling_inputs']:c['tooling_inputs'][name]=hashlib.sha256((root/name).read_bytes()).hexdigest()
out['docs/verification_evidence.json']=json.dumps(e,indent=2,sort_keys=True)+'\n'
for name in paths:(root/name).write_text(out[name],encoding='utf-8')
print(json.dumps({'status':'applied','review_scope_commit':base,'proof_coverage_status':record['status'],'files':[{'path':name,'sha256':hashlib.sha256((root/name).read_bytes()).hexdigest()} for name in paths],'tooling_tests':int(m[1])},sort_keys=True))
