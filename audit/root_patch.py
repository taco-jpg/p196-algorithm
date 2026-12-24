#!/usr/bin/env python3
"""Update seven reviewed overview files after exact hosted gates."""
import argparse,copy,hashlib,json,pathlib,re,subprocess
p=argparse.ArgumentParser()
for key in ("root","tooling-log","rules-report"): p.add_argument("--"+key,type=pathlib.Path,required=True)
a=p.parse_args();root=a.root.resolve()
base="0409bfc07c294fedce1efb1ea9cdbd6d319e76ce";org="63bb16e2e44e6bcbabf248af17df54ec40fcd269"
binding="docs/audit/native_acceptance_intake_binding.json"
paths=["README.md","docs/CURRENT_STATE.md","docs/RESEARCH_GUIDE.md","docs/VERIFICATION.md","docs/PRESERVATION.md","docs/audit/preservation_changes.json","docs/verification_evidence.json"]
old={}
for name in paths:
 b=(root/name).read_bytes()
 assert b==subprocess.check_output(["git","-C",str(root),"show",org+":"+name]),"Unexpected overview edit: "+name
 old[name]=b.decode()
log=a.tooling_log.read_text();m=re.search(r"Ran (\d+) tests in ([\d.]+)s",log)
assert m and int(m[1])>=132 and log.rstrip().endswith("OK"),"Complete tooling pass required"
rb=a.rules_report.read_bytes();rules=json.loads(rb)
assert rules["status"]=="passed" and not rules["errors"] and rules["phases"]["rules"]["status"]=="passed"
assert len(rules["source_modules_sha256"])==6769 and rules["registered_projects"]==537 and rules["registered_endpoint_entries"]==11983
assert json.loads((root/binding).read_text()).get("status")=="passed","Current proof-input binding has not passed"
out=dict(old)
scope="**Current verified scope:** all 6,769 active Lean files have completed source-bound compilation 和 kernel-checking evidence, across 537 groups, 11,983 endpoint registrations 和 11,386 distinct names. See the [current binding](docs/audit/native_acceptance_intake_binding.json) 和 [verification record](docs/VERIFICATION.md). The historical archive build remains incomplete."
out["README.md"],n=re.subn(r"(?m)^\*\*Current verified scope:\*\*[^\n]+",lambda _:scope,out["README.md"]);assert n==1
section="""## Original W20 acceptance API and finite native-sample constraints

The [original W20 acceptance API](../reports/W20ScalarT240Acceptance.md) lets the existing emitter establish the original capsB predicate from twelve consecutive twenty-edge checks plus the separate exact 240-row length premise. Each check retains the original edgeB, actual time index and literal 239-to-0 closing edge, including both normalization exits and all guards. The one-module, three-endpoint result supplies an acceptance API; it constructs no cap and adds no exclusion. A future accepted candidate must still reuse Assembly.caps_lychrel_min_reserve.

The [native-sample catalog](../reports/research/Actual196NativeSamples/README.md) proves that every original finite folded DFA satisfying Closed and Safe rejects all 1,491 saved negative words, while Closed alone preserves all 877 saved physical implications. Its 108 modules and 290 endpoints reuse the 183 previous negative proofs and saved chains. It performs no new trajectory search. The finite packet supplies neither a satisfying DFA nor an exhausted native query domain, a future actual-196 orbit-membership result, or a decision of P196. The larger hosted dataset and later positive additions remain outside its scope. The [new input binding](audit/native_acceptance_intake_binding.json) preserves these completed changed-source gates separately from the earlier full baseline.

"""
for name in ("docs/CURRENT_STATE.md","docs/RESEARCH_GUIDE.md"):
 i=out[name].index("\n## ");out[name]=out[name][:i]+"\n"+section+out[name][i:]
v="""## Current tree and completed native-sample / W20 acceptance extensions

The current tree preserves research through 0409bfc07c294fedce1efb1ea9cdbd6d319e76ce: **6,769 active Lean modules**, **537 groups**, **11,983 endpoint registrations** and **11,386 distinct endpoint names**. The [current source binding](audit/native_acceptance_intake_binding.json) adds 109 modules and 293 registrations to the completed Boolean-certificate scope. The [NativeSamples gate](../reports/research/Actual196NativeSamples/verification.json) built and freshly replayed all 108 selected modules and audited 290 endpoints. The [Acceptance gate](../reports/research/W20ScalarT240Acceptance/verification.json) built its one selected module, reused its exact accepted replay key and audited three endpoints. The two original completed reports, dependency identities, historical pending manifests and failed proof-repair attempts remain separate evidence. This composed current coverage does not claim a new full-repository replay or completion of historical archive verification. Neither extension supplies an accepted cap or invariant DFA.

"""
h="## Current tree 和 completed Boolean-certificate extension"
assert h in out["docs/VERIFICATION.md"]
out["docs/VERIFICATION.md"]=out["docs/VERIFICATION.md"].replace(h,"## Completed 4caf snapshot: Boolean-certificate extension",1).replace("The current tree preserves research through","That completed snapshot preserves research through",1)
out["docs/VERIFICATION.md"]=out["docs/VERIFICATION.md"].replace("# Verification evidence\n\n","# Verification evidence\n\n"+v,1)
out["docs/PRESERVATION.md"]=out["docs/PRESERVATION.md"].rstrip()+"""

The eleven subsequent publication commits through [0409bfc0](https://github.com/taco-jpg/p196-algorithm/commit/0409bfc07c294fedce1efb1ea9cdbd6d319e76ce) are retained, bringing the concurrent publication list to 144 commits and the additions from f022 to 382 Lean files. The [audited 4caf snapshot](https://github.com/taco-jpg/p196-algorithm/commit/63bb16e2e44e6bcbabf248af17df54ec40fcd269) remains a parent, including its successful hosted whole-tree audit. The 109 added NativeSamples and W20 acceptance sources retain their [completed exact-source composition](audit/native_acceptance_intake_binding.json); all original literals, failed Catalog proofs, historical manifests and completed canonical reports remain preserved.
"""
pres=json.loads(old["docs/audit/preservation_changes.json"]);new_commits=["6cca38612291d8f5efe97f81e18256e9c7e668c3","884c0d1deb61714df4c3d0179a36243568b24f49","6dcec061a800779a4026975de4dd482b36287f36","164de778656264973207818e63ffa01100a4ad90","5571473b71a5acc582edf1880394802b5ecf49f3","92b132fd24e822fe66b126212211f4af77851e6e","5a14e50950eccefe63b43aa4d734e7141f99e1a5","fb4abfdf4e63f6650a273a033c53ba3655593bf0","d527e9605d3a547a88ec0a58552b318e7b70d408","c3d4d4cc171ff29c0b857eb2eb303be0f1646aac","0409bfc07c294fedce1efb1ea9cdbd6d319e76ce"]
assert pres["integration_parent"]=="4caf3a4c0df09ee679f38b08d32ac9ecd78cfc13"
assert len(new_commits)==11 and not set(new_commits)&set(pres["concurrent_research_commits"])
pres["concurrent_research_commits"].extend(new_commits);assert len(pres["concurrent_research_commits"])==144
pres["integration_parent"]=base;assert org not in pres["integrated_organization_commits"]
pres["integrated_organization_commits"].append(org)
rows=[r for r in pres["changes"] if r["path"]=="README.md"];assert len(rows)==1
rows[0]["current_sha256"]=hashlib.sha256(out["README.md"].encode()).hexdigest()
out["docs/audit/preservation_changes.json"]=json.dumps(pres,indent=2,sort_keys=True)+"\n"
e=json.loads(old["docs/verification_evidence.json"])
assert e["current_base_commit"]=="4caf3a4c0df09ee679f38b08d32ac9ecd78cfc13" and e["current_active_scope"]["active_lean_modules"]==6660
assert "completed_4caf_scope" not in e
e["completed_4caf_scope"]=copy.deepcopy(e["current_active_scope"])
e["completed_4caf_organization_checks"]=copy.deepcopy(e["current_organization_checks"])
e["completed_4caf_audit"]={"commit":org,"candidate_commit":"6d65a8afa21ba01341beec96df552d2ea03e02ef","tree":"5b19d9de6cc96bf49477f04f097fb33ba04c68c8","run_id":51565135675,"job_id":159369736748,"status":"passed","independent_full_report_sha256":"3d2d49c020c835069554a40ada031b01018e7e6efec2182319b5a7c3be1f0d05","fresh_reference_report_sha256":"63b2cc0ded246ec0f590024e24f8ef3f53d85b09187c0cec6f71aa3bfc9e5c0f","fresh_reference_count":12912,"reference_errors":0,"unresolved_literal_paths":0}
e["current_base_commit"]=base
e["current_active_scope"].update({"active_lean_modules":6769,"registered_groups":537,"endpoint_registrations":11983,"unique_endpoint_names":11386,"additional_modules":109,"additional_endpoint_registrations":293,"current_selected_modules":109,"current_endpoint_audits":293,"current_fresh_kernel_replays":108,"current_accepted_cached_keys":1,"latest_source_binding":binding,"preceding_complete_binding":"docs/audit/boolean_intake_binding.json","pending_modules":0,"fresh_full_build_claimed_by_this_record":False,"historical_archive_full_verification_complete":False})
c=e["current_organization_checks"]
c.update({"source_rules_integrated_upstream_commit":base,"source_rules_worktree_base_commit":rules["source_commit"],"source_rules_lean_modules":6769,"source_rules_registered_groups":537,"source_rules_status":"passed","source_rules_prove_compilation":False,"source_rules_report_sha256":hashlib.sha256(rb).hexdigest(),"tooling_regression_tests":int(m[1]),"tooling_regression_seconds":float(m[2]),"tooling_regression_status":"passed","tooling_log_sha256":hashlib.sha256(a.tooling_log.read_bytes()).hexdigest()})
for name in c["tooling_inputs"]: c["tooling_inputs"][name]=hashlib.sha256((root/name).read_bytes()).hexdigest()
out["docs/verification_evidence.json"]=json.dumps(e,indent=2,sort_keys=True)+"\n"
for name in paths: (root/name).write_text(out[name],encoding="utf-8")
print(json.dumps({"status":"applied","upstream":base,"organization_parent":org,"files":[{"path":name,"sha256":hashlib.sha256((root/name).read_bytes()).hexdigest()} for name in paths],"tooling_tests":int(m[1]),"rules_report_sha256":c["source_rules_report_sha256"]},sort_keys=True))
