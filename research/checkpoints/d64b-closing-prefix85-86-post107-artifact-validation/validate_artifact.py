#!/usr/bin/env python3
"""Validate actual canonical CI delivery; no Lean or construction query."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, json, stat, zipfile
HERE=Path(__file__).resolve().parent
PAYLOAD=HERE.parents[2]
CONTROL=PAYLOAD/'research/checkpoints/d64b-closing-prefix85-86-post107-gates'
MANIFEST_SHA='3e8f289e1b09a835ef39fefff699efa155cc5e3e196b5fe8255759b023a7e0f0'
BASE='3eee301b33595e894c9ebb76736f4eae4fd0ded2'
BRANCH='research/d64b-closing-prefix86-phases7273'
ALLOWED={'propext','Classical.choice','Quot.sound'}
EXPECTED_ENDPOINTS=["N228ClosingPrefix85.phase60_prefix13_second_lower","N228ClosingPrefix85.first228_phase61_head13_second_lower","N228ClosingPrefix85.phase60_prefix1711_third_bound","N228ClosingPrefix85.phase60_prefix1712_third_bound","N228ClosingPrefix85.phase60_prefix1716_third_lower","N228ClosingPrefix85.first228_phase61_head17_third_bounds","N228ClosingPrefix85.phase61_prefix64_preimage","N228ClosingPrefix85.phase61_prefix66_preimage","N228ClosingPrefix85.first228_phase62_six_pair_preimages","N228ClosingPrefix85.phases60_61_no_prefix6_four_or_six","N228ClosingPrefix85.first228_no_phase62_prefix64_or66","N228ClosingPrefix85.phase61_prefix15415_preimage","N228ClosingPrefix85.phase61_prefix15418_preimage","N228ClosingPrefix85.phase61_prefix15136_preimage","N228ClosingPrefix85.phase61_prefix151315_preimage","N228ClosingPrefix85.phase61_prefix15616_preimage","N228ClosingPrefix85.phases60_61_no_five_triples","N228ClosingPrefix85.first228_no_phase62_five_triples","N228ClosingPrefix85.phase63_head9_preimage","N228ClosingPrefix85.phase63_head18_preimage","N228ClosingPrefix85.first228_prefix85_phase63_sources","N228ClosingPrefix85.phase62_pair_bounds","N228ClosingPrefix85.phases62_63_no_prefix91","N228ClosingPrefix85.phases62_63_no_prefix1814","N228ClosingPrefix85.first228_phase64_no_prefix91","N228ClosingPrefix85.first228_phase64_no_prefix1814","N228ClosingPrefix85.phase62_prefix81010_preimages","N228ClosingPrefix85.phase62_prefix81013_preimages","N228ClosingPrefix85.phase62_prefix81213_preimages","N228ClosingPrefix85.phase67_prefix71318_preimage","N228ClosingPrefix85.literal_ten_closing_prefix85_phase67_source","N228ClosingPrefix85.first228_prefix85_phase67_source","N228ClosingPrefix85.phase66_prefix1369_after5","N228ClosingPrefix85.phase65_prefix5_pairs_after12","N228ClosingPrefix85.first228_prefix85_phase65_66_triples","N228ClosingPrefix85.phase64_prefix1214_third_bound","N228ClosingPrefix85.phase64_no_prefix121418","N228ClosingPrefix85.first228_no_phase65_prefix121418","N228ClosingPrefix85.first228_prefix85_phase65_66_three_cases","N228ClosingPrefix85.first228_prefix85_no_phase66_prefix51017","N228ClosingPrefix85.phase64_prefix12103_preimages","N228ClosingPrefix85.phase64_prefix12108_preimages","N228ClosingPrefix85.phase64_prefix121413_preimages","N228ClosingPrefix85.phase62_prefix810_third_bound","N228ClosingPrefix85.phase62_prefix815_third_bound","N228ClosingPrefix85.first228_phase63_eight_third_bounds","N228ClosingPrefix85.phase63_prefix181_third_bound","N228ClosingPrefix85.phase63_prefix1810_third_cases","N228ClosingPrefix85.first228_phase64_eighteen_third_bounds","N228ClosingPrefix85.phases62_64_prefix12103_source","N228ClosingPrefix85.phases62_64_prefix12108_source","N228ClosingPrefix85.phase62_prefix42_third_bound","N228ClosingPrefix85.phase62_prefix812_third_bound","N228ClosingPrefix85.phases62_63_no_prefix95_eight_or_seventeen","N228ClosingPrefix85.phases62_63_prefix185_source","N228ClosingPrefix85.first228_phase64_middle_refinement","N228ClosingPrefix85.phase63_prefix181_two_seven_preimages","N228ClosingPrefix85.first228_phase64_181_two_seven_preimages","N228ClosingPrefix85.first228_prefix85_phase63_67_survivors","N228ClosingPrefix85.first228_prefix85_phase62_63_survivors","N228ClosingPrefix85.first228_prefix85_phase62_63_sharp_survivors","N228ClosingPrefix86.phase71_prefix100_source","N228ClosingPrefix86.phases70_71_prefix1099_source","N228ClosingPrefix86.first228_phase225_prefix1010_phase71_source","N228ClosingPrefix86.phase71_prefix146_or1415_preimage","N228ClosingPrefix86.first228_phase224_prefix146_or1415_source","N228ClosingPrefix86.phases70_72_prefix10510_source","N228ClosingPrefix86.first228_prefix86_phase72_six_cases"]
EXPECTED_FINALS=["N228ClosingPrefix85.first228_phase61_head13_second_lower","N228ClosingPrefix85.first228_phase61_head17_third_bounds","N228ClosingPrefix85.first228_phase62_six_pair_preimages","N228ClosingPrefix85.first228_no_phase62_prefix64_or66","N228ClosingPrefix85.first228_no_phase62_five_triples","N228ClosingPrefix85.first228_prefix85_phase63_sources","N228ClosingPrefix85.first228_phase64_no_prefix91","N228ClosingPrefix85.first228_phase64_no_prefix1814","N228ClosingPrefix85.first228_prefix85_phase67_source","N228ClosingPrefix85.first228_prefix85_phase65_66_triples","N228ClosingPrefix85.first228_no_phase65_prefix121418","N228ClosingPrefix85.first228_prefix85_phase65_66_three_cases","N228ClosingPrefix85.first228_prefix85_no_phase66_prefix51017","N228ClosingPrefix85.first228_phase63_eight_third_bounds","N228ClosingPrefix85.first228_phase64_eighteen_third_bounds","N228ClosingPrefix85.first228_phase64_middle_refinement","N228ClosingPrefix85.first228_phase64_181_two_seven_preimages","N228ClosingPrefix85.first228_prefix85_phase63_67_survivors","N228ClosingPrefix85.first228_prefix85_phase62_63_survivors","N228ClosingPrefix85.first228_prefix85_phase62_63_sharp_survivors","N228ClosingPrefix86.first228_phase225_prefix1010_phase71_source","N228ClosingPrefix86.first228_phase224_prefix146_or1415_source","N228ClosingPrefix86.first228_prefix86_phase72_six_cases"]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
def binding(p):
    p=Path(p);return {'path':str(p.resolve()),'sha256':sha(p),'bytes':p.stat().st_size}
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()

def main():
    ap=argparse.ArgumentParser()
    for name in ['artifact-dir','archive','delivery','output']:
        ap.add_argument('--'+name,type=Path,required=True)
    ap.add_argument('--commit',required=True)
    for name in ['run-id','run-attempt','job-id','artifact-id']:
        ap.add_argument('--'+name,type=int,required=True)
    a=ap.parse_args();ART=a.artifact_dir.resolve();mp=CONTROL/'manifest.json'
    assert sha(mp)==MANIFEST_SHA
    m=read(mp);delivery=read(a.delivery);run=delivery['run'];commit=delivery['commit']
    assert commit['sha']==a.commit and [x['sha'] for x in commit['parents']]==['ac5598efb587b116a9e9042b8a969290e619548f']
    assert run['id']==a.run_id and run['run_attempt']==a.run_attempt
    assert run['status']=='completed' and run['conclusion']=='success' and run['event']=='push'
    assert run['head_sha']==a.commit and run['head_branch']==BRANCH
    job=next(x for x in delivery['jobs']['jobs'] if x['id']==a.job_id)
    assert job['run_id']==a.run_id and job['status']=='completed' and job['conclusion']=='success'
    artifact=next(x for x in delivery['artifacts']['artifacts'] if x['id']==a.artifact_id)
    assert not artifact['expired'] and artifact['name']==f'd64b-closing-prefix85-86-post107-gates-{a.run_id}-{a.run_attempt}'
    assert artifact['workflow_run']['head_sha']==a.commit and artifact['workflow_run']['head_branch']==BRANCH
    assert artifact['workflow_run']['id']==a.run_id and artifact['digest']=='sha256:'+sha(a.archive)
    assert artifact['size_in_bytes']==a.archive.stat().st_size
    names=set()
    with zipfile.ZipFile(a.archive) as z:
        for member in z.infolist():
            if member.is_dir():continue
            p=PurePosixPath(member.filename)
            assert not p.is_absolute() and '..' not in p.parts
            assert not stat.S_ISLNK(member.external_attr>>16) and member.filename not in names
            names.add(member.filename)
            assert (ART/Path(*p.parts)).read_bytes()==z.read(member),member.filename
    assert {p.relative_to(ART).as_posix() for p in ART.rglob('*') if p.is_file()}==names
    assert (ART/'control/manifest.json').read_bytes()==mp.read_bytes()
    control=CONTROL
    for p in control.rglob('*'):
        if p.is_file():assert (ART/'control'/p.relative_to(control)).read_bytes()==p.read_bytes()
    retained_diagnostic_paths=set(m['retained_diagnostic_paths'])
    assert len(retained_diagnostic_paths)==9
    assert set(m['retained_diagnostic_mirrors'])==retained_diagnostic_paths
    for path in retained_diagnostic_paths:
        row=m['retained_evidence'][path];q=PAYLOAD/path
        assert sha(q)==row['sha256'] and blob(q.read_bytes())==row['git_blob'] and q.stat().st_size==row['bytes']
        mirror=m['retained_diagnostic_mirrors'][path]
        assert m['retained_evidence'][mirror]==row
        assert q.read_bytes()==(PAYLOAD/mirror).read_bytes()
        assert q.read_bytes()==(ART/'control'/Path(mirror).relative_to(m['control_path'])).read_bytes()
    workflow=PAYLOAD/'.github/workflows/research-d64b-closing-prefix86-phases7273.yml'
    assert sha(workflow)=='b9fba74d15d314610d14d42a581b9886ae86a4b022c0c984552d8e240dbf2c7a'
    workflow_member_present=(ART/'workflow.yml').is_file()
    if workflow_member_present:
        assert (ART/'workflow.yml').read_bytes()==workflow.read_bytes()
    rp=ART/'verification.json';r=read(rp);sp=ART/'source_bound_receipt.json';s=read(sp);p=read(ART/'preflight.json')
    assert s['status']=='VERIFIED_CHANGED_ONLY' and not s['errors']
    assert s['repository']==m['repository']=='taco-jpg/p196-algorithm'
    assert s['source_commit']==r['source_commit']==p['source_commit']==a.commit
    assert s['base_commit']==r['base']==p['base_commit']==m['base_commit']==BASE
    assert s['branch']==p['branch']==m['branch']==BRANCH
    assert s['run_id']==str(a.run_id) and s['run_attempt']==str(a.run_attempt)
    assert s['verification_sha256']==sha(rp)=='52c750a77ba42a7925ce228b623438fb7eea7fe6f6714c6e6deef7f0580d0a1a'
    assert sha(sp)=='87e6af58cc2544b3fef19c54990db2e3b3093932fb767aae70320bd4e8668e1c'
    assert s['P196_status']=='UNRESOLVED' and s['main_branch_integration_claimed'] is False
    for k in ['catalog_outcome','preflight_outcome','verification_outcome']:assert s[k]=='success'
    assert (ART/'verification_exit_code.txt').read_text().strip()=='0'
    assert p['status']=='PASS_EXACT_SOURCE_AND_BRANCH_BINDING' and p['manifest_sha256']==MANIFEST_SHA
    assert p['closure_modules']==len(m['modules'])==131 and p['existing_baseline_modules']==106
    assert r['status']=='passed' and r['mode']=='changed' and not r['errors']
    assert r['toolchain']==m['toolchain']=='leanprover/lean4:v4.19.0'
    assert set(r['allowed_axioms'])==set(m['allowed_axioms'])==ALLOWED
    assert r['verification_script_sha256']==m['canonical_verifier_sha256']==sha(ART/'canonical_tools/verify.py')
    for name,expected in m['unchanged_tools_git_blobs'].items():
        assert blob((ART/'canonical_tools'/name).read_bytes())==expected
    for row in s['files']:
        rel=Path(row['path']);assert not rel.is_absolute() and '..' not in rel.parts
        q=ART/rel;assert sha(q)==row['sha256'] and q.stat().st_size==row['bytes']
    for module,row in m['modules'].items():
        q=PAYLOAD/row['path']
        assert sha(q)==r['source_modules_sha256'][module]==row['sha256']
        assert blob(q.read_bytes())==row['git_blob'] and q.stat().st_size==row['bytes']
        if module in m['new_modules']:
            assert (ART/'source'/row['path']).read_bytes()==q.read_bytes()
    new=set(m['new_modules']);assert len(new)==25
    assert new==set(p['new_modules'])==set(r['requested_build_modules'])==set(s['requested_build_modules'])==set(s['module_objects'])
    assert s['phases']==r['phases'] and s['endpoint_audits']==r['endpoint_audits']
    assert set(r['phases'])=={'rules','build','kernel_replay','axioms'}
    for phase in r['phases'].values():assert phase['status']=='passed' and not phase.get('errors',[])
    build=r['phases']['build'];replay=r['phases']['kernel_replay']
    assert build['returncode']==0 and build['selected_module_count']==25
    assert replay['module_count']==25 and replay['incomplete_count']==0
    assert replay['accepted_unchanged_count']==0 and replay['requested_replay_count']==25
    assert set(replay['accepted_module_keys'])==new
    ledger=read(ART/'kernel-replay-ok.json')
    prior_ledger=read(ART/'kernel-replay-before.json');assert isinstance(prior_ledger,dict)
    required_fresh=set(m['required_fresh_modules'])
    assert required_fresh=={'P196.N228ClosingPrefix85.Phase60Bounds','P196.N228ClosingPrefix85.Phase60SeventeenBounds','P196.N228ClosingPrefix85.Phase61Sources','P196.N228ClosingPrefix85.Phase61Exclusions','P196.N228ClosingPrefix85.Phase61Triples','P196.N228ClosingPrefix85.Phase61FiveExclusions','P196.N228ClosingPrefix85.Phase63Source','P196.N228ClosingPrefix85.Phase62Exclusions','P196.N228ClosingPrefix85.Phase62Preimages','P196.N228ClosingPrefix85.Phase67Source','P196.N228ClosingPrefix85.Phase65Sources','P196.N228ClosingPrefix85.Phase64Exclusion','P196.N228ClosingPrefix85.Phase65ThreeCases','P196.N228ClosingPrefix85.Phase64Preimages','P196.N228ClosingPrefix85.Phase62ThirdBounds','P196.N228ClosingPrefix85.Phase64EighteenBounds','P196.N228ClosingPrefix85.Phase64TenSources','P196.N228ClosingPrefix85.Phase64MiddleRefinement','P196.N228ClosingPrefix85.Phase63Triples','P196.N228ClosingPrefix85.Phase64Survivors','P196.N228ClosingPrefix85.Phase62Survivors','P196.N228ClosingPrefix85.Phase62SharpSurvivors','P196.N228ClosingPrefix86.LowBranchPhase71','P196.N228ClosingPrefix86.MiddleBranchPhase71','P196.N228ClosingPrefix86.Phase72SixCases'}
    assert sum(row['path']=='kernel-replay-before.json' for row in s['files'])==1
    for module in required_fresh:
        assert prior_ledger.get(module)!=replay['accepted_module_keys'][module]
        assert ledger[module]==replay['accepted_module_keys'][module]
    fresh_modules={module for module in new if prior_ledger.get(module)!=replay['accepted_module_keys'][module]}
    unchanged_modules=new-fresh_modules
    assert fresh_modules==required_fresh and len(unchanged_modules)==0
    assert len(fresh_modules)==replay['requested_replay_count']
    assert len(unchanged_modules)==replay['accepted_unchanged_count']
    modules={}
    for module in sorted(new):
        row=m['modules'][module];q=ART/'source'/row['path'];tp=ART/'lake_traces'/(module+'.trace')
        trace=read(tp);assert not any(x.get('level')=='error' for x in trace['log'])
        objects=s['module_objects'][module]
        assert objects['.olean']['bytes']>0 and len(objects['.olean']['sha256'])==64
        assert sha(tp)==objects['.trace']['sha256']
        key=replay['accepted_module_keys'][module];assert ledger[module]==key
        modules[module]={'source':binding(q),'source_sha256':row['sha256'],
          'build_evidence':{'kind':'canonical_successful_selected_module_build','phase':build},
          'replay_evidence':{'kind':'canonical_official_lean4checker_acceptance','accepted_module_key':key,
            'fresh_for_all_selected_modules':replay['accepted_unchanged_count']==0,
            'fresh_for_module':module in fresh_modules,'accepted_unchanged_for_module':module in unchanged_modules},
          'lake_trace':binding(tp),'remote_object_identity':objects,'local_olean_bytes_present':False}
    projects={};endpoints={}
    for path,row in m['registry_fragments'].items():
        q=ART/'source'/path;assert sha(q)==row['sha256'] and q.read_bytes()==(PAYLOAD/path).read_bytes()
        e=row['entry'];audit=r['endpoint_audits'][e['id']]
        assert audit['requested']==e['endpoints']
        assert set(audit['observed_axioms'])==set(e['endpoints'])==set(e['endpoint_modules'])
        for endpoint,axioms in audit['observed_axioms'].items():
            assert set(axioms)<=ALLOWED and e['endpoint_modules'][endpoint] in new and endpoint not in endpoints
            endpoints[endpoint]=e['endpoint_modules'][endpoint]
        projects[e['id']]={'registry':binding(q),'endpoint_modules':e['endpoint_modules'],'audit':audit}
    assert set(projects)==set(r['requested_audit_projects'])==set(r['endpoint_audits'])
    assert len(endpoints)==r['phases']['axioms']['endpoint_entries_checked']==68
    assert set(EXPECTED_ENDPOINTS)==set(endpoints)
    assert m['required_final_endpoints']==EXPECTED_FINALS and set(EXPECTED_FINALS)<=set(endpoints)
    log=(ART/'verification.log').read_text()
    assert '[axioms] 68 endpoints checked' in log and 'ALL CHECKS PASSED (changed files only, against '+BASE+')' in log
    gate={'schema':'p196-canonical-remote-proof-gate-v1','status':'PASS_EXACT_REMOTE_CANONICAL_BUILD_REPLAY_AND_AXIOMS',
      'evidence_kind':'canonical_remote','scope':"Necessary same-Q actual-lap constraints and local exclusions for leading85/86, retaining complete finite tails, actual shared words and correlated carries. Twenty-five source-reviewed new symbolic modules; no whole85/86 exclusion, global First228 nonexistence, original196 entry, Python-language semantics, candidate existence or solver result is claimed.",
      'repository':s['repository'],'source_commit':a.commit,'base_commit':BASE,'immediate_parent_commit':'ac5598efb587b116a9e9042b8a969290e619548f','branch':BRANCH,
      'run_id':a.run_id,'run_attempt':a.run_attempt,'job_id':a.job_id,'artifact_id':a.artifact_id,'run_url':s['run_url'],
      'archive':binding(a.archive),'source_closure_manifest':binding(mp),'source_bound_receipt':binding(sp),
      'canonical_report':binding(rp),'canonical_log':binding(ART/'verification.log'),'preflight':binding(ART/'preflight.json'),
      'pre_replay_ledger':binding(ART/'kernel-replay-before.json'),'required_fresh_modules':m['required_fresh_modules'],
      'required_new_module_prior_keys_differ':True,
      'fresh_selected_modules':sorted(fresh_modules),'accepted_unchanged_selected_modules':sorted(unchanged_modules),
      'prior_and_current_replay_partition_verified':True,
      'retained_diagnostic_exact_mirrors_checked':9,
      'source_repair_overlay':binding(CONTROL/'repair01/source_repair_overlay.json'),
      'delivery':binding(a.delivery),'validator':binding(Path(__file__)),'compiler_version':r['compiler_version'],
      'toolchain':r['toolchain'],'allowed_axioms':sorted(ALLOWED),'modules':modules,'projects':projects,
      'endpoint_modules':endpoints,'required_final_endpoints':EXPECTED_FINALS,'all_audited_endpoints':EXPECTED_ENDPOINTS,
      'new_modules_built':25,'genuinely_new_math_modules':25,'shared_uncompiled_dependency_modules':0,'previously_checked_dependency_modules':0,'fresh_official_replays':replay['requested_replay_count'],
      'accepted_unchanged_official_replays':replay['accepted_unchanged_count'],'endpoints_audited':68,
      'local_Lean_launches':0,'original_queries':0,'P196_status':'UNRESOLVED','main_branch_integration_claimed':False,
      'canonical_workflow':binding(workflow),'workflow_member_present_in_original_artifact':workflow_member_present,
      'closure_source_byte_bindings_checked':131,'baseline_source_bytes_location':'Exact unchanged checkout, not claimed as members of the thin original artifact',
      'limitations':['Remote object identities are recorded; object bytes are not in this artifact.',
        'The selected canonical build has one return code; individual process exits are not invented.',
        'Official checker acceptance is remote evidence; no local replay is claimed.',
        'Runtime consumers still require exact source/theorem and implementation/ownership review.']}
    body=json.dumps(gate,indent=2,sort_keys=True)+'\n'
    if a.output.exists():assert a.output.read_text()==body,'Immutable output differs.'
    else:a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(body)
    print(json.dumps({'status':gate['status'],'gate':binding(a.output),'modules':25,'endpoints':68}))
if __name__=='__main__':main()
