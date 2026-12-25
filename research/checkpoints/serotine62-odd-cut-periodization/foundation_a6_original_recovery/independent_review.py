"""Independent data-only review of original Foundation acceptance evidence.
Reads only assigned local inputs. No subprocess, network, Lean, or extraction.
"""
from pathlib import Path
import json, hashlib, zipfile, stat, ast

BASE = Path('work/FoundationA6OriginalEvidence')
MODULE = 'P196.Foundations.LychrelDigitSums'
KEY = '24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7'
SOURCE = 'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57'
OBJECT = 'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
TRACE = '9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea'
A6 = 'b22aec9e3fb24a372f956535e3ce1804ea1648ae'
V92 = '92af573a93dc23479019fd189ca711318fb086a1'
SCRIPT = '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9'
def sha(b): return hashlib.sha256(b).hexdigest()
def identity(b): return {'bytes':len(b),'sha256':sha(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def read_json(path): return json.loads(Path(path).read_bytes())
archive = BASE/'original_artifact.zip'
archive_bytes = archive.read_bytes()
assert len(archive_bytes)==22153212
assert sha(archive_bytes)=='a7431d38d9f5f0aebbcb41a44ada8553a16804954890d4e4ab02ab96664376a1'
recovery_bytes=(BASE/'original_recovery_receipt.json').read_bytes()
recovery=json.loads(recovery_bytes)
selected={}
with zipfile.ZipFile(archive) as z:
    infos=z.infolist();names=[x.filename for x in infos]
    assert len(names)==426 and len(set(names))==426
    assert not any(n.startswith('/') or '..' in Path(n).parts for n in names)
    assert not any(stat.S_ISLNK(x.external_attr>>16) for x in infos)
    assert not any(x.is_dir() or stat.S_IFMT(x.external_attr>>16) not in (0,stat.S_IFREG) for x in infos)
    wanted=['kernel-replay-ok.json','native_replay_ledger_binding.json','verification.json','manifest.json',
      'lean/lean-toolchain','lean/P196/Foundations/LychrelDigitSums.lean',
      'lean/P196/Foundations/LychrelDigitSums.olean','lean/P196/Foundations/LychrelDigitSums.trace']
    bodies={}
    for name in wanted:
        assert names.count(name)==1
        b=z.read(name);bodies[name]=b
        local=BASE/'selected_original_members'/name
        assert local.is_file() and not local.is_symlink()
        assert local.read_bytes()==b
        pin=identity(b);assert pin==recovery['selected_original_members'][name]
        selected[name]=pin
ledger=json.loads(bodies['kernel-replay-ok.json'])
binding=json.loads(bodies['native_replay_ledger_binding.json'])
report=json.loads(bodies['verification.json'])
manifest=json.loads(bodies['manifest.json'])
assert len(ledger)==6981 and ledger[MODULE]==KEY
assert binding['status']=='EXACT_OFFICIAL_LEDGER_COPY'
assert binding['ledger_sha256']==sha(bodies['kernel-replay-ok.json'])
assert binding['report_sha256']==sha(bodies['verification.json'])
assert binding['source_commit']==A6 and binding['run_id']=='51635700482'
assert binding['entries_created_or_modified'] is False
assert report['status']=='passed' and report['source_commit']==A6 and report['errors']==[]
assert all(report['phases'][p]['status']=='passed' for p in ['rules','build','kernel_replay','axioms'])
ak=report['phases']['kernel_replay']
assert ak['incomplete_count']==0 and ak['errors']==[]
assert len(ak['accepted_module_keys'])==16==binding['accepted_selected_modules']
assert set(ak['accepted_module_keys'])==set(report['requested_build_modules'])==set(manifest['roots'])
assert all(ledger.get(m)==k for m,k in ak['accepted_module_keys'].items())
assert MODULE not in ak['accepted_module_keys'] and MODULE not in report['requested_build_modules']
assert report['source_modules_sha256'][MODULE]==SOURCE
assert report['verification_script_sha256']==SCRIPT
assert manifest['run_id']=='51635700482' and manifest['run_attempt']=='1'
assert manifest['source_commit']==manifest['github_sha']==manifest['report_source_commit']==A6
assert manifest['gate_status']==manifest['reported_gate_status']=='passed'
assert manifest['report_sha256']==sha(bodies['verification.json'])
assert manifest['report_matches_checkout'] and manifest['report_matches_toolchain']
rows=[r for r in manifest['modules'] if r['module']==MODULE]
assert len(rows)==1
row=rows[0]
assert row['computed_kernel_key']==KEY
assert row['selected_by_report'] is False and row['current_gate_kernel_acceptance'] is False
assert row['reported_kernel_key'] is None and row['fresh_replay_status']=='not_claimed'
assert row['verification_status']=='present_unselected_cache_object'
assert row['imports']==[] and row['source_matches_report'] is True
for f in row['files']:
    assert selected[f['path']]['bytes']==f['bytes'] and selected[f['path']]['sha256']==f['sha256']
src=bodies['lean/P196/Foundations/LychrelDigitSums.lean']
obj=bodies['lean/P196/Foundations/LychrelDigitSums.olean']
trace=bodies['lean/P196/Foundations/LychrelDigitSums.trace']
toolbytes=bodies['lean/lean-toolchain']
assert sha(src)==SOURCE and sha(obj)==OBJECT and sha(trace)==TRACE
assert toolbytes==b'leanprover/lean4:v4.19.0\n'
toolchain=toolbytes.decode().strip()
assert report['toolchain']==manifest['toolchain']==toolchain
assert manifest['toolchain_file_sha256']==sha(toolbytes)
verifier=Path('work/WordsAcceptedIntake/historical/verify.py').read_bytes()
assert sha(verifier)==SCRIPT
syntax=ast.parse(verifier.decode())
keydef=next(n for n in syntax.body if isinstance(n,ast.FunctionDef) and n.name=='replay_key')
keycode=ast.get_source_segment(verifier.decode(),keydef)
assert 'hashlib.sha256(TOOLCHAIN.encode())' in keycode
assert 'h.update(block)' in keycode and 'base + ".trace"' in keycode
h=hashlib.sha256(toolchain.encode());h.update(obj);h.update(trace)
assert h.hexdigest()==KEY==row['computed_kernel_key']==ledger[MODULE]
oldsource=Path('work/OuterElevenSupportAcceptedIntake/sources/P196.Foundations.LychrelDigitSums.lean.txt')
assert oldsource.read_bytes()==src
p92=BASE/'original_92af_verification.json';b92=p92.read_bytes();r92=json.loads(b92)
assert len(b92)==4009636 and sha(b92)=='8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d'
assert identity(b92)['git_blob']=='fe957dc781a172e73ced728f21e2f10a62d5a337'
assert r92['source_commit']==V92 and r92['status']=='passed' and r92['errors']==[]
assert r92['toolchain']==toolchain and r92['verification_script_sha256']==SCRIPT
assert r92['source_modules_sha256'][MODULE]==SOURCE
assert all(r92['phases'][p]['status']=='passed' for p in ['rules','build','kernel_replay','axioms'])
k92=r92['phases']['kernel_replay']
assert k92['status']=='passed' and k92['errors']==[] and k92['incomplete_count']==0
assert k92['accepted_module_keys'][MODULE]==KEY
run_doc=read_json(BASE/'provider_run_lookup.json')
runs=[r for r in run_doc['workflow_runs'] if r['id']==51635700482]
assert len(runs)==1
run=runs[0]
assert run['head_sha']==A6 and run['status']=='completed' and run['conclusion']=='success' and run['run_attempt']==1
art_doc=read_json(BASE/'provider_artifacts.json')
arts=[a for a in art_doc['artifacts'] if a['id']==17788453198]
assert len(arts)==1
art=arts[0]
assert art['workflow_run']['id']==51635700482 and art['workflow_run']['head_sha']==A6
assert art['size_in_bytes']==len(archive_bytes) and art['digest']=='sha256:'+sha(archive_bytes)
assert art['name']=='direct196-a-dependency-closure-51635700482-1'
workflow=(BASE/'original_workflow.yml').read_bytes();ws=workflow.decode()
assert 'source=Path("lean/.lake/kernel-replay-ok.json")' in ws
assert 'shutil.copyfile(source,target)' in ws
assert '"entries_created_or_modified":False' in ws
assert 'all(ledger.get(m)==k for m,k in accepted.items())' in ws
assert 'python3 tools/verify.py --changed' in ws
identitydoc=read_json(BASE/'A6_Gate12_identity_receipt.json')
idrows=[r for r in identitydoc['coverage'] if r['module']==MODULE]
assert len(idrows)==1 and idrows[0]['kernel_key']==KEY
assert idrows[0]['source_sha256']==SOURCE and idrows[0]['object_sha256']==OBJECT
assert idrows[0]['evidence']=='A6 original ledger'
assert recovery['foundation_is_fresh_target_of_A6'] is False
assert recovery['original_ledger_rewritten'] is False and recovery['new_native_calls']==0
assert recovery['computed_original_object_trace_key']==KEY
metadata={}
for name in ['original_recovery_receipt.json','provider_run_lookup.json','provider_artifacts.json','A6_Gate12_identity_receipt.json','original_workflow.yml','original_92af_verification.json']:
    metadata[name]=identity((BASE/name).read_bytes())
review={
 'schema':'p196-r62-independent-original-foundation-acceptance-review-v1',
 'status':'PASS_ORIGINAL_FOUNDATION_ACCEPTANCE_AND_EXACT_INHERITED_A6_BYTES',
 'review_method':'Independent direct local ZIP/JSON/source/hash inspection; no parent inspector or controller invoked.',
 'archive':dict(identity(archive_bytes),member_count=426,unique_regular_paths=True,selected_members_read=8,full_archive_extracted=False),
 'actual_provider_identity':{'run_id':run['id'],'run_attempt':run['run_attempt'],'head_sha':run['head_sha'],'workflow_id':run['workflow_id'],'path':run['path'],'status':run['status'],'conclusion':run['conclusion'],'artifact_id':art['id'],'artifact_name':art['name'],'artifact_digest':art['digest'],'artifact_size_in_bytes':art['size_in_bytes']},
 'selected_original_members':selected,
 'whole_a6_ledger_binding':{'raw_ledger_entries':len(ledger),'raw_foundation_key':ledger[MODULE],'binding':binding,'all_16_selected_report_keys_match_raw_ledger':True,'raw_ledger_local_copy_equals_zip_member':True,'raw_report_local_copy_equals_zip_member':True},
 'a6_foundation_scope':{'manifest_row':row,'a6_report_status':report['status'],'a6_report_source_commit':report['source_commit'],'a6_report_selected_module_count':ak['module_count'],'a6_report_requested_replay_count':ak['requested_replay_count'],'a6_report_accepted_unchanged_count':ak['accepted_unchanged_count'],'foundation_fresh_in_A6':False,'foundation_selected_in_A6':False,'qualification':'Foundation is an inherited ledger entry and unselected object in A6; A6 does not claim a fresh Foundation build, replay, or endpoint audit.'},
 'independent_replay_key_recomputation':{'algorithm':'SHA256(toolchain.strip().encode() || original_olean_bytes || original_trace_bytes)','toolchain':toolchain,'computed_key':h.hexdigest(),'matches_original_ledger_and_manifest':True,'official_verifier_identity':identity(verifier),'official_replay_key_source':keycode,'source_matches_frozen_mirror_import':True,'source_sha256_separately_bound_by_A6_and_92af_reports':SOURCE},
 'earlier_original_92af_acceptance':{'report_identity':identity(b92),'source_commit':r92['source_commit'],'status':r92['status'],'compiler_version':r92['compiler_version'],'toolchain':r92['toolchain'],'verification_script_sha256':r92['verification_script_sha256'],'all_four_phases_passed':True,'errors':r92['errors'],'kernel_status':k92['status'],'incomplete_count':k92['incomplete_count'],'module_count':k92['module_count'],'requested_replay_count':k92['requested_replay_count'],'accepted_unchanged_count':k92['accepted_unchanged_count'],'foundation_accepted_module_key':k92['accepted_module_keys'][MODULE],'foundation_source_sha256':r92['source_modules_sha256'][MODULE],'carrier_commit':'e486d1a5264b8b6718e1c7451f42ada4cdfb61d0','carrier_path':'research/ci/serotine5_rank_certificate/padded_cache_export/evidence/original_92af_verification.json','qualification':'The actual original full report explicitly accepts this exact source/key. No assertion is made that Foundation was one of the463 freshly replayed modules rather than an unchanged accepted entry in that report.'},
 'original_workflow_copy_semantics':{'workflow_identity':identity(workflow),'whole_ledger_copy_via_shutil_copyfile':True,'all_selected_keys_checked_before_copy':True,'binding_digests_match_actual_original_bytes':True,'no_manual_entry_creation_claimed':True},
 'metadata_files':metadata,
 'gate12_identity_receipt_foundation_row':idrows[0],
 'disposition':'Reuse the exact inherited Foundation pair and original acceptance evidence. The proposed fresh Foundation replay is unnecessary and remains cancelled; no new mathematical credit.',
 'evidence_limits':['Only the8 assigned original ZIP members were decompressed/read; no assertion that all other140 dependency modules were individually reviewed.','No prior Foundation freshness or imported full-type audit is invented.','No native/compiler/checker action, download, network call, full archive extraction, ledger edit, source edit, or controller execution occurred in this independent review.','Original A6 unselected-cache labels and the separate Incoming ledger scope remain unchanged.'],
 'actual_actions':{'native_calls':0,'downloads':0,'full_archive_extractions':0,'controller_invocations':0,'ledger_mutations':0,'new_theorem_credit':0}
}
print(json.dumps(review,indent=2,ensure_ascii=False))
