#!/usr/bin/env python3
"""Independent text, identity and published-evidence inspection; no target call."""
from pathlib import Path
import hashlib
import json
import re

ROOT=Path('/tmp/p196_native_witness_word_repair_peer_0001')
inputs=json.loads((ROOT/'review_inputs.json').read_text())
raw=inputs['raw']
checks=[]

def ck(ok,label):
    checks.append({'label':label,'pass':bool(ok)})
    if not ok: raise AssertionError(label)

def ident(text):
    b=text.encode()
    return {'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def js(name):
    return json.loads(raw[name])

report={'schema':'p196-native-witness-word-repair-independent-metadata-check-v1',
        'status':'RUNNING','subject_calls':0,'ast_calls':0,'compiler_calls':0,
        'checker_calls':0,'proof_calls':0,'original_intake_calls':0,'archive_calls':0}
try:
    subject='cf2cfed3dc457279019af4e2ea34dd945b4b2538'
    oldsha='15cca6f24d7ae5316a67ff2dc48471ba70b381642c5c321cd61069e0d1611428'
    newsha='23318a871c807bf6007641caea49080e5530e27bf5fe15ff00919de3ec5e24f1'
    module='P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNativeWitness'
    old,new=raw['original_source'],raw['repair_source']
    ck(ident(old)=={'sha256':oldsha,'bytes':4111,'git_blob':'119db1a2d95f01fc1f472047d58686ca8f4cb823'},'Exact original failed mathematical source')
    ck(ident(new)=={'sha256':newsha,'bytes':4137,'git_blob':'00c1c6ccedf787ecb009332e3e59982645bc5932'},'Exact corrected mathematical source')
    a='(∀ w : Word,';b='(∀ w : Agent107.FoldedTransducer.Word,'
    ck(old.count(a)==1 and new.count(b)==1,'Exactly one Word annotation replacement')
    ck(old.replace(a,b)==new and new.replace(b,a)==old,'Exact mathematical source forward and inverse')
    ck(old.split(' := by\n',1)[1]==new.split(' := by\n',1)[1],'Entire proof body and axiom-print command unchanged')
    ck([l for l in old.splitlines() if l.startswith('import ')]==[l for l in new.splitlines() if l.startswith('import ')],'All mathematical imports unchanged')
    ck(not re.search(r'^\s*(?:axiom|sorry|admit)\b',new,re.M),'No newly assumed axiom or unfinished proof token')
    ck(len(re.findall(r'^theorem ',new,re.M))==1,'Exactly one public endpoint')
    endpoint=js('corrected_endpoint_plan')
    statement=new[new.index('theorem original_invariant_has_compact_native_witness'):new.index(' := by\n')]
    ck(endpoint['endpoints'][0]['full_type']==statement,'Recorded complete endpoint type exactly equals repaired source')
    ck(endpoint['source_sha256']==newsha and endpoint['module']==module,'Current endpoint source and module binding')
    ck(endpoint['module_count']==endpoint['endpoint_count']==len(endpoint['endpoints'])==1,'Exact singleton scope')
    ck(endpoint['status']=='UNCOMPILED' and endpoint['actual_accepted_proof'] is None,'No repaired compilation or proof claim')
    ck(ident(raw['corrected_endpoint_plan'])['sha256']=='ead79b69db1b7f9039f137b5685a2771321c86f7542bc68644630f96032844d8','Corrected endpoint plan exact digest')
    original_inventory=js('original_import_inventory'); inventory=js('repair/import_inventory.json')
    ck(original_inventory['modules']==inventory['modules'],'All ninety original source/object dependency rows byte-value exact')
    ck(len(inventory['modules'])==len({r['module'] for r in inventory['modules']})==90,'Ninety unique actual accepted imports')
    ck(inventory['accepted_dependency_modules']==90 and inventory['prospective_total_module_closure']==91,'Exact dependency/closure counts')
    ck(inventory['source_sha256']==newsha and inventory['source_bytes']==4137,'Current source size and hash in inventory header')
    ck(inventory['numeric_pending_imported'] is False and inventory['certificate_completeness_pending_imported'] is False,'No pending Numeric or Completeness dependency added')
    by_module={r['module']:r for r in inventory['modules']}
    for row in inventory['modules']:
        ck(row['module']!=module,'Target never pretended to be an accepted import: '+row['module'])
        ck(len(row['source_sha256'])==len(row['object_sha256'])==64,'Retained pair digests: '+row['module'])
        ck(row['source_bytes']>0 and row['object_bytes']>=64,'Retained pair sizes: '+row['module'])
    for role,module_name in [('transducer_defs','P196.Agent107FoldedTransducer.Agent107TransducerDefs'),('dfa_defs','P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA'),('bridge_api','P196.FoldedDFAMonitor.AnchoredReachableOrder.AnchorPrefixBridge'),('tail_api','P196.FoldedDFAMonitor.AnchoredReachableOrder.InactiveTail')]:
        row=by_module[module_name];identity=ident(raw[role])
        ck(identity['sha256']==row['source_sha256'] and identity['bytes']==row['source_bytes'] and identity['git_blob']==row['source_git_blob'],'Exact accepted API source custody: '+role)
    ck('namespace Agent107.FoldedTransducer' in raw['transducer_defs'] and 'structure Word where\n  pairs : List Nat\n  center : Option Nat' in raw['transducer_defs'],'Actual concrete Word structure and namespace')
    def opened(text):
        return any(l.startswith('open ') and 'Agent107.FoldedTransducer' in l.split()[1:] for l in text.splitlines())
    ck(opened(raw['dfa_defs']) and 'def accepts {N : Nat} (M : DFA N) (w : Word) : Prop :=' in raw['dfa_defs'],'DFA.accepts expected concrete Word type')
    ck(opened(raw['bridge_api']) and '(∀ w : Word, R.accepts w ↔ M.accepts w)' in raw['bridge_api'],'Original-normalization language API has the same Word type')
    ck(opened(raw['tail_api']) and '(hn : ReachableNormal M K) (w : Word)' in raw['tail_api'],'Reset-tail valid-word API has the same Word type')
    ck('(accepts_reset_tail_valid S hnS w hw).trans (hlangS w)' in new,'Existing language-composition proof preserved')

    derivation=js('repair/source_derivation.json')
    ck(derivation['operation_count']==derivation['replacement_count']==len(derivation['operations'])==1,'Single declared mathematical operation')
    ck(derivation['operations']==[{'from':a,'to':b,'count':1}],'Exact one-annotation derivation')
    metadata=js('corrected_metadata_derivation')
    old_names={'semantic_contract.json':'original_semantic_contract','endpoint_plan.json':'original_endpoint_plan','import_inventory.json':'original_import_inventory'}
    new_names={'semantic_contract.json':'repair/semantic_contract.json','endpoint_plan.json':'corrected_endpoint_plan','import_inventory.json':'repair/import_inventory.json'}
    for row in metadata['files']:
        current=raw[old_names[row['path']]]; prior=current
        ck(ident(current)['sha256']==row['parent_sha256'],'Exact original metadata digest: '+row['path'])
        for operation in row['operations']:
            ck(current.count(operation['from'])==operation['count'],'Exact metadata substitution count: '+row['path'])
            current=current.replace(operation['from'],operation['to'])
        ck(current==raw[new_names[row['path']]] and ident(current)['sha256']==row['sha256'],'Exact metadata forward: '+row['path'])
        for operation in reversed(row['operations']):
            ck(current.count(operation['to'])==operation['count'],'Exact metadata inverse count: '+row['path'])
            current=current.replace(operation['to'],operation['from'])
        ck(current==prior,'Exact metadata inverse: '+row['path'])
    tree=inputs['scoped_tree']; paths={r['path']:r for r in tree['tree'] if r['type']=='blob'}
    readback=js('corrected_readback');rows={r['path']:r for r in readback['rows']}
    ck(not tree['truncated'] and len(paths)==len(rows)==len(readback['rows'])==56,'Complete fifty-six-path immutable repair subtree')
    for path,row in rows.items():
        ck(path in paths and paths[path]['sha']==row['git_blob'] and paths[path]['size']==row['bytes'],'Independent path/Git/size: '+path)
    manifest=js('corrected_manifest')
    ck(len(manifest['files'])==manifest['listed_file_count']==55,'Exact manifest body count')
    ck({r['path'] for r in manifest['files']}==set(paths)-{'source_manifest.json'},'Complete manifest path coverage')
    for row in manifest['files']:
        expected=rows[row['path']]
        ck(row['sha256']==expected['sha256'] and row['bytes']==expected['bytes'],'Exact manifest digest/size: '+row['path'])
        if 'git_blob' in row: ck(row['git_blob']==expected['git_blob'],'Exact retained manifest Git identity: '+row['path'])
    current_raw={'ProfileCompactNativeWitness.lean':'repair_source','endpoint_plan.json':'corrected_endpoint_plan','source_derivation.json':'repair/source_derivation.json','semantic_contract.json':'repair/semantic_contract.json','import_inventory.json':'repair/import_inventory.json','metadata_derivation.json':'corrected_metadata_derivation','failure_lineage.json':'repair/failure_lineage.json','review_request.json':'repair_request','source_metadata_checks.json':'corrected_source_checks','source_manifest.json':'corrected_manifest','history/metadata_type_correction_0001/finding.json':'corrected_finding'}
    for path,key in current_raw.items():
        identity=ident(raw[key]);expected=rows[path]
        for field in ['sha256','bytes','git_blob']: ck(identity[field]==expected[field],'Exact current raw '+field+': '+path)
    previous={r['path']:r for r in inputs['prior_scoped_tree']['tree'] if r['type']=='blob'}
    changed=[]
    for path,row in previous.items():
        ck(path in paths,'Every original source-packet path retained: '+path)
        if paths[path]['sha']!=row['sha']:
            changed.append(path)
            historical='history/metadata_type_correction_0001/'+path
            ck(historical in paths and paths[historical]['sha']==row['sha'] and paths[historical]['size']==row['size'],'Exact superseded metadata retained: '+path)
    ck(sorted(changed)==sorted(['endpoint_plan.json','metadata_derivation.json','source_metadata_checks.json','source_manifest.json']),'Only the four declared metadata bodies changed in correction child')
    failed=js('original_failure_receipt');failure_manifest=js('original_failure_manifest');lineage=js('repair/failure_lineage.json')
    ck(ident(raw['original_failure_receipt'])=={'sha256':'76798c862cf93f6bb300a7df15c8f8351c780a84f9e074449ff701ef2cf5e27f','bytes':1276963,'git_blob':'81854e84f9da2802ec868f2895a097feb3cfa179'},'Exact published original failed compile receipt bytes')
    ck(failed['status']=='COMPILER_ERROR' and failed['returncode']==1 and failed['source_sha256']==oldsha,'Original failure is never relabelled as repaired success')
    ck('object_sha256' not in failed and 'object_bytes' not in failed,'No object invented for failed original compilation')
    ck(failed['protected_inputs_before']==failed['protected_inputs_after'] and len(failed['protected_inputs_before'])==2808,'All original 2808 failure protections equal')
    ck(failed['official_replay'] is False and failed['old_import_build'] is False,'Original failure did not replay proofs or build accepted imports')
    ck(failed['timeout_seconds']==60 and failed['virtual_memory_limit_bytes']==8589934592,'Original strict limits retained')
    ck(failed['compiler_log_sha256']==ident(raw['original_published_compiler_log'])['sha256']=='6cf5bd896920d9b8f812cfdb29b92c15ab7a910a43999d2c8ec855d46b051517','Original compiler error log pinned to original receipt')
    ck(raw['original_published_compiler_log'].count(': error:')==6 and 'Agent107.FoldedTransducer.Word : Type' in raw['original_published_compiler_log'],'Actual original diagnostics identify the concrete Word mismatch')
    ck(failure_manifest['original_intake_closed'] is True and failure_manifest['run_id']==51866189308 and failure_manifest['job_id']==160352373152,'Original intake remains closed and original run/job identities exact')
    ck(len(failure_manifest['exact_original_bodies'])==19,'Nineteen genuine original failure bodies retained')
    for row in failure_manifest['exact_original_bodies']:
        alias='history/original_failure/raw/'+row['repository_path'].rsplit('/',1)[-1]
        ck(alias in rows and all(rows[alias][key]==row[key] for key in ['git_blob','sha256','bytes']),'Exact original failure alias: '+row['role'])
    ck(lineage['original_artifact_read'] is False and lineage['additional_original_log_calls']==lineage['additional_decoder_calls']==lineage['additional_artifact_calls']==0,'No additional original acquisition claimed')
    ck(paths['history/original_source_API_review.json']['sha']=='854bf782ebe03b9a3137feacebd52018d4a43ad9','Historical source review preserved without retroactive acceptance')
    ck('missed unqualified Word' in lineage['prior_source_api_verdict'],'Historical source-review omission recorded explicitly')
    commit=js('corrected_commit')
    ck(commit['sha']==subject and [p['sha'] for p in commit['parents']]==['e459fa2648650e0aaeb411852b735e4b30b3e7b2'],'Exact narrow correction ancestry')
    request=js('repair_request')
    ck(request['execution_authorized'] is False and request['actual_object'] is None and request['actual_compile_receipt'] is None and request['actual_official_receipt'] is None,'All repaired execution and outcome fields remain unbound')
    report.update(status='PASS_INDEPENDENT_SOURCE_API_METADATA',source_commit=subject,
        source_sha256=newsha,source_bytes=4137,exact_source_operations=1,
        subject_paths=56,raw_current_bodies=len(current_raw),accepted_imports=90,closure=91,
        original_protections=2808,original_failure_bodies=19,metadata_correction_resolved=True)
except BaseException as error:
    report.update(status='FAIL_INDEPENDENT_SOURCE_API_METADATA',error_class=type(error).__name__,error=str(error))
finally:
    report['checks']=checks
    report['check_count']=len(checks)
    report['checks_passed']=sum(c['pass'] for c in checks)
    report['checks_failed']=sum(not c['pass'] for c in checks)
    (ROOT/'independent_check_result.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='checks'},indent=2))
