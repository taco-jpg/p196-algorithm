#!/usr/bin/env python3
"""Data-only held packet preparation; never imports or invokes a controller."""
from pathlib import Path
import argparse,ast,difflib,hashlib,json,shutil
ROOT=Path('/workspace/scratch/6c01021eb5e1')
def ident(p):
    b=p.read_bytes()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save(p,j):p.write_text(json.dumps(j,indent=2,sort_keys=True)+'\n')
def methods(text):
    cls=next(n for n in ast.parse(text).body if isinstance(n,ast.ClassDef))
    return {n.name:ast.get_source_segment(text,n) for n in cls.body if isinstance(n,ast.FunctionDef)}
def replace_method(text,name,replacement):
    cls=next(n for n in ast.parse(text).body if isinstance(n,ast.ClassDef))
    n=next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name==name)
    lines=text.splitlines(keepends=True)
    return ''.join(lines[:n.lineno-1])+replacement.rstrip()+'\n'+''.join(lines[n.end_lineno:])
def main_text(text):
    return ast.get_source_segment(text,next(n for n in ast.parse(text).body if isinstance(n,ast.FunctionDef) and n.name=='main'))

def build(kind):
    retry=kind=='mirror'
    base_name='mirrored_outer_three_word_hosted' if retry else 'mirrored_nongrowth_three_tail_hosted'
    new_name='mirrored_outer_three_word_retry1_held' if retry else 'mirrored_nongrowth_three_tail_repair1_held'
    base=ROOT/base_name;dest=ROOT/new_name
    assert not dest.exists(),'Never overwrite a prepared packet'
    shutil.copytree(base,dest)
    history=dest/'history/first_packet';history.mkdir(parents=True)
    for n in ['README.md','PUBLICATION_MANIFEST.json','reviews']:
        if (dest/n).exists():(dest/n).replace(history/n)
    shutil.copyfile(base/'pins.json',history/'pins.json')
    shutil.copyfile(base/'controller.py',history/'controller.py.txt')
    p=json.loads((base/'pins.json').read_text())
    old=(base/'controller.py').read_text();source=old;old_methods=methods(old)
    a6=ROOT/'work/FoundationA6OriginalEvidence';roles={}
    def copy(src,name,origin):
        target=dest/name;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,target)
        roles[name]={**ident(target),'origin':origin}
    for n in ['kernel-replay-ok.json','native_replay_ledger_binding.json','verification.json','manifest.json',
              'lean/lean-toolchain','lean/P196/Foundations/LychrelDigitSums.lean','lean/P196/Foundations/LychrelDigitSums.trace']:
        copy(a6/'selected_original_members'/n,'foundation_evidence/'+n,
             {'kind':'EXACT_ORIGINAL_A6_ZIP_MEMBER','archive_member':n,'run':51635700482,'artifact':17788453198,
              'source_commit':'b22aec9e3fb24a372f956535e3ce1804ea1648ae',
              'archive_sha256':'a7431d38d9f5f0aebbcb41a44ada8553a16804954890d4e4ab02ab96664376a1'})
    copy(a6/'original_92af_verification.json','foundation_evidence/original_92af_verification.json',
         {'kind':'EXISTING_IMMUTABLE_ORIGINAL_FULL_REPORT','repository':'taco-jpg/p196-algorithm',
          'commit':'e486d1a5264b8b6718e1c7451f42ada4cdfb61d0',
          'path':'research/ci/serotine5_rank_certificate/padded_cache_export/evidence/original_92af_verification.json',
          'git_blob':'fe957dc781a172e73ced728f21e2f10a62d5a337','run':51571338698,
          'source_commit':'92af573a93dc23479019fd189ca711318fb086a1'})
    for n in ['original_recovery_receipt.json','independent_review.json']:
        copy(a6/n,'foundation_evidence/'+n,{'kind':'DATA_ONLY_ORIGINAL_EVIDENCE_RECOVERY_REVIEW','new_native_calls':0})
    copy(ROOT/'work/mirror_actual_51693785964/original_support_one_target_ledger.json',
         'foundation_evidence/original_incoming_only_ledger.json',
         {'kind':'EXACT_ORIGINAL_INCOMING_ONLY_LEDGER','commit':'6b3e77826252ea2b23e487a397769c4bd9d2acec',
          'git_blob':'e620f4c5edd7b4856be50085b16ae4ad6cf68cf7','archive_member':'original-kernel-replay-ok.json'})
    transport={'schema':'p196-r62-original-foundation-A6-and-92af-binding-v1',
        'status':'EXACT_ORIGINAL_ACCEPTANCE_REUSED_NO_NEW_REPLAY','files':roles,
        'new_native_calls':0,'new_theorem_credit':0,'original_records_rewritten':False,
        'Foundation_key':'24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7',
        'object_materialization':{'kind':'EXISTING_ORIGINAL_SUPPORT_ARCHIVE_MEMBER',
            'commit':'6b3e77826252ea2b23e487a397769c4bd9d2acec',
            'archive_git_blob':'faf41914f9aa0b4d08c8a8cdb40227fbccf0899b',
            'member':'actual-files/lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean',
            'bytes':13922984,'sha256':'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4',
            'duplicate_A6_object_or_archive_in_packet':False},
        'qualification':['Original92af explicitly accepts Foundation; fresh-versus-reused status is not inferred.',
            'A6 inherited the same ledger entry; Foundation was not one of its sixteen selected targets.',
            'Incoming-only ledger remains unchanged. Historical Support records are preserved separately.',
            'Support-restored Foundation source/object/trace are bound to A6 and original92af without old proof replay.']}
    save(dest/'foundation_original_transport.json',transport)
    constants='\nFOUNDATION_EVIDENCE_PINS = '+repr({n:r['sha256'] for n,r in sorted(roles.items())})+'\n'
    preflight='    '+old_methods['preflight'];needle='        self.validate_support_acceptance()\n'
    assert preflight.count(needle)==1
    preflight=preflight.replace(needle,needle+'        self.validate_foundation_original_acceptance()\n'+
                              ('        self.validate_reviewed_prior_failure()\n' if retry else ''))
    source=replace_method(source,'preflight',preflight)
    restore='    '+old_methods['restore_support_inputs']
    wrong="        require(original_ledger[foundation]==SUPPORT_KEYS[foundation] and\n                actual_ledger[support]==SUPPORT_KEYS[support], 'original and later actual accepted ledgers')"
    assert restore.count(wrong)==1
    right="""        incoming='P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix'
        require(captured['original-kernel-replay-ok.json']==
                self.packet_file('foundation_evidence/original_incoming_only_ledger.json').read_bytes() and
                original_ledger=={incoming:SUPPORT_KEYS[incoming]} and
                actual_ledger[support]==SUPPORT_KEYS[support],
                'original Incoming-only ledger and later actual Support ledger retain distinct scopes')
        foundation_row=self.context_rows[foundation]
        require(captured[foundation_row['lean']['archive_member']]==
                self.packet_file('foundation_evidence/lean/P196/Foundations/LychrelDigitSums.lean').read_bytes() and
                captured[foundation_row['trace']['member']]==
                self.packet_file('foundation_evidence/lean/P196/Foundations/LychrelDigitSums.trace').read_bytes(),
                'Support materialization retains exact original A6 Foundation source and trace')"""
    restore=restore.replace(wrong,right)
    keyline='            original_keys[module]=h.hexdigest()\n';assert restore.count(keyline)==1
    restore=restore.replace(keyline,"            if module==foundation:\n                require(h.hexdigest()==self.foundation_original_key,\n                        'restored Foundation object and trace match original92af/A6 acceptance')\n"+keyline)
    source=replace_method(source,'restore_support_inputs',restore)
    helper=(ROOT/'work/foundation_a6_retry_validator.py.txt').read_text()
    source=source.replace('\n    def restore_support_inputs(self):','\n'+helper+'\n    def restore_support_inputs(self):',1)
    if retry:
        fail=ROOT/'work/mirror_actual_51693785964';prior={}
        paths={n:fail/n for n in ['original_artifact.zip','provider_run.json','provider_jobs.json','provider_artifacts.json']}
        paths.update({'receipt.json':fail/'original_members/receipt.json','pins.json':ROOT/'work/mirrored_outer_three_word_release/pins.json'})
        for n,src in paths.items():
            target=dest/'retry_evidence'/n;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,target)
            prior['retry_evidence/'+n]=ident(target)['sha256']
        assert prior['retry_evidence/pins.json']=='e7f4fea2714e428a67cd9d62c86999da4c64adbb597b2d61a34f85ac845f82d3'
        constants+='PRIOR_FAILURE_PINS = '+repr(prior)+'\n'
        source=source.replace('import argparse, base64, gzip, hashlib, io, json, os, re, shutil, signal, sys, tarfile, time',
            'import argparse, base64, gzip, hashlib, io, json, os, re, shutil, signal, sys, tarfile, time, zipfile',1)
        source=replace_method(source,'release_and_dedup',(ROOT/'work/mirror_retry1_failure_validator.py.txt').read_text())
        p['prior_run_policy']='ALLOW_ONLY_EXACT_REVIEWED_ZERO_NATIVE_FAILURE_51693785964'
        p['prior_run_scope'].update(allowed_original_failed_run=51693785964,
            allowed_original_failed_head='f4f2072f4fc990124746c7adc37ccc15a9ef6a60',allowed_original_attempt=1,
            allowed_original_workflow_id=467472250)
    at=source.index('\nclass ');source=source[:at]+constants+source[at:]
    (dest/'controller.py').write_text(source)
    wf=dest/(p['workflow_file']+'.txt');w=wf.read_text();assert w.count(base_name)==3
    wf.write_text(w.replace(base_name,new_name))
    p['publication_packet_path']=p['publication_packet_path'].replace(base_name,new_name)
    p.update(preparation_hold=True,release_reference=None,source_checkpoint_commit=None,
        foundation_original_transport_sha256=ident(dest/'foundation_original_transport.json')['sha256'])
    p['source_history'].update(original_packet_preserved=base_name,
        additional_original_foundation_evidence='ORIGINAL_92AF_REPORT_AND_INHERITED_A6_LEDGER',
        original_mirror_zero_native_failed_run=51693785964,proposed_fresh_Foundation_replay_cancelled=True,
        repaired_packet_control_review_pending=True)
    (dest/'README.md').write_text('# Held original Foundation acceptance repair\n\n'
        'Separate unactivated packet; original sources, audits, packets, raw ledgers and receipts remain unchanged.\n\n'
        'Foundation is bound to the original92af accepted report and inherited A6 ledger. Incoming is checked in its own original one-target ledger. Exact source/object/trace keys agree before materialization. No old theorem is rebuilt or replayed.\n\n'
        +('Same2/2 scope; only original zero-native failed run51693785964 is allowlisted. All other prior runs hold.\n\n' if retry else
          'Same positive1/1 scope; the original zero-prior-run guard remains unchanged.\n\n')+
        'Native engine, runtime, caps, target sources and full intended-type audits are unchanged. Control review and a subsequent normal held CLI are pending; no native or release action has occurred.\n')
    changed={k for k,v in old_methods.items() if methods(source).get(k)!=v}
    assert changed==({'preflight','restore_support_inputs','release_and_dedup'} if retry else {'preflight','restore_support_inputs'})
    added=set(methods(source))-set(old_methods)
    assert added==({'validate_foundation_original_acceptance','validate_reviewed_prior_failure'} if retry else {'validate_foundation_original_acceptance'})
    assert main_text(source)==main_text(old);compile(source,str(dest/'controller.py'),'exec')
    for row in p['modules']:
        for n in [row['source_file'],row['audit_file']]:assert (dest/n).read_bytes()==(base/n).read_bytes()
    for n in ['reviewed_runner.py','runtime_reuse.py','lean_source.py','support_transport.json','intended_types.json',
              'dependency_selection.json','accepted_context_manifest.json.gz']:
        assert (dest/n).read_bytes()==(base/n).read_bytes(),n
    p['prepared_files']={x.relative_to(dest).as_posix():ident(x)['sha256'] for x in sorted(dest.rglob('*'))
        if x.is_file() and x.relative_to(dest).as_posix() not in {'pins.json','PUBLICATION_MANIFEST.json'}}
    save(dest/'pins.json',p)
    (ROOT/'work'/f'{new_name}.controller.diff').write_text(''.join(difflib.unified_diff(old.splitlines(keepends=True),
        source.splitlines(keepends=True),fromfile=base_name+'/controller.py',tofile=new_name+'/controller.py')))
    note={'status':'PREPARED_NORMAL_HELD_CLI_NOT_INVOKED','packet':new_name,'base_packet':base_name,
        'controller':ident(dest/'controller.py'),'pins':ident(dest/'pins.json'),'workflow':ident(wf),
        'foundation_transport':ident(dest/'foundation_original_transport.json'),'prepared_files':len(p['prepared_files']),
        'modules':p['module_count'],'endpoints':p['endpoint_count'],'selected_dependencies':p['accepted_dependency_pairs'],
        'retained_context':p['accepted_extended_context_pairs'],'native_maximum':p['scope']['maximum_native_processes'],
        'changed_methods':sorted(changed),'added_data_only_methods':sorted(added),'main_unchanged':True,
        'native_target_method_unchanged':methods(source)['verify_targets']==old_methods['verify_targets'],
        'sources_audits_imports_runtime_caps_unchanged':True,'original_packets_unchanged':True,
        'normal_held_cli_calls':0,'native_calls':0,'downloads':0,'ref_writes':0}
    save(ROOT/'work'/f'{new_name}.preparation.json',note);print(json.dumps(note,indent=2))

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('kind',choices=['mirror','positive']);build(parser.parse_args().kind)
