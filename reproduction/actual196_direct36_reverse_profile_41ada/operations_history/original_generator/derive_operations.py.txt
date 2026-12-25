#!/usr/bin/env python3
"""Derive five inert 36_profile operations from the completed 36_tail packet.

This source-only generator reads exact accepted metadata and frozen source text.
It does not import or run a preparation, launch, intake, proof guard, adapter,
control, compiler, checker, or solver. Its output needs independent review.
"""
import argparse
import ast
import copy
import difflib
import hashlib
import json
import os
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORK = HERE.parents[1]
PARENT = WORK / 'inactive_tail_constructor/derivative/packet'
PARENT_MANIFEST = 'db1bb8f3bfa7faf3b9ad4b92368545bc3cef4b85e331d761b419231909abfc11'
PARENT_PREPARATION = '3329e8972d84bc2b79c24ed3e0b3d80aecd347870b8140d6adac32e6fd778616'
PARENT_REVIEW = 'e2f51470f2d95af12f1837de0a683db9e259c7e0aceb4d659ddea449de5c9b19'
PREDECESSOR = '8987f613a15089619b3bd006bed3f747acaf8aca922b7af5c1ea7e506f9a9d13'
PREDECESSOR_COMMIT = '3dd4a8417e0f67db6f0c6c90a40593ef774f683a'
SOURCE_GENERATOR = '0947210cd2c23a2be6dedf6dc9f865cffde03d17b920730e26101029a9d8225b'
PROFILE_ORDER = 'anchor20-profile27-rc-both-coordinates-raw4-active-support'
COLLECTOR_ORDER = 'existing-pool-collector-support-left-before-right-diagonal-once'
NARROW = 'b5f2aaec8b9c406f403ab863b169e6f5bf7c69c7227d932c0b0f6a7acf77e74a'
COLLECTOR = '4cb7a1c22a3e1acda364b92447dd6dd2e58f7828e1a0804005f365d802b4c948'
PROFILE_REPORT = 'b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee'
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.InactiveTailProfileWitness'
PINS = {
    'prepare.py':'7dad1cec5dee38062a5615846f0986c3b93ae823606d943512ac217ef2aeb15c',
    'launch.py':'9d9bdc74303da7e0beb199924e4f805c4eaaf8ef382d246adcfcf22b24d0ee7d',
    'intake_preparation.py':'4de8e8b8bb30f684c2b9db6b4543d02fc66509bf5ea7f6b089246bb2fd78f1ca',
    'workflow_drafts/research-41ada-direct36-tail-prepare.yml':'1aba4b854a4267ef379834f0c79dba367cef8cc6669bbef85d9f2fc8581d1b1f',
    'workflow_drafts/research-41ada-direct36-tail-construct.yml':'c24e214a062379f302b37bc8438c7c2395464d90d53dad23d9b8f18bdf95039d',
}
MANIFEST_FIELDS = {
    'inactive_profile_order':True,
    'inactive_collector_order':True,
    'inactive_profile_lean_status':'FULL_PASS_1_SOURCE_9_ENDPOINTS',
    'inactive_profile_clauses':30736,
    'inactive_profile_new_variables':0,
    'inactive_profile_literals':61472,
    'inactive_profile_maximum_clause_length':2,
    'inactive_collector_clauses':361552,
    'inactive_collector_new_variables':0,
    'inactive_collector_literals':723104,
    'inactive_collector_maximum_clause_length':2,
    'profile_support_added_clauses':392288,
    'profile_support_added_variables':0,
}
RECEIPT_FIELDS = {
    **MANIFEST_FIELDS,
    'inactive_profile_order':PROFILE_ORDER,
    'inactive_collector_order':COLLECTOR_ORDER,
}
RESOURCES = {'memory_mib':6144,'total_seconds':1800,'solve_seconds':1500,'storage_reserve_mib':512}

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def enc(value):
    return (json.dumps(value,indent=2)+'\n').encode()

def canonical(value):
    return json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False)

def checked(path, digest=None):
    need(path.is_file() and not path.is_symlink(), 'Regular source input required: '+str(path))
    raw=path.read_bytes()
    if digest is not None:
        need(sha(raw)==digest,'Pinned input differs: '+str(path))
    return raw

def row(path, raw):
    return {'path':path,'bytes':len(raw),'sha256':sha(raw)}

def proof_entries(value):
    result={}
    def visit(item):
        if type(item) is dict:
            if {'path','bytes','sha256'} <= set(item):
                item={key:item[key] for key in ('path','bytes','sha256')}
                name=item['path']
                need(type(name) is str and name.startswith('dfa196_search/') and
                     not Path(name).is_absolute() and '..' not in Path(name).parts and
                     type(item['bytes']) is int and item['bytes']>0,
                     'Unsafe or malformed proof payload')
                need(name not in result or canonical(result[name])==canonical(item),
                     'Conflicting proof payload: '+name)
                result[name]=item
            else:
                for child in item.values():visit(child)
        elif type(item) is list:
            for child in item:visit(child)
    visit(value)
    return result

def replace(text, before, after, edits, label, occurrences=1):
    actual=text.count(before)
    need(actual>0 and (occurrences is None or actual==occurrences),
         'Source substitution differs: '+label)
    need(before!=after,'Empty source substitution: '+label)
    edits.append({'label':label,'before':before,'after':after,'occurrences':actual})
    return text.replace(before,after)

def inverse(original, current, edits):
    for entry in reversed(edits):
        need(current.count(entry['after'])==entry['occurrences'],
             'Ambiguous source inverse: '+entry['label'])
        current=current.replace(entry['after'],entry['before'])
    need(current==original,'Source inverse did not recover exact completed bytes')

def source_names(text, edits):
    text=replace(text,'direct36_tail','direct36_profile',edits,'owned_underscored_paths',None)
    text=replace(text,'direct36-tail','direct36-profile',edits,'owned_hyphenated_paths',None)
    return text

def field_checks(variable, fields, indent):
    return ''.join(indent+variable+'['+repr(key)+'] == '+repr(value)+' and\n'
                   for key,value in fields.items())

def dict_fields(fields, indent):
    return ''.join(indent+repr(key)+': '+repr(value)+',\n' for key,value in fields.items())

def context(args):
    parent_raw=checked(PARENT/'manifest.json',PARENT_MANIFEST)
    parent=json.loads(parent_raw)
    need(len(parent['files'])==204 and parent['resources_proposed']==RESOURCES,
         'Completed parent inventory or limits differ')
    old_gate=checked(WORK/'inactive_tail_constructor/derivative/preparation_result/preparation_pass.json',
                     PARENT_PREPARATION)
    old_review=checked(WORK/'inactive_tail_constructor/derivative/final_review/source_review.json',
                       PARENT_REVIEW)
    need(json.loads(old_gate)['manifest_sha256']==PARENT_MANIFEST and
         json.loads(old_review)['manifest_sha256']==PARENT_MANIFEST,'Parent metadata lineage differs')
    checked(HERE/'derive_source.py',SOURCE_GENERATOR)
    pin_raw=checked(args.proof_root/'inactive_profile_pin.json')
    pin=json.loads(pin_raw)
    need(pin.get('schema')=='p196-inactive-profile-proof-pin-v1' and
         pin.get('status')=='FULL_KERNEL_PASS' and pin.get('project')=='InactiveTailProfileWitness' and
         type(pin.get('module_count')) is int and pin['module_count']==1 and
         type(pin.get('endpoint_count')) is int and pin['endpoint_count']==9 and
         pin['reports']['profile_witness']['sha256']==PROFILE_REPORT,
         'Actual accepted ProfileWitness1/9 pin required')
    entries=proof_entries(pin)
    need(len(entries)==27,'Exact new proof payload count differs')
    for name,entry in entries.items():
        raw=checked(args.proof_root/'source'/name,entry['sha256'])
        need(len(raw)==entry['bytes'],'Proof payload byte count differs: '+name)
    readback_raw=checked(args.proof_readback)
    readback=json.loads(readback_raw)
    need(readback.get('status')=='PASS_ACTUAL_INACTIVE_PROFILE_COPY_READBACK' and
         readback.get('pin_sha256')==sha(pin_raw) and
         readback.get('guard_sha256')==pin['guard']['sha256'] and
         readback.get('original_inputs_unchanged') is True and
         type(readback.get('module_count')) is int and readback['module_count']==1 and
         type(readback.get('endpoint_count')) is int and readback['endpoint_count']==9 and
         type(readback.get('source_file_count')) is int and readback['source_file_count']==27 and
         type(readback.get('copied_file_count')) is int and readback['copied_file_count']==29,
         'Actual separate1/9 copy readback required')
    for key in ('checker_calls','compile_calls','proof_replays','solver_calls','old_controls'):
        need(type(readback.get(key)) is int and readback[key]==0,'Unexpected readback execution: '+key)
    identity=readback['identity']
    need(identity['status']=='PASS_BOUND_INACTIVE_PROFILE_SUPPORT' and
         identity['project']=='InactiveTailProfileWitness' and
         type(identity['modules']) is int and identity['modules']==1 and
         type(identity['endpoints']) is int and identity['endpoints']==9 and
         identity['primary_report_sha256']['profile_witness']==PROFILE_REPORT and
         identity['source_sha256'][MODULE]=='2394a06ca6568fdf7722b3d50f4015a9b66d30c010cce0f4bec75fb8b8e42d31' and
         identity['object_sha256'][MODULE]=='11c86b07ce4e2c95083789f9ee7c3137e627a93bc75a52712bea33ed79df1ed4' and
         identity['lean_replayed_here'] is False and identity['constructor_queries']==0 and
         identity['whole_repository_verification'] is False,'Wrong actual profile proof identity')
    need(canonical(readback['source_files'])==canonical(
         {name:{k:v for k,v in entry.items() if k!='path'} for name,entry in entries.items()}),
         'Exact source readback does not cover every new proof payload')
    controls_raw=checked(args.controls)
    controls=json.loads(controls_raw)
    need(controls.get('status')=='PASS_NEW_PROFILE_AND_COLLECTOR_CONTROLS' and
         controls.get('input_files_unchanged') is True,'Actual new controls required')
    for key in ('old_controls_repeated','solver_calls','native_queries','Lean_calls','checker_calls',
                'old_encoding_blocks_executed','allocation_attempts'):
        need(type(controls.get(key)) is int and controls[key]==0,'Unexpected controls scope: '+key)
    sizes=controls['sizes']
    need([x['states'] for x in sizes]==[20,21,23,36],'Actual four distinct size controls required')
    support=sizes[-1]
    for key,order,clauses in [('narrow_record',PROFILE_ORDER,30736),
                              ('collector_record',COLLECTOR_ORDER,361552)]:
        value=support[key]
        need(value['states']==36 and value['order']==order and value['clauses']==clauses and
             value['literals']==2*clauses and value['new_variables']==0 and
             value['maximum_clause_length']==2 and value['cutoff_interval']==[20,36] and
             value['cutoff_fixed_in_advance'] is False,'Actual unknown-cutoff support record differs')
    source_delta_raw=checked(args.source_derivation)
    source_delta=json.loads(source_delta_raw)
    need(source_delta['schema']=='p196-direct36-profile-exact-source-delta-v1' and
         source_delta['states']==source_delta['predecessor_states']==36 and
         source_delta['source_groups']==40 and source_delta['inverse_recovery']=='EXACT' and
         source_delta['proof_pin_sha256']==sha(pin_raw) and
         source_delta['proof_guard_sha256']==pin['guard']['sha256'] and
         source_delta['proof_readback_sha256']==sha(readback_raw) and
         source_delta['controls_sha256']==sha(controls_raw) and
         source_delta['native_queries']==source_delta['solver_calls']==source_delta['Lean_calls']==0 and
         source_delta['controls_repeated'] is False and len(source_delta['files'])==7,
         'Exact new seven-file source derivative required')
    output=args.source_derivation.parent
    new={entry['path']:entry for entry in source_delta['files']}
    need(len(new)==7,'Duplicate new source path')
    for name,entry in new.items():
        raw=checked(output/'source'/name,entry['sha256'])
        need(len(raw)==entry['bytes'],'Derived source byte count differs: '+name)
    old_names={'dfa196_search/'+name for name in
               ['direct36_tail_binding.json','prefix_exclusion_direct36_tail.py',
                'direct36_tail_records.py','run_actual196_direct36_tail.py']}
    for name in set(new)&set(entries):
        need(canonical(new[name])==canonical(entries[name]),'Derived guard and proof entry disagree: '+name)
    complete={x['path']:x for x in parent['files'] if x['path'] not in old_names}
    for name,entry in {**entries,**new}.items():
        need(name not in complete or canonical(complete[name])==canonical(entry),
             'Unexpected inherited source replacement: '+name)
        complete[name]=entry
    need(len(complete)==233,'Complete new constructor inventory must have233 entries')
    return {
        'parent_manifest_raw':parent_raw,'parent_preparation_raw':old_gate,'parent_review_raw':old_review,
        'pin_raw':pin_raw,'pin':pin,'readback_raw':readback_raw,'readback':readback,
        'controls_raw':controls_raw,'controls':controls,'source_delta_raw':source_delta_raw,
        'source_delta':source_delta,'source_files':complete,'profile_files':entries,
        'guard_sha':pin['guard']['sha256'],'pin_sha':sha(pin_raw),
        'pin_canonical_sha':sha(canonical(pin).encode()),'identity_sha':sha(canonical(identity).encode()),
        'readback_sha':sha(readback_raw),'controls_sha':sha(controls_raw),
        'source_delta_sha':sha(source_delta_raw),'output':output,
    }

def profile_constants(c):
    constants={
        'PROFILE_ORDER':PROFILE_ORDER,'COLLECTOR_ORDER':COLLECTOR_ORDER,
        'PROFILE_GUARD':c['guard_sha'],'PROFILE_ADAPTER':NARROW,
        'COLLECTOR_ADAPTER':COLLECTOR,'PROFILE_PIN':c['pin_sha'],
        'PROFILE_PIN_CANONICAL_SHA':c['pin_canonical_sha'],
        'PROFILE_IDENTITY_SHA':c['identity_sha'],'PROFILE_READBACK':c['readback_sha'],
        'PROFILE_CONTROLS':c['controls_sha'],'SOURCE_FILES':233,'PROFILE_FILES':27,
    }
    return '\n'+''.join(name+' = '+repr(value)+'\n' for name,value in constants.items())+'\n'

def derive_prepare(original,c):
    edits=[]
    text=source_names(original,edits)
    for before,after,label in [
        ('Prepare same-size36 tail reset with inherited9/62,4/16,4/10 and separate2/19.',
         'Prepare distinct36 profile support with inherited9/62,4/16,4/10,2/19 and separate1/9.','scope_docstring'),
        ('PARENT_MANIFEST="0d253896ddfdc4992c07b608e0967794cf70fac4904b1dc758dc3d73b439088c"',
         'PARENT_MANIFEST='+repr(PARENT_MANIFEST),'completed_parent_manifest'),
        ('PARENT_PREPARATION="c99dc88e8f36c31268e988c92a62f2c9c6f83e257570260618350b3e0c720a08"',
         'PARENT_PREPARATION='+repr(PARENT_PREPARATION),'completed_parent_preparation'),
        ('PARENT_REVIEW="d6132c9bec7d28e8cfb507f9f050b6029aa4c7c056c009d3aa9082790146f0c5"',
         'PARENT_REVIEW='+repr(PARENT_REVIEW),'completed_parent_review'),
        ('PREDECESSOR_READBACK="76f0c8ce22bc674bd188ceac920e2dd8420f98a677d49ba80cb72a84de0d085f"',
         'PREDECESSOR_READBACK='+repr(PREDECESSOR),'completed_parent_terminal'),
        ('parent=package.parent/"actual196_direct36_41ada"',
         'parent=package.parent/"actual196_direct36_tail_41ada"','completed_parent_package'),
        ('old_gate["status"]=="PASS_DIRECT36_REACHABLE_CUTOFF_RUNTIME_PREPARATION"',
         'old_gate["status"]=="PASS_DIRECT36_TAIL_RUNTIME_PREPARATION"','actual_parent_preparation_status'),
        ('old_review["status"]=="PASS_DIRECT36_CONSTRUCTION_SOURCE_REVIEW"',
         'old_review["status"]=="PASS_DIRECT36_TAIL_CONSTRUCTION_SOURCE_REVIEW"','actual_parent_review_status'),
        ('prior["run_id"]==51697895953','prior["run_id"]==51707123790','original_predecessor_run'),
        ('prior["source_commit"]=="bb2fb5349218c4476f2b090e7eac25bdb41f401b"',
         'prior["source_commit"]=="8057a81802cc002d5c627beafe649dc5a03e1ad1"','original_predecessor_source'),
        ('"4818d8d439afdc67220e76a725f47fc1ce8e68c4970ffe24c0c01acc492acca2"',
         '"23c933e4786a0d2769b66ed7563d390ab33d66eae7bb82eb2727b46ee92cbf9f"','original_predecessor_query'),
        ('len(manifest["files"])==204','len(manifest["files"])==SOURCE_FILES','complete_child_source_count'),
    ]:
        text=replace(text,before,after,edits,label)
    marker='def sha(raw):return hashlib.sha256(raw).hexdigest()\n'
    text=replace(text,marker,profile_constants(c)+marker,edits,'exact_new_proof_and_controls_constants')
    marker='         manifest["cutoff_fixed_in_advance"] is False,\n'
    text=replace(text,marker,field_checks('manifest',MANIFEST_FIELDS,'         ')+
        '         manifest["inactive_profile_proof_pin_sha256"]==PROFILE_PIN and\n'
        '         manifest["inactive_profile_proof_readback_sha256"]==PROFILE_READBACK and\n'
        '         manifest["inactive_profile_controls_sha256"]==PROFILE_CONTROLS and\n'+marker,
        edits,'new_profile_manifest_fields')
    marker='         "inactive_tail_gate.py","inactive_tail_adapter.py")}\n'
    text=replace(text,marker,
        '         "inactive_tail_gate.py","inactive_tail_adapter.py",\n'
        '         "inactive_profile_gate.py","inactive_profile_adapter.py","inactive_collector_adapter.py")}\n',
        edits,'required_new_guard_and_adapters')
    for before,after,label in [
        ('("prefix_exclusion_direct36_profile.py","prefix_exclusion_direct36.py")',
         '("prefix_exclusion_direct36_profile.py","prefix_exclusion_direct36_tail.py")','prefix_inverse_parent'),
        ('("direct36_profile_records.py","direct36_records.py")',
         '("direct36_profile_records.py","direct36_tail_records.py")','records_inverse_parent'),
        ('("run_actual196_direct36_profile.py","run_actual196_direct36.py")',
         '("run_actual196_direct36_profile.py","run_actual196_direct36_tail.py")','driver_inverse_parent'),
        ('expected=json.loads(old["dfa196_search/direct36_binding.json"])',
         'expected=json.loads(old["dfa196_search/direct36_tail_binding.json"])','binding_inverse_parent'),
        ('    expected.update(inactive_tail_order=INACTIVE_ORDER,\n'
         '                    inactive_tail_gate=binding["inactive_tail_gate"],\n'
         '                    predecessor_construction=binding["predecessor_construction"])\n',
         '    expected.update(inactive_profile_order=PROFILE_ORDER,\n'
         '                    inactive_collector_order=COLLECTOR_ORDER,\n'
         '                    inactive_profile_gate=binding["inactive_profile_gate"],\n'
         '                    predecessor_construction=binding["predecessor_construction"])\n',
         'only_new_binding_fields_and_structural_predecessor'),
        ('         binding["inactive_tail_gate"]["endpoint_count"]==19,\n',
         '         binding["inactive_tail_gate"]["endpoint_count"]==19 and\n'
         '         binding["inactive_profile_gate"]["schema"]=="p196-inactive-profile-proof-pin-v1" and\n'
         '         binding["inactive_profile_gate"]["status"]=="FULL_KERNEL_PASS" and\n'
         '         type(binding["inactive_profile_gate"]["module_count"]) is int and\n'
         '         binding["inactive_profile_gate"]["module_count"]==1 and\n'
         '         type(binding["inactive_profile_gate"]["endpoint_count"]) is int and\n'
         '         binding["inactive_profile_gate"]["endpoint_count"]==9 and\n'
         '         sha(json.dumps(binding["inactive_profile_gate"],sort_keys=True,separators=(",",":"),allow_nan=False).encode())==PROFILE_PIN_CANONICAL_SHA,\n',
         'exact_separate_profile_pin'),
        ('predecessor["run"]==51697895953','predecessor["run"]==51707123790','binding_original_predecessor_run'),
        ('predecessor["result_commit"]=="a91570104cb3329ddc9214723996f745bd10fc13"',
         'predecessor["result_commit"]=='+repr(PREDECESSOR_COMMIT),'binding_original_predecessor_result'),
        ('        ("prefix_exclusion_direct36.py","direct36_records.py",\n'
         '         "run_actual196_direct36.py","direct36_binding.json")}\n',
         '        ("prefix_exclusion_direct36_tail.py","direct36_tail_records.py",\n'
         '         "run_actual196_direct36_tail.py","direct36_tail_binding.json")}\n',
         'replace_only_parent_owned_four_sources'),
        ('need(len(changed)==6 and len({row["path"] for row in changed})==6,"Wrong six-source delta")',
         'need(len(changed)==7 and len({row["path"] for row in changed})==7,"Wrong seven-source delta")',
         'exact_seven_file_derivative'),
        ('"Declared36-tail source differs"','"Declared36-profile source differs"','new_source_diagnostic'),
    ]:
        text=replace(text,before,after,edits,label)
    marker='    changed=derivation["files"]\n'
    text=replace(text,marker,
        '    collect(binding["inactive_profile_gate"])\n'
        '    need(len(pins)==182,"Incomplete inherited and separate1/9 proof payload")\n'
        '    for name,row in pins.items():\n'
        '        need(name in new and len(new[name])==row["bytes"] and sha(new[name])==row["sha256"],\n'
        '             "Bound complete profile-support proof payload differs: "+name)\n'+marker,
        edits,'complete_new_proof_payload_union')
    marker='    return manifest,manifest_raw,old,new\n'
    text=replace(text,marker,
        '    need(sha(new["dfa196_search/inactive_profile_gate.py"])==PROFILE_GUARD and\n'
        '         sha(new["dfa196_search/inactive_profile_adapter.py"])==PROFILE_ADAPTER and\n'
        '         sha(new["dfa196_search/inactive_collector_adapter.py"])==COLLECTOR_ADAPTER,\n'
        '         "Reviewed new support guard/adapters changed")\n'
        '    profile_controls=json.loads(bound(package/"inactive_profile_controls/result.json",PROFILE_CONTROLS))\n'
        '    need(profile_controls["status"]=="PASS_NEW_PROFILE_AND_COLLECTOR_CONTROLS" and\n'
        '         profile_controls["input_files_unchanged"] is True and\n'
        '         all(type(profile_controls[k]) is int and profile_controls[k]==0 for k in\n'
        '             ("old_controls_repeated","solver_calls","native_queries","Lean_calls","checker_calls",\n'
        '              "old_encoding_blocks_executed","allocation_attempts")),\n'
        '         "Actual new support controls differ")\n'
        '    expected_support='+repr(c['controls']['sizes'][-1])+'\n'
        '    selected=[x for x in profile_controls["sizes"] if type(x["states"]) is int and x["states"]==36]\n'
        '    need(len(selected)==1 and same_json(selected[0],expected_support),\n'
        '         "Actual complete support/control records differ")\n'+marker,
        edits,'new_controls_read_only_exact_receipt')
    marker='    inactive=groups["inactive_tail_lean_gate"]\n'
    text=replace(text,marker,marker+'    profile=groups["inactive_profile_lean_gate"]\n',
                 edits,'separate_profile_source_summary')
    text=replace(text,'package.parent/"actual196_direct36_41ada"/"preparation_pass.json"',
                 'package.parent/"actual196_direct36_tail_41ada"/"preparation_pass.json"',
                 edits,'materialization_parent_preparation')
    text=replace(text,'need(len(groups)==36 and','need(len(groups)==40 and',edits,'forty_source_groups')
    marker='         sha(json.dumps(inactive,sort_keys=True,separators=(",",":"),allow_nan=False).encode())==INACTIVE_IDENTITY_SHA,\n'
    text=replace(text,marker,
        '         sha(json.dumps(inactive,sort_keys=True,separators=(",",":"),allow_nan=False).encode())==INACTIVE_IDENTITY_SHA and\n'
        '         same_json(inactive,old_gate["inactive_tail_gate"]) and\n'
        '         type(profile["modules"]) is int and profile["modules"]==1 and\n'
        '         type(profile["endpoints"]) is int and profile["endpoints"]==9 and\n'
        '         profile["status"]=="PASS_BOUND_INACTIVE_PROFILE_SUPPORT" and\n'
        '         profile["lean_replayed_here"] is False and\n'
        '         profile["whole_repository_verification"] is False and\n'
        '         type(profile["constructor_queries"]) is int and profile["constructor_queries"]==0 and\n'
        '         sha(json.dumps(profile,sort_keys=True,separators=(",",":"),allow_nan=False).encode())==PROFILE_IDENTITY_SHA,\n',
        edits,'materialization_exact_new_identity_and_old_tail_identity')
    text=replace(text,'"status":"PASS_DIRECT36_TAIL_RUNTIME_PREPARATION",',
                 '"status":"PASS_DIRECT36_PROFILE_RUNTIME_PREPARATION",',edits,'new_preparation_status')
    marker='      "cutoff_fixed_in_advance":False,\n'
    text=replace(text,marker,
        '      "inactive_profile_gate":profile,\n'+dict_fields(RECEIPT_FIELDS,'      ')+
        '      "inactive_profile_controls_sha256":PROFILE_CONTROLS,\n'+marker,
        edits,'new_receipt_profile_identity_and_accounting')
    inverse(original,text,edits)
    ast.parse(text,filename='prepare.py')
    return text,edits

def derive_launch(original,c):
    edits=[]
    text=source_names(original,edits)
    text=replace(text,'"""Launch the single reviewed36-state incoming-profile query after exact proof/preparation checks."""',
                 '"""Launch one distinct36-profile query after all five exact proof/preparation groups."""',
                 edits,'launch_scope')
    text=replace(text,'def sha(raw):\n',profile_constants(c)+'def sha(raw):\n',
                 edits,'exact_new_profile_constants')
    for before,after,label in [
        ('p196-reviewed-inactive-tail-direct36-dispatch-v1','p196-reviewed-inactive-profile-direct36-dispatch-v1','owned_dispatch_schema'),
        ('"PASS_DIRECT36_TAIL_RUNTIME_PREPARATION"','"PASS_DIRECT36_PROFILE_RUNTIME_PREPARATION"','owned_preparation_status'),
        ('"PASS_DIRECT36_TAIL_CONSTRUCTION_SOURCE_REVIEW"','"PASS_DIRECT36_PROFILE_CONSTRUCTION_SOURCE_REVIEW"','owned_review_status'),
        ('gate["source_groups"] == 36','gate["source_groups"] == 40','complete_source_group_count'),
        ('LAUNCHING_ONE_REVIEWED36_INACTIVE_TAIL_QUERY','LAUNCHING_ONE_REVIEWED36_INACTIVE_PROFILE_QUERY','owned_launch_status'),
    ]:
        text=replace(text,before,after,edits,label)
    marker='         manifest["cutoff_fixed_in_advance"] is False,\n'
    text=replace(text,marker,field_checks('manifest',MANIFEST_FIELDS,'         ')+
        '         manifest["inactive_profile_proof_pin_sha256"] == PROFILE_PIN and\n'
        '         manifest["inactive_profile_proof_readback_sha256"] == PROFILE_READBACK and\n'
        '         manifest["inactive_profile_controls_sha256"] == PROFILE_CONTROLS and\n'+marker,
        edits,'launch_complete_profile_manifest')
    marker='         gate["cutoff_fixed_in_advance"] is False,\n'
    text=replace(text,marker,field_checks('gate',RECEIPT_FIELDS,'         ')+
        '         type(gate["inactive_profile_gate"]["modules"]) is int and gate["inactive_profile_gate"]["modules"] == 1 and\n'
        '         type(gate["inactive_profile_gate"]["endpoints"]) is int and gate["inactive_profile_gate"]["endpoints"] == 9 and\n'
        '         sha(json.dumps(gate["inactive_profile_gate"],sort_keys=True,separators=(",",":"),allow_nan=False).encode()) == PROFILE_IDENTITY_SHA and\n'
        '         gate["inactive_profile_controls_sha256"] == PROFILE_CONTROLS and\n'+marker,
        edits,'launch_actual_profile_preparation_identity')
    marker='         materialization["p196_native_queries"] == materialization["solver_calls"] == 0,\n'
    text=replace(text,marker,
        '         same_json(materialization["inactive_profile_gate"], gate["inactive_profile_gate"]) and\n'
        '         materialization["inactive_profile_order"] == gate["inactive_profile_order"] and\n'
        '         materialization["inactive_collector_order"] == gate["inactive_collector_order"] and\n'
        '         materialization["inactive_profile_controls_sha256"] == gate["inactive_profile_controls_sha256"] and\n'+marker,
        edits,'launch_new_identity_copy_equality')
    marker='        "dispatch_sha256": sha(dispatch_raw), "command": command, "resources": resources,\n'
    text=replace(text,marker,
        '        "inactive_profile_gate": materialization["inactive_profile_gate"],\n'
        '        "inactive_profile_order": materialization["inactive_profile_order"],\n'
        '        "inactive_collector_order": materialization["inactive_collector_order"],\n'
        '        "inactive_profile_controls_sha256": materialization["inactive_profile_controls_sha256"],\n'+marker,
        edits,'launch_receipt_separate_new_proof')
    inverse(original,text,edits)
    ast.parse(text,filename='launch.py')
    return text,edits

def derive_intake(original,c):
    edits=[]
    text=source_names(original,edits)
    for before,after,label,occurrences in [
        ('First36-tail','First36-profile','intake_scope_prose',None),
        ('p196-inactive-tail-direct36-v1','p196-inactive-profile-direct36-v1','owned_manifest_schema',1),
        ('PARENT_PREPARATION = \'c99dc88e8f36c31268e988c92a62f2c9c6f83e257570260618350b3e0c720a08\'',
         'PARENT_PREPARATION = '+repr(PARENT_PREPARATION),'actual_parent_preparation',1),
        ('PASS_DIRECT36_TAIL_RUNTIME_PREPARATION','PASS_DIRECT36_PROFILE_RUNTIME_PREPARATION','owned_runtime_preparation_status',1),
        ('PASS_ORIGINAL_DIRECT36_TAIL_PREPARATION_ARTIFACT_READBACK',
         'PASS_ORIGINAL_DIRECT36_PROFILE_PREPARATION_ARTIFACT_READBACK','owned_intake_status',1),
        ('"source_groups": 36','"source_groups": 40','forty_source_groups',1),
        ('len(rows) == 204','len(rows) == SOURCE_FILES','source_file_count_guard',1),
        ('"Exactly 204 frozen source/evidence files are required"',
         '"Exactly233 frozen source/evidence files are required"','source_count_diagnostic',1),
        ('"Original preparation does not bind all 204 exact ordered file entries"',
         '"Original preparation does not bind all233 exact ordered file entries"','source_count_receipt_diagnostic',1),
        ('"source_files": 204','"source_files": SOURCE_FILES','output_source_file_count',2),
    ]:
        text=replace(text,before,after,edits,label,occurrences)
    marker='def need(ok, message):\n'
    text=replace(text,marker,profile_constants(c)+marker,edits,'exact_new_profile_intake_constants')
    marker='def check_packet(package, proof_raw, anchored_raw, reachable_raw, inactive_raw):\n'
    text=replace(text,marker,
        'def check_packet(package, proof_raw, anchored_raw, reachable_raw, inactive_raw, profile_raw):\n',
        edits,'new_separate_proof_readback_input')
    marker='        "cutoff_fixed_in_advance": False,\n'
    # This same literal occurs once in manifest scope and once in original receipt scope.
    manifest_marker='    }, "Frozen First36-profile package")\n'
    text=replace(text,manifest_marker,
        dict_fields(MANIFEST_FIELDS,'        ')+
        '        "inactive_profile_proof_pin_sha256": PROFILE_PIN,\n'
        '        "inactive_profile_proof_readback_sha256": PROFILE_READBACK,\n'
        '        "inactive_profile_controls_sha256": PROFILE_CONTROLS,\n'+manifest_marker,
        edits,'frozen_manifest_profile_fields')
    marker='    need(digest(proof_raw) == PROOF_READBACK, "Actual accepted proof readback differs")\n'
    text=replace(text,marker,
        '    need(bindings["dfa196_search/inactive_profile_gate.py"]["sha256"] == PROFILE_GUARD and\n'
        '         bindings["dfa196_search/inactive_profile_adapter.py"]["sha256"] == PROFILE_ADAPTER and\n'
        '         bindings["dfa196_search/inactive_collector_adapter.py"]["sha256"] == COLLECTOR_ADAPTER,\n'
        '         "Reviewed profile-support guard or adapters differ")\n'
        '    need(digest(package_file(package, "inactive_profile_pin.json")) == PROFILE_PIN and\n'
        '         digest(package_file(package, "inactive_profile_controls/result.json")) == PROFILE_CONTROLS,\n'
        '         "Original profile pin or new controls bytes differ")\n'+marker,
        edits,'exact_new_guard_adapter_pin_controls_bytes')
    marker='    binding = strict_json(package_file(package, "source/dfa196_search/direct36_profile_binding.json"))\n'
    text=replace(text,marker,
        '    need(digest(profile_raw) == PROFILE_READBACK, "Actual separate1/9 readback differs")\n'
        '    profile = strict_json(profile_raw)\n'
        '    compare_fields(profile, {"status": "PASS_ACTUAL_INACTIVE_PROFILE_COPY_READBACK",\n'
        '        "pin_sha256": PROFILE_PIN, "guard_sha256": PROFILE_GUARD,\n'
        '        "module_count": 1, "endpoint_count": 9, "source_file_count": 27,\n'
        '        "copied_file_count": 29, "original_inputs_unchanged": True,\n'
        '        "checker_calls": 0, "compile_calls": 0, "proof_replays": 0,\n'
        '        "solver_calls": 0, "old_controls": 0}, "Actual separate1/9 evidence")\n'
        '    need(digest(json.dumps(profile["identity"],sort_keys=True,separators=(",",":"),allow_nan=False).encode()) == PROFILE_IDENTITY_SHA,\n'
        '         "Actual simultaneous profile-support identity differs")\n'
        '    profile_files = profile.get("source_files")\n'
        '    need(isinstance(profile_files,dict) and len(profile_files) == PROFILE_FILES,\n'
        '         "Incomplete1/9 original proof payload")\n'
        '    for name,entry in profile_files.items():\n'
        '        need(same_json(bindings.get(name), {"path": name, **entry}), "Profile-support proof file differs")\n'+marker,
        edits,'exact_profile_readback_and_all27_payloads')
    marker='    return manifest_raw, manifest, prepare_sha, proof, anchored, reachable, inactive, binding\n'
    text=replace(text,marker,
        '    need(binding.get("inactive_profile_order") == PROFILE_ORDER and\n'
        '         binding.get("inactive_collector_order") == COLLECTOR_ORDER and\n'
        '         digest(json.dumps(binding.get("inactive_profile_gate"),sort_keys=True,separators=(",",":"),allow_nan=False).encode()) == PROFILE_PIN_CANONICAL_SHA,\n'
        '         "Actual profile-support binding differs")\n'
        '    return manifest_raw, manifest, prepare_sha, proof, anchored, reachable, inactive, profile, binding\n',
        edits,'complete_binding_return')
    marker='def check_receipts(payloads, manifest_raw, manifest, prepare_sha, proof, anchored, reachable, inactive, binding, source):\n'
    text=replace(text,marker,
        'def check_receipts(payloads, manifest_raw, manifest, prepare_sha, proof, anchored, reachable, inactive, profile, binding, source):\n',
        edits,'profile_receipt_parameter')
    marker='    }, "Original First36-profile preparation receipt")\n'
    text=replace(text,marker,dict_fields(RECEIPT_FIELDS,'        ')+
        '        "inactive_profile_controls_sha256": PROFILE_CONTROLS,\n'+marker,
        edits,'actual_preparation_profile_fields')
    marker='    base = strict_json(payloads["materialization_receipt.json"][1])\n'
    text=replace(text,marker,
        '    need(same_json(preparation.get("inactive_profile_gate"), profile["identity"]),\n'
        '         "Preparation does not contain the exact separate1/9 proof identity")\n'+marker,
        edits,'actual_profile_identity_equality')
    marker='    parser.add_argument("--inactive-proof-readback", required=True, type=Path)\n'
    text=replace(text,marker,marker+
        '    parser.add_argument("--profile-proof-readback", required=True, type=Path)\n',
        edits,'explicit_profile_readback_cli')
    marker='    manifest_raw, manifest, prepare_sha, proof, anchored, reachable, inactive, binding = check_packet(args.package, proof_raw, anchored_raw, reachable_raw, inactive_raw)\n'
    text=replace(text,marker,
        '    profile_raw = bounded_file(args.profile_proof_readback)\n'
        '    manifest_raw, manifest, prepare_sha, proof, anchored, reachable, inactive, profile, binding = check_packet(args.package, proof_raw, anchored_raw, reachable_raw, inactive_raw, profile_raw)\n',
        edits,'load_original_profile_readback_bytes')
    text=replace(text,
        '                                     proof, anchored, reachable, inactive, binding, args.source_commit)\n',
        '                                     proof, anchored, reachable, inactive, profile, binding, args.source_commit)\n',
        edits,'profile_receipt_check_call')
    marker='        "inactive_tail_gate": inactive["identity"],\n'
    text=replace(text,marker,marker+
        '        "inactive_profile_proof_readback_sha256": digest(profile_raw),\n'
        '        "inactive_profile_gate": profile["identity"],\n'
        '        "inactive_profile_order": PROFILE_ORDER, "inactive_collector_order": COLLECTOR_ORDER,\n'
        '        "inactive_profile_controls_sha256": PROFILE_CONTROLS,\n',
        edits,'intake_result_profile_evidence')
    marker='    write_new(args.output / "inactive_proof_readback.json", inactive_raw)\n'
    text=replace(text,marker,marker+
        '    write_new(args.output / "profile_proof_readback.json", profile_raw)\n',
        edits,'preserve_original_profile_readback_bytes')
    inverse(original,text,edits)
    ast.parse(text,filename='intake_preparation.py')
    return text,edits

def derive_workflow(original,kind):
    edits=[]
    text=source_names(original,edits)
    marker='            reproduction/actual196_direct36_profile_41ada\n'
    text=replace(text,marker,
        '            reproduction/actual196_direct36_tail_41ada\n'+marker,
        edits,'preserve_completed_parent_package_for_read_only_checks')
    if kind=='prepare':
        text=replace(text,
            'Validate inherited9/62,4/16,4/10 and separate inactive-tail2/19 with exact inputs',
            'Validate inherited9/62,4/16,4/10,2/19 and separate profile-support1/9 with exact inputs',
            edits,'preparation_step_scope')
    else:
        text=replace(text,
            'Launch one distinct36-tail query with accepted reachable ordering and inactive-tail reset',
            'Launch one distinct36-profile query with accepted simultaneous profile support',
            edits,'launch_step_scope')
    inverse(original,text,edits)
    return text,edits

def write_frozen(path,raw):
    need(not path.is_symlink(),'Output symlink forbidden: '+str(path))
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():
        need(path.is_file() and path.read_bytes()==raw,'Different existing frozen output: '+str(path))
        return
    with path.open('xb') as handle:
        handle.write(raw);handle.flush();os.fsync(handle.fileno())
    need(path.read_bytes()==raw,'Output readback differs')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof-root',required=True,type=Path)
    parser.add_argument('--proof-readback',required=True,type=Path)
    parser.add_argument('--controls',required=True,type=Path)
    parser.add_argument('--source-derivation',type=Path,default=HERE/'packet/source_derivation.json')
    args=parser.parse_args()
    c=context(args)
    output=c['output']
    need(output.resolve()==(HERE/'packet').resolve(),'Use the owned source packet only')
    need(not (output/'operations_derivation.json').exists(),'Preserve the existing completed operations derivative')
    original={name:checked(PARENT/name,digest).decode() for name,digest in PINS.items()}
    tasks=[
        ('prepare.py','prepare.py',derive_prepare),
        ('launch.py','launch.py',derive_launch),
        ('intake_preparation.py','intake_preparation.py',derive_intake),
    ]
    files,changes={},{}
    for before_name,after_name,fn in tasks:
        text,edits=fn(original[before_name],c)
        files[after_name]=text.encode()
        changes[after_name]={'parent_path':before_name,'parent_sha256':PINS[before_name],
                            'child_sha256':sha(text.encode()),'edits':edits,'inverse':'EXACT'}
    for kind in ('prepare','construct'):
        before_name='workflow_drafts/research-41ada-direct36-tail-'+kind+'.yml'
        after_name='workflow_drafts/research-41ada-direct36-profile-'+kind+'.yml'
        text,edits=derive_workflow(original[before_name],kind)
        files[after_name]=text.encode()
        changes[after_name]={'parent_path':before_name,'parent_sha256':PINS[before_name],
                            'child_sha256':sha(text.encode()),'edits':edits,'inverse':'EXACT'}
    manifest_fields={
        'schema':'p196-inactive-profile-direct36-v1',
        **MANIFEST_FIELDS,
        'parent_source_commit':'8057a81802cc002d5c627beafe649dc5a03e1ad1',
        'structural_predecessor_result_commit':PREDECESSOR_COMMIT,
        'predecessor_readback_sha256':PREDECESSOR,
        'inactive_profile_proof_pin_sha256':c['pin_sha'],
        'inactive_profile_proof_readback_sha256':c['readback_sha'],
        'inactive_profile_controls_sha256':c['controls_sha'],
        'prepare_source_sha256':sha(files['prepare.py']),
        'source_derivation_sha256':c['source_delta_sha'],
    }
    contract={
        'schema':'p196-direct36-profile-operations-contract-v1',
        'status':'INERT_SOURCE_READY_FOR_INDEPENDENT_REVIEW',
        'branch':'research/41ada-actual196-direct36-profile',
        'prefix':'reproduction/actual196_direct36_profile_41ada',
        'manifest_updates':manifest_fields,
        'source_files':233,'source_groups':40,'combined_proof_bindings':182,
        'new_proof_files':27,'separate_proof_groups':[[9,62],[4,16],[4,10],[2,19],[1,9]],
        'resources':RESOURCES,
        'package_inputs':{
            'inactive_profile_pin.json':c['pin_sha'],
            'inactive_profile_proof_readback.json':c['readback_sha'],
            'inactive_profile_controls/result.json':c['controls_sha'],
            'predecessor_readback.json':PREDECESSOR,
        },
        'preparation_status':'PASS_DIRECT36_PROFILE_RUNTIME_PREPARATION',
        'source_review_status':'PASS_DIRECT36_PROFILE_CONSTRUCTION_SOURCE_REVIEW',
        'dispatch_schema':'p196-reviewed-inactive-profile-direct36-dispatch-v1',
        'intake_status':'PASS_ORIGINAL_DIRECT36_PROFILE_PREPARATION_ARTIFACT_READBACK',
        'intake_additional_argument':'--profile-proof-readback',
        'launch_and_native_query_executed':False,'old_controls_repeated':False,
        'proof_calls':0,'P196':'UNRESOLVED',
    }
    derivation={
        'schema':'p196-direct36-profile-exact-operations-delta-v1',
        'status':'SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW',
        'generator_sha256':sha(Path(__file__).read_bytes()),
        'source_generator_sha256':SOURCE_GENERATOR,
        'parent_manifest_sha256':PARENT_MANIFEST,
        'parent_preparation_sha256':PARENT_PREPARATION,
        'parent_source_review_sha256':PARENT_REVIEW,
        'predecessor_readback_sha256':PREDECESSOR,
        'source_derivation_sha256':c['source_delta_sha'],
        'profile_pin_sha256':c['pin_sha'],'profile_guard_sha256':c['guard_sha'],
        'profile_readback_sha256':c['readback_sha'],'profile_identity_sha256':c['identity_sha'],
        'new_controls_sha256':c['controls_sha'],'states':36,'source_groups':40,
        'source_files':233,'combined_proof_bindings':182,'deltas':changes,
        'inverse_recovery':'EXACT','source_imports':0,'wrapper_executions':0,
        'proof_guard_calls':0,'adapter_calls':0,'controls_repeated':False,
        'Lean_calls':0,'checker_calls':0,'solver_calls':0,'native_queries':0,
        'files':[row(name,raw) for name,raw in sorted(files.items())],
        'operations_contract_sha256':sha(enc(contract)),
    }
    files['operations_contract.json']=enc(contract)
    files['operations_derivation.json']=enc(derivation)
    history={}
    for name,text in original.items():
        history['original36_tail/'+name]=text.encode()
    for name,data in files.copy().items():
        if name in changes:
            before_name=changes[name]['parent_path']
            patch=''.join(difflib.unified_diff(original[before_name].splitlines(True),
                data.decode().splitlines(True),fromfile='completed36_tail/'+before_name,tofile='distinct36_profile/'+name))
            history['diffs/'+name+'.diff']=patch.encode()
    for name,raw in [
        ('parent_manifest.json',c['parent_manifest_raw']),
        ('parent_preparation_pass.json',c['parent_preparation_raw']),
        ('parent_source_review.json',c['parent_review_raw']),
        ('actual_profile_pin.json',c['pin_raw']),
        ('actual_profile_readback.json',c['readback_raw']),
        ('actual_new_controls.json',c['controls_raw']),
    ]:
        history['inputs/'+name]=raw
    destinations={**{output/name:raw for name,raw in files.items()},
                  **{HERE/'operations_history'/name:raw for name,raw in history.items()}}
    for path,raw in destinations.items():
        need(not path.is_symlink() and (not path.exists() or path.is_file() and path.read_bytes()==raw),
             'Frozen destination collision: '+str(path))
    for path,raw in destinations.items():
        write_frozen(path,raw)
    print(json.dumps({
        'status':derivation['status'],'operations':5,'source_files':233,'source_groups':40,
        'operations_derivation_sha256':sha(enc(derivation)),
        'operations_contract_sha256':sha(enc(contract)),
        'files':derivation['files'],'wrapper_executions':0,'proof_calls':0,
        'controls_repeated':False,'native_queries':0,
    }))

if __name__=='__main__':
    main()

