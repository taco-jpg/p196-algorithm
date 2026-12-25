#!/usr/bin/env python3
"""Derive five inert reverse-collector operations from completed36_profile.

This generator checks exact source/evidence bytes only. It never imports a proof
guard, adapter, constructor, preparation, intake, compiler, checker or solver.
All output wrappers require independent review before runtime preparation.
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
PARENT = WORK / 'inactive_profile_constructor/derivative/packet'
PARENT_MANIFEST = 'd9902317f95bc5a4b701200e1dd90fcd18d92c22e46b21d5f7e9f5d6d536a241'
PARENT_PREPARATION = '418527304e736c837f89c4e53a667ec109c06c4c342fe17a8c62d2e81700a2a8'
PARENT_REVIEW = 'c241d016165911b021e3ff03af0fcdf8fd344e566c97b5e15d579865b573a8e2'
PREDECESSOR = '7255d14db5ce41a4395ef47a16e0dd9566e10925edbdf4823461faed608634fb'
PREDECESSOR_COMMIT = '6d45f5632b63da5b23c742340c41149969bc393e'
SOURCE_GENERATOR = 'e4f2573a2d5c279abd8717c2221d67f342f9e629287fbc0f54d11843f89e8068'
ORDER = 'source-set-major-a-b-then-target-input-major-a-b-output-order'
ADAPTER = '5587a92235dea54683086df0dfad1d9a1e6a832888bca68393a13baff113f50b'
CONTROLS = '3e813281a9c4641bf0259577ade01d0debba7324a797fc79a043437ba8399cd4'
PRIMARY = '7a3e06edd01f9f77114beb782e1e7776dacd6e0eb22d37903cd90a6eac968e8b'
FORMAL_SOURCE = '1b820d4a810bfbe939b41f72a18b2f6efc5713ce88b243731efc14070a0fd06c'
OBJECT = '053a8804cab5cf9a8d3e3ecc11ead5ebb68b18f62778979a02f77dbc4cff3137'
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCollectorReverse'
READBACK_STATUS = 'PASS_ACTUAL_REVERSE_PROFILE_COPY_READBACK'
IDENTITY_STATUS = 'PASS_BOUND_PROFILE_COLLECTOR_REVERSE'
SOURCE_FILES = 263
PROOF_FILES = 29
COMBINED_PROOF_FILES = 211
PINS = {
    'prepare.py':'51458d272b5c543198114fa98c96402b44d7f3c36387c31d594c4d6354b02900',
    'launch.py':'dabadb29652d2a1145833b9beab74e623f853198df5ee51675130deef997a387',
    'intake_preparation.py':'cc70d5ccfcf4a5f4cb69b8dcc0a353ef789910aacb9a827bdeebd222e9ec652c',
    'workflow_drafts/research-41ada-direct36-profile-prepare.yml':'82858ec941e9dc8e0b99455c7ff493140c6e327fc4b8e80bb62baad5b9b4c48b',
    'workflow_drafts/research-41ada-direct36-profile-construct.yml':'80516127accb3ac6b0235fed5f415863eaad418495b3dde58095c36b3c58c227',
}
MANIFEST_FIELDS = {
    'reverse_profile_order':True,
    'reverse_profile_lean_status':'FULL_PASS_1_SOURCE_4_ENDPOINTS',
    'reverse_profile_clauses':90720,
    'reverse_profile_new_variables':0,
    'reverse_profile_literals':524880,
    'reverse_profile_maximum_clause_length':12,
}
RECEIPT_FIELDS = {**MANIFEST_FIELDS, 'reverse_profile_order':ORDER}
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
    text=replace(text,'direct36_profile','direct36_reverse_profile',edits,'owned_underscored_paths',None)
    text=replace(text,'direct36-profile','direct36-reverse-profile',edits,'owned_hyphenated_paths',None)
    return text

def field_checks(variable, fields, indent):
    return ''.join(indent+variable+'['+repr(key)+'] == '+repr(value)+' and\n'
                   for key,value in fields.items())

def dict_fields(fields, indent):
    return ''.join(indent+repr(key)+': '+repr(value)+',\n' for key,value in fields.items())

def context(args):
    parent_raw=checked(PARENT/'manifest.json',PARENT_MANIFEST)
    parent=json.loads(parent_raw)
    need(len(parent['files'])==233 and canonical(parent['resources_proposed'])==canonical(RESOURCES),
         'Completed parent inventory or limits differ')
    old_gate=checked(WORK/'inactive_profile_constructor/derivative/preparation_result/preparation_pass.json',PARENT_PREPARATION)
    old_review=checked(WORK/'inactive_profile_constructor/derivative/review/full_packet_attempt_0001/source_review.json',PARENT_REVIEW)
    need(json.loads(old_gate)['manifest_sha256']==PARENT_MANIFEST and
         json.loads(old_review)['manifest_sha256']==PARENT_MANIFEST,'Parent metadata lineage differs')
    checked(HERE/'derive_source.py',SOURCE_GENERATOR)
    pin_raw=checked(args.proof_root/'reverse_profile_pin.json')
    pin=json.loads(pin_raw)
    need(pin.get('schema')=='p196-reverse-profile-proof-pin-v1' and
         pin.get('status')=='FULL_KERNEL_PASS' and pin.get('project')=='ProfileCollectorReverse' and
         type(pin.get('module_count')) is int and pin['module_count']==1 and
         type(pin.get('endpoint_count')) is int and pin['endpoint_count']==4 and
         pin['reports']['collector_reverse']['sha256']==PRIMARY,
         'Actual accepted Reverse1/4 pin required')
    entries=proof_entries(pin)
    need(len(entries)==PROOF_FILES,'Exact new proof payload count differs')
    for name,entry in entries.items():
        raw=checked(args.proof_root/'source'/name,entry['sha256'])
        need(len(raw)==entry['bytes'],'Proof payload byte count differs: '+name)
    readback_raw=checked(args.proof_readback)
    readback=json.loads(readback_raw)
    expected={'status':READBACK_STATUS,'pin_sha256':sha(pin_raw),'guard_sha256':pin['guard']['sha256'],
              'original_inputs_unchanged':True,'module_count':1,'endpoint_count':4,
              'source_file_count':PROOF_FILES,'copied_file_count':PROOF_FILES+2,
              'checker_calls':0,'compile_calls':0,'proof_replays':0,'solver_calls':0,'old_controls':0}
    for key,value in expected.items():
        need(key in readback and canonical(readback[key])==canonical(value),'Actual1/4 readback differs: '+key)
    identity=readback['identity']
    expected_identity={'status':IDENTITY_STATUS,'project':'ProfileCollectorReverse','modules':1,'endpoints':4,
                       'lean_replayed_here':False,'constructor_queries':0,'whole_repository_verification':False}
    for key,value in expected_identity.items():
        need(key in identity and canonical(identity[key])==canonical(value),'Actual1/4 identity differs: '+key)
    need(identity['primary_report_sha256']['collector_reverse']==PRIMARY and
         identity['source_sha256'][MODULE]==FORMAL_SOURCE and identity['object_sha256'][MODULE]==OBJECT,
         'Wrong accepted source/object/report identity')
    need(canonical(readback['source_files'])==canonical(
         {name:{k:v for k,v in entry.items() if k!='path'} for name,entry in entries.items()}),
         'Exact readback must cover every new proof source')
    need(type(readback['copied_files']) is dict and len(readback['copied_files'])==PROOF_FILES+2,
         'Complete original copied evidence required')
    controls_raw=checked(args.controls,CONTROLS)
    controls=json.loads(controls_raw)
    need(controls.get('status')=='PASS_NEW_REVERSE_PROFILE_COLLECTOR_CONTROLS' and
         controls.get('input_files_unchanged') is True and controls['adapter_sha256']==ADAPTER,
         'Actual sole new controls required')
    for key in ('old_controls_repeated','old_census_calls','solver_calls','native_queries','Lean_calls',
                'checker_calls','old_encoding_blocks_executed'):
        need(type(controls.get(key)) is int and controls[key]==0,'Unexpected controls scope: '+key)
    need(controls['acceptance']['sha256']==PRIMARY and controls['acceptance']['source_sha256']==FORMAL_SOURCE and
         controls['acceptance']['object_sha256']==OBJECT,'Controls acceptance differs')
    need([x['states'] for x in controls['sizes']]==[20,21,23,36],'Actual four size controls required')
    record=controls['sizes'][-1]['record']
    for key,value in {'states':36,'order':ORDER,'clauses':90720,'literals':524880,'new_variables':0,
                      'maximum_clause_length':12,'singleton_keys_allocated':0,'parent_clauses_reemitted':0,
                      'original_constraints_replaced':False}.items():
        need(canonical(record.get(key))==canonical(value),'Actual reverse record differs: '+key)
    source_delta_raw=checked(args.source_derivation)
    source_delta=json.loads(source_delta_raw)
    need(source_delta['schema']=='p196-direct36-reverse-profile-exact-source-delta-v1' and
         source_delta['states']==source_delta['predecessor_states']==36 and
         source_delta['source_groups']==44 and source_delta['inverse_recovery']=='EXACT' and
         source_delta['proof_pin_sha256']==sha(pin_raw) and source_delta['proof_guard_sha256']==pin['guard']['sha256'] and
         source_delta['proof_readback_sha256']==sha(readback_raw) and source_delta['controls_sha256']==sha(controls_raw) and
         source_delta['native_queries']==source_delta['solver_calls']==source_delta['Lean_calls']==0 and
         source_delta['controls_repeated'] is False and len(source_delta['files'])==6,
         'Exact six-file derivative required')
    output=args.source_derivation.parent
    new={entry['path']:entry for entry in source_delta['files']}
    need(len(new)==6,'Duplicate new source path')
    for name,entry in new.items():
        raw=checked(output/'source'/name,entry['sha256'])
        need(len(raw)==entry['bytes'],'Derived source byte count differs: '+name)
    replaced={'dfa196_search/'+name for name in ['direct36_profile_binding.json','prefix_exclusion_direct36_profile.py',
              'direct36_profile_records.py','run_actual196_direct36_profile.py']}
    for name in set(new)&set(entries):
        need(canonical(new[name])==canonical(entries[name]),'Derived guard and proof entry disagree: '+name)
    complete={x['path']:x for x in parent['files'] if x['path'] not in replaced}
    for name,entry in {**entries,**new}.items():
        need(name not in complete or canonical(complete[name])==canonical(entry),'Inherited source replacement: '+name)
        complete[name]=entry
    need(len(complete)==SOURCE_FILES,'Exact263 source/evidence entries required')
    return {'parent_manifest_raw':parent_raw,'parent_preparation_raw':old_gate,'parent_review_raw':old_review,
        'pin_raw':pin_raw,'pin':pin,'readback_raw':readback_raw,'readback':readback,'controls_raw':controls_raw,
        'controls':controls,'source_delta_raw':source_delta_raw,'source_delta':source_delta,'source_files':complete,
        'reverse_files':entries,'guard_sha':pin['guard']['sha256'],'pin_sha':sha(pin_raw),
        'pin_canonical_sha':sha(canonical(pin).encode()),'identity_sha':sha(canonical(identity).encode()),
        'readback_sha':sha(readback_raw),'controls_sha':sha(controls_raw),'source_delta_sha':sha(source_delta_raw),'output':output}

def reverse_constants(c):
    constants={'REVERSE_ORDER':ORDER,'REVERSE_GUARD':c['guard_sha'],'REVERSE_ADAPTER':ADAPTER,
        'REVERSE_PIN':c['pin_sha'],'REVERSE_PIN_CANONICAL_SHA':c['pin_canonical_sha'],
        'REVERSE_IDENTITY_SHA':c['identity_sha'],'REVERSE_IDENTITY_STATUS':IDENTITY_STATUS,
        'REVERSE_READBACK':c['readback_sha'],'REVERSE_READBACK_STATUS':READBACK_STATUS,
        'REVERSE_CONTROLS':c['controls_sha'],'REVERSE_FILES':PROOF_FILES,'COMBINED_PROOF_FILES':COMBINED_PROOF_FILES}
    return '\n'+''.join(name+' = '+repr(value)+'\n' for name,value in constants.items())+'\n'

def derive_prepare(original,c):
    edits=[]
    text=source_names(original,edits)
    changes=[
        ('Prepare distinct36 profile support with inherited9/62,4/16,4/10,2/19 and separate1/9.',
         'Prepare distinct36 reverse collectors with five inherited proof groups and separate1/4.','scope_docstring'),
        ("PARENT_MANIFEST='db1bb8f3bfa7faf3b9ad4b92368545bc3cef4b85e331d761b419231909abfc11'",
         'PARENT_MANIFEST='+repr(PARENT_MANIFEST),'completed_parent_manifest'),
        ("PARENT_PREPARATION='3329e8972d84bc2b79c24ed3e0b3d80aecd347870b8140d6adac32e6fd778616'",
         'PARENT_PREPARATION='+repr(PARENT_PREPARATION),'completed_parent_preparation'),
        ("PARENT_REVIEW='e2f51470f2d95af12f1837de0a683db9e259c7e0aceb4d659ddea449de5c9b19'",
         'PARENT_REVIEW='+repr(PARENT_REVIEW),'completed_parent_review'),
        ("PREDECESSOR_READBACK='8987f613a15089619b3bd006bed3f747acaf8aca922b7af5c1ea7e506f9a9d13'",
         'PREDECESSOR_READBACK='+repr(PREDECESSOR),'completed_parent_terminal'),
        ('SOURCE_FILES = 233','SOURCE_FILES = 263','complete_source_count'),
        ('parent=package.parent/"actual196_direct36_tail_41ada"',
         'parent=package.parent/"actual196_direct36_profile_41ada"','completed_parent_package'),
        ('old_gate["status"]=="PASS_DIRECT36_TAIL_RUNTIME_PREPARATION"',
         'old_gate["status"]=="PASS_DIRECT36_PROFILE_RUNTIME_PREPARATION"','actual_parent_preparation_status'),
        ('old_review["status"]=="PASS_DIRECT36_TAIL_CONSTRUCTION_SOURCE_REVIEW"',
         'old_review["status"]=="PASS_DIRECT36_PROFILE_CONSTRUCTION_SOURCE_REVIEW"','actual_parent_review_status'),
        ('prior["run_id"]==51707123790','prior["run_id"]==51716457918','original_predecessor_run'),
        ('prior["source_commit"]=="8057a81802cc002d5c627beafe649dc5a03e1ad1"',
         'prior["source_commit"]=="743d8932ba21192f39e7b144edfb29d93678dea9"','original_predecessor_source'),
        ('"23c933e4786a0d2769b66ed7563d390ab33d66eae7bb82eb2727b46ee92cbf9f"',
         '"c1e753d7d17058065bd802906110f6e0f220d2d2749a82a7b12700bd167c412c"','original_predecessor_query'),
        ('("prefix_exclusion_direct36_reverse_profile.py","prefix_exclusion_direct36_tail.py")',
         '("prefix_exclusion_direct36_reverse_profile.py","prefix_exclusion_direct36_profile.py")','prefix_inverse_parent'),
        ('("direct36_reverse_profile_records.py","direct36_tail_records.py")',
         '("direct36_reverse_profile_records.py","direct36_profile_records.py")','records_inverse_parent'),
        ('("run_actual196_direct36_reverse_profile.py","run_actual196_direct36_tail.py")',
         '("run_actual196_direct36_reverse_profile.py","run_actual196_direct36_profile.py")','driver_inverse_parent'),
        ('expected=json.loads(old["dfa196_search/direct36_tail_binding.json"])',
         'expected=json.loads(old["dfa196_search/direct36_profile_binding.json"])','binding_inverse_parent'),
        ('    expected.update(inactive_profile_order=PROFILE_ORDER,\n'
         '                    inactive_collector_order=COLLECTOR_ORDER,\n'
         '                    inactive_profile_gate=binding["inactive_profile_gate"],\n'
         '                    predecessor_construction=binding["predecessor_construction"])\n',
         '    expected.update(reverse_profile_order=REVERSE_ORDER,\n'
         '                    reverse_profile_gate=binding["reverse_profile_gate"],\n'
         '                    predecessor_construction=binding["predecessor_construction"])\n','only_new_binding_fields'),
        ('predecessor["run"]==51707123790','predecessor["run"]==51716457918','binding_predecessor_run'),
        ("predecessor[\"result_commit\"]=='3dd4a8417e0f67db6f0c6c90a40593ef774f683a'",
         'predecessor["result_commit"]=='+repr(PREDECESSOR_COMMIT),'binding_predecessor_result'),
        ('        ("prefix_exclusion_direct36_tail.py","direct36_tail_records.py",\n'
         '         "run_actual196_direct36_tail.py","direct36_tail_binding.json")}\n',
         '        ("prefix_exclusion_direct36_profile.py","direct36_profile_records.py",\n'
         '         "run_actual196_direct36_profile.py","direct36_profile_binding.json")}\n','replace_only_parent_owned_four'),
        ('need(len(changed)==7 and len({row["path"] for row in changed})==7,"Wrong seven-source delta")',
         'need(len(changed)==6 and len({row["path"] for row in changed})==6,"Wrong six-source delta")','exact_six_source_delta'),
        ('"Declared36-profile source differs"','"Declared36-reverse-profile source differs"','source_diagnostic'),
        ('package.parent/"actual196_direct36_tail_41ada"/"preparation_pass.json"',
         'package.parent/"actual196_direct36_profile_41ada"/"preparation_pass.json"','materialization_parent'),
        ('need(len(groups)==40 and','need(len(groups)==44 and','forty_four_source_groups'),
        ('"status":"PASS_DIRECT36_PROFILE_RUNTIME_PREPARATION",',
         '"status":"PASS_DIRECT36_REVERSE_PROFILE_RUNTIME_PREPARATION",','new_preparation_status'),
    ]
    for before,after,label in changes:text=replace(text,before,after,edits,label)
    marker='def sha(raw):return hashlib.sha256(raw).hexdigest()\n'
    text=replace(text,marker,reverse_constants(c)+marker,edits,'actual_new_proof_constants')
    marker='         manifest["cutoff_fixed_in_advance"] is False,\n'
    text=replace(text,marker,field_checks('manifest',MANIFEST_FIELDS,'         ')+
        '         manifest["reverse_profile_proof_pin_sha256"]==REVERSE_PIN and\n'
        '         manifest["reverse_profile_proof_readback_sha256"]==REVERSE_READBACK and\n'
        '         manifest["reverse_profile_controls_sha256"]==REVERSE_CONTROLS and\n'+marker,edits,'new_manifest_fields')
    marker='         "inactive_profile_gate.py","inactive_profile_adapter.py","inactive_collector_adapter.py")}\n'
    text=replace(text,marker,
        '         "inactive_profile_gate.py","inactive_profile_adapter.py","inactive_collector_adapter.py",\n'
        '         "reverse_profile_gate.py","reverse_profile_collector_adapter.py")}\n',edits,'new_required_guard_adapter')
    marker='         sha(json.dumps(binding["inactive_profile_gate"],sort_keys=True,separators=(",",":"),allow_nan=False).encode())==PROFILE_PIN_CANONICAL_SHA,\n'
    text=replace(text,marker,marker.replace(',\n',' and\n')+
        '         binding["reverse_profile_gate"]["schema"]=="p196-reverse-profile-proof-pin-v1" and\n'
        '         binding["reverse_profile_gate"]["status"]=="FULL_KERNEL_PASS" and\n'
        '         type(binding["reverse_profile_gate"]["module_count"]) is int and\n'
        '         binding["reverse_profile_gate"]["module_count"]==1 and\n'
        '         type(binding["reverse_profile_gate"]["endpoint_count"]) is int and\n'
        '         binding["reverse_profile_gate"]["endpoint_count"]==4 and\n'
        '         sha(json.dumps(binding["reverse_profile_gate"],sort_keys=True,separators=(",",":"),allow_nan=False).encode())==REVERSE_PIN_CANONICAL_SHA,\n',
        edits,'separate_exact_reverse_pin')
    marker='    changed=derivation["files"]\n'
    text=replace(text,marker,
        '    collect(binding["reverse_profile_gate"])\n'
        '    need(len(pins)==COMBINED_PROOF_FILES,"Incomplete inherited and separate1/4 proof payload")\n'
        '    for name,row in pins.items():\n'
        '        need(name in new and len(new[name])==row["bytes"] and sha(new[name])==row["sha256"],\n'
        '             "Bound complete reverse proof payload differs: "+name)\n'+marker,edits,'complete211_proof_payloads')
    marker='    return manifest,manifest_raw,old,new\n'
    text=replace(text,marker,
        '    need(sha(new["dfa196_search/reverse_profile_gate.py"])==REVERSE_GUARD and\n'
        '         sha(new["dfa196_search/reverse_profile_collector_adapter.py"])==REVERSE_ADAPTER,\n'
        '         "Reviewed reverse guard/adapter changed")\n'
        '    reverse_controls=json.loads(bound(package/"reverse_profile_controls/result.json",REVERSE_CONTROLS))\n'
        '    need(reverse_controls["status"]=="PASS_NEW_REVERSE_PROFILE_COLLECTOR_CONTROLS" and\n'
        '         reverse_controls["input_files_unchanged"] is True and\n'
        '         reverse_controls["adapter_sha256"]==REVERSE_ADAPTER and\n'
        '         all(type(reverse_controls[k]) is int and reverse_controls[k]==0 for k in\n'
        '             ("old_controls_repeated","old_census_calls","solver_calls","native_queries",\n'
        '              "Lean_calls","checker_calls","old_encoding_blocks_executed")),\n'
        '         "Actual sole new reverse controls differ")\n'
        '    expected_reverse='+repr(c['controls']['sizes'][-1])+'\n'
        '    selected_reverse=[x for x in reverse_controls["sizes"] if type(x["states"]) is int and x["states"]==36]\n'
        '    need(len(selected_reverse)==1 and same_json(selected_reverse[0],expected_reverse),\n'
        '         "Actual complete reverse-control record differs")\n'+marker,edits,'new_control_bytes_only')
    marker='    profile=groups["inactive_profile_lean_gate"]\n'
    text=replace(text,marker,marker+'    reverse=groups["reverse_profile_lean_gate"]\n',edits,'new_source_summary')
    marker='         sha(json.dumps(profile,sort_keys=True,separators=(",",":"),allow_nan=False).encode())==PROFILE_IDENTITY_SHA,\n'
    text=replace(text,marker,marker.replace(',\n',' and\n')+
        '         same_json(profile,old_gate["inactive_profile_gate"]) and\n'
        '         type(reverse["modules"]) is int and reverse["modules"]==1 and\n'
        '         type(reverse["endpoints"]) is int and reverse["endpoints"]==4 and\n'
        '         reverse["status"]==REVERSE_IDENTITY_STATUS and\n'
        '         reverse["lean_replayed_here"] is False and reverse["whole_repository_verification"] is False and\n'
        '         type(reverse["constructor_queries"]) is int and reverse["constructor_queries"]==0 and\n'
        '         sha(json.dumps(reverse,sort_keys=True,separators=(",",":"),allow_nan=False).encode())==REVERSE_IDENTITY_SHA,\n',
        edits,'old_profile_preserved_new_identity_exact')
    marker='      "cutoff_fixed_in_advance":False,\n'
    text=replace(text,marker,'      "reverse_profile_gate":reverse,\n'+dict_fields(RECEIPT_FIELDS,'      ')+
        '      "reverse_profile_controls_sha256":REVERSE_CONTROLS,\n'+marker,edits,'new_preparation_receipt_fields')
    inverse(original,text,edits)
    ast.parse(text,filename='prepare.py')
    return text,edits

def derive_launch(original,c):
    edits=[]
    text=source_names(original,edits)
    changes=[
        ('"""Launch one distinct36-profile query after all five exact proof/preparation groups."""',
         '"""Launch one distinct36-reverse-profile query after all six exact proof/preparation groups."""','scope_docstring'),
        ('SOURCE_FILES = 233','SOURCE_FILES = 263','complete_source_count'),
        ('p196-reviewed-inactive-profile-direct36-dispatch-v1','p196-reviewed-reverse-profile-direct36-dispatch-v1','dispatch_schema'),
        ('"PASS_DIRECT36_PROFILE_RUNTIME_PREPARATION"','"PASS_DIRECT36_REVERSE_PROFILE_RUNTIME_PREPARATION"','preparation_status'),
        ('"PASS_DIRECT36_PROFILE_CONSTRUCTION_SOURCE_REVIEW"','"PASS_DIRECT36_REVERSE_PROFILE_CONSTRUCTION_SOURCE_REVIEW"','source_review_status'),
        ('gate["source_groups"] == 40','gate["source_groups"] == 44','complete_source_groups'),
        ('LAUNCHING_ONE_REVIEWED36_INACTIVE_PROFILE_QUERY','LAUNCHING_ONE_REVIEWED36_REVERSE_PROFILE_QUERY','launch_status'),
    ]
    for before,after,label in changes:text=replace(text,before,after,edits,label)
    marker='def sha(raw):\n'
    text=replace(text,marker,reverse_constants(c)+marker,edits,'actual_reverse_constants')
    marker='         manifest["cutoff_fixed_in_advance"] is False,\n'
    text=replace(text,marker,field_checks('manifest',MANIFEST_FIELDS,'         ')+
        '         manifest["reverse_profile_proof_pin_sha256"] == REVERSE_PIN and\n'
        '         manifest["reverse_profile_proof_readback_sha256"] == REVERSE_READBACK and\n'
        '         manifest["reverse_profile_controls_sha256"] == REVERSE_CONTROLS and\n'+marker,edits,'new_manifest_checks')
    marker='         gate["cutoff_fixed_in_advance"] is False,\n'
    text=replace(text,marker,field_checks('gate',RECEIPT_FIELDS,'         ')+
        '         type(gate["reverse_profile_gate"]["modules"]) is int and gate["reverse_profile_gate"]["modules"] == 1 and\n'
        '         type(gate["reverse_profile_gate"]["endpoints"]) is int and gate["reverse_profile_gate"]["endpoints"] == 4 and\n'
        '         sha(json.dumps(gate["reverse_profile_gate"],sort_keys=True,separators=(",",":"),allow_nan=False).encode()) == REVERSE_IDENTITY_SHA and\n'
        '         gate["reverse_profile_controls_sha256"] == REVERSE_CONTROLS and\n'+marker,edits,'actual_preparation_reverse_identity')
    marker='         materialization["p196_native_queries"] == materialization["solver_calls"] == 0,\n'
    text=replace(text,marker,
        '         same_json(materialization["reverse_profile_gate"], gate["reverse_profile_gate"]) and\n'
        '         materialization["reverse_profile_order"] == gate["reverse_profile_order"] and\n'
        '         materialization["reverse_profile_controls_sha256"] == gate["reverse_profile_controls_sha256"] and\n'+marker,edits,'new_materialization_identity_equality')
    marker='        "dispatch_sha256": sha(dispatch_raw), "command": command, "resources": resources,\n'
    text=replace(text,marker,
        '        "reverse_profile_gate": materialization["reverse_profile_gate"],\n'
        '        "reverse_profile_order": materialization["reverse_profile_order"],\n'
        '        "reverse_profile_controls_sha256": materialization["reverse_profile_controls_sha256"],\n'+marker,edits,'launch_receipt_new_proof')
    inverse(original,text,edits)
    ast.parse(text,filename='launch.py')
    return text,edits

def derive_intake(original,c):
    edits=[]
    text=source_names(original,edits)
    changes=[
        ('First36-profile','First36-reverse-profile','scope_prose',None),
        ('p196-inactive-profile-direct36-v1','p196-reverse-profile-direct36-v1','manifest_schema',1),
        ("PARENT_PREPARATION = '3329e8972d84bc2b79c24ed3e0b3d80aecd347870b8140d6adac32e6fd778616'",
         'PARENT_PREPARATION = '+repr(PARENT_PREPARATION),'actual_parent_preparation',1),
        ('PASS_DIRECT36_PROFILE_RUNTIME_PREPARATION','PASS_DIRECT36_REVERSE_PROFILE_RUNTIME_PREPARATION','preparation_status',1),
        ('PASS_ORIGINAL_DIRECT36_PROFILE_PREPARATION_ARTIFACT_READBACK',
         'PASS_ORIGINAL_DIRECT36_REVERSE_PROFILE_PREPARATION_ARTIFACT_READBACK','intake_status',1),
        ('"source_groups": 40','"source_groups": 44','complete_source_groups',1),
        ('SOURCE_FILES = 233','SOURCE_FILES = 263','source_file_count',1),
        ('Exactly233 frozen source/evidence','Exactly263 frozen source/evidence','source_count_diagnostic',1),
        ('all233 exact ordered file entries','all263 exact ordered file entries','receipt_count_diagnostic',1),
        ('inactive_raw, profile_raw)','inactive_raw, profile_raw, reverse_raw)','readback_parameter_and_call',2),
        ('inactive, profile, binding','inactive, profile, reverse, binding','reverse_receipt_parameter_return_and_calls',None),
    ]
    for before,after,label,count in changes:text=replace(text,before,after,edits,label,count)
    marker='def need(ok, message):\n'
    text=replace(text,marker,reverse_constants(c)+marker,edits,'exact_reverse_intake_constants')
    marker='    }, "Frozen First36-reverse-profile package")\n'
    text=replace(text,marker,dict_fields(MANIFEST_FIELDS,'        ')+
        '        "reverse_profile_proof_pin_sha256": REVERSE_PIN,\n'
        '        "reverse_profile_proof_readback_sha256": REVERSE_READBACK,\n'
        '        "reverse_profile_controls_sha256": REVERSE_CONTROLS,\n'+marker,edits,'manifest_reverse_scope')
    marker='    need(digest(proof_raw) == PROOF_READBACK, "Actual accepted proof readback differs")\n'
    text=replace(text,marker,
        '    need(bindings["dfa196_search/reverse_profile_gate.py"]["sha256"] == REVERSE_GUARD and\n'
        '         bindings["dfa196_search/reverse_profile_collector_adapter.py"]["sha256"] == REVERSE_ADAPTER,\n'
        '         "Reviewed reverse guard or adapter differs")\n'
        '    need(digest(package_file(package, "reverse_profile_pin.json")) == REVERSE_PIN and\n'
        '         digest(package_file(package, "reverse_profile_controls/result.json")) == REVERSE_CONTROLS,\n'
        '         "Original reverse pin or sole controls bytes differ")\n'+marker,edits,'new_guard_adapter_pin_controls')
    marker='    binding = strict_json(package_file(package, "source/dfa196_search/direct36_reverse_profile_binding.json"))\n'
    text=replace(text,marker,
        '    need(digest(reverse_raw) == REVERSE_READBACK, "Actual separate1/4 readback differs")\n'
        '    reverse = strict_json(reverse_raw)\n'
        '    compare_fields(reverse, {"status": REVERSE_READBACK_STATUS,\n'
        '        "pin_sha256": REVERSE_PIN, "guard_sha256": REVERSE_GUARD,\n'
        '        "module_count": 1, "endpoint_count": 4, "source_file_count": REVERSE_FILES,\n'
        '        "copied_file_count": REVERSE_FILES+2, "original_inputs_unchanged": True,\n'
        '        "checker_calls": 0, "compile_calls": 0, "proof_replays": 0,\n'
        '        "solver_calls": 0, "old_controls": 0}, "Actual separate1/4 evidence")\n'
        '    need(digest(json.dumps(reverse["identity"],sort_keys=True,separators=(",",":"),allow_nan=False).encode()) == REVERSE_IDENTITY_SHA,\n'
        '         "Actual reverse-collector identity differs")\n'
        '    reverse_files = reverse.get("source_files")\n'
        '    need(isinstance(reverse_files,dict) and len(reverse_files) == REVERSE_FILES,\n'
        '         "Incomplete1/4 original proof payload")\n'
        '    for name,entry in reverse_files.items():\n'
        '        need(same_json(bindings.get(name), {"path": name, **entry}), "Reverse proof file differs")\n'+marker,edits,'reverse_readback_complete29_files')
    marker='    return manifest_raw, manifest, prepare_sha, proof, anchored, reachable, inactive, profile, reverse, binding\n'
    text=replace(text,marker,
        '    need(binding.get("reverse_profile_order") == REVERSE_ORDER and\n'
        '         digest(json.dumps(binding.get("reverse_profile_gate"),sort_keys=True,separators=(",",":"),allow_nan=False).encode()) == REVERSE_PIN_CANONICAL_SHA,\n'
        '         "Actual reverse-collector binding differs")\n'+marker,edits,'complete_binding_return')
    marker='    }, "Original First36-reverse-profile preparation receipt")\n'
    text=replace(text,marker,dict_fields(RECEIPT_FIELDS,'        ')+
        '        "reverse_profile_controls_sha256": REVERSE_CONTROLS,\n'+marker,edits,'actual_preparation_reverse_fields')
    marker='    base = strict_json(payloads["materialization_receipt.json"][1])\n'
    text=replace(text,marker,
        '    need(same_json(preparation.get("reverse_profile_gate"), reverse["identity"]),\n'
        '         "Preparation does not contain the exact separate1/4 proof identity")\n'+marker,edits,'actual_reverse_identity_equality')
    marker='    parser.add_argument("--profile-proof-readback", required=True, type=Path)\n'
    text=replace(text,marker,marker+'    parser.add_argument("--reverse-proof-readback", required=True, type=Path)\n',edits,'explicit_reverse_readback_cli')
    marker='    profile_raw = bounded_file(args.profile_proof_readback)\n'
    text=replace(text,marker,marker+'    reverse_raw = bounded_file(args.reverse_proof_readback)\n',edits,'load_actual_reverse_readback')
    marker='        "inactive_profile_controls_sha256": PROFILE_CONTROLS,\n'
    new_marker='        "members": member_records, "solver_calls": 0, "native_queries": 0,\n'
    text=replace(text,new_marker,
        '        "reverse_profile_proof_readback_sha256": digest(reverse_raw),\n'
        '        "reverse_profile_gate": reverse["identity"],\n'
        '        "reverse_profile_order": REVERSE_ORDER,\n'
        '        "reverse_profile_controls_sha256": REVERSE_CONTROLS,\n'+new_marker,edits,'intake_result_reverse_evidence')
    marker='    write_new(args.output / "profile_proof_readback.json", profile_raw)\n'
    text=replace(text,marker,marker+'    write_new(args.output / "reverse_proof_readback.json", reverse_raw)\n',edits,'preserve_actual_reverse_readback')
    inverse(original,text,edits)
    ast.parse(text,filename='intake_preparation.py')
    return text,edits

def derive_workflow(original,kind):
    edits=[]
    text=source_names(original,edits)
    marker='            reproduction/actual196_direct36_reverse_profile_41ada\n'
    text=replace(text,marker,'            reproduction/actual196_direct36_profile_41ada\n'+marker,
                 edits,'retain_completed_parent_checkout')
    if kind=='prepare':
        text=replace(text,
            'Validate inherited9/62,4/16,4/10,2/19 and separate profile-support1/9 with exact inputs',
            'Validate inherited9/62,4/16,4/10,2/19,1/9 and separate reverse-collector1/4 with exact inputs',
            edits,'preparation_step_scope')
    else:
        text=replace(text,'Launch one distinct36-profile query with accepted simultaneous profile support',
            'Launch one distinct36-reverse-profile query with accepted canonical reverse collectors',edits,'launch_step_scope')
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
    need(not (output/'operations_derivation.json').exists(),'Preserve the completed operations derivative')
    original={name:checked(PARENT/name,digest).decode() for name,digest in PINS.items()}
    files,changes={},{}
    for name,fn in [('prepare.py',derive_prepare),('launch.py',derive_launch),('intake_preparation.py',derive_intake)]:
        text,edits=fn(original[name],c)
        files[name]=text.encode()
        changes[name]={'parent_path':name,'parent_sha256':PINS[name],
                      'child_sha256':sha(text.encode()),'edits':edits,'inverse':'EXACT'}
    for kind in ('prepare','construct'):
        before_name='workflow_drafts/research-41ada-direct36-profile-'+kind+'.yml'
        after_name='workflow_drafts/research-41ada-direct36-reverse-profile-'+kind+'.yml'
        text,edits=derive_workflow(original[before_name],kind)
        files[after_name]=text.encode()
        changes[after_name]={'parent_path':before_name,'parent_sha256':PINS[before_name],
                            'child_sha256':sha(text.encode()),'edits':edits,'inverse':'EXACT'}
    manifest_fields={'schema':'p196-reverse-profile-direct36-v1',**MANIFEST_FIELDS,
        'parent_source_commit':'743d8932ba21192f39e7b144edfb29d93678dea9',
        'structural_predecessor_result_commit':PREDECESSOR_COMMIT,'predecessor_readback_sha256':PREDECESSOR,
        'reverse_profile_proof_pin_sha256':c['pin_sha'],'reverse_profile_proof_readback_sha256':c['readback_sha'],
        'reverse_profile_controls_sha256':c['controls_sha'],'prepare_source_sha256':sha(files['prepare.py']),
        'source_derivation_sha256':c['source_delta_sha']}
    contract={'schema':'p196-direct36-reverse-profile-operations-contract-v1',
        'status':'INERT_SOURCE_READY_FOR_INDEPENDENT_REVIEW',
        'branch':'research/41ada-actual196-direct36-reverse-profile',
        'prefix':'reproduction/actual196_direct36_reverse_profile_41ada','manifest_updates':manifest_fields,
        'source_files':SOURCE_FILES,'source_groups':44,'combined_proof_bindings':COMBINED_PROOF_FILES,
        'new_proof_files':PROOF_FILES,'separate_proof_groups':[[9,62],[4,16],[4,10],[2,19],[1,9],[1,4]],
        'resources':RESOURCES,'package_inputs':{'reverse_profile_pin.json':c['pin_sha'],
          'reverse_profile_proof_readback.json':c['readback_sha'],'reverse_profile_controls/result.json':c['controls_sha'],
          'predecessor_readback.json':PREDECESSOR},
        'preparation_status':'PASS_DIRECT36_REVERSE_PROFILE_RUNTIME_PREPARATION',
        'source_review_status':'PASS_DIRECT36_REVERSE_PROFILE_CONSTRUCTION_SOURCE_REVIEW',
        'dispatch_schema':'p196-reviewed-reverse-profile-direct36-dispatch-v1',
        'intake_status':'PASS_ORIGINAL_DIRECT36_REVERSE_PROFILE_PREPARATION_ARTIFACT_READBACK',
        'intake_additional_argument':'--reverse-proof-readback','launch_and_native_query_executed':False,
        'old_controls_repeated':False,'proof_calls':0,'P196':'UNRESOLVED'}
    derivation={'schema':'p196-direct36-reverse-profile-exact-operations-delta-v1',
        'status':'SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW','generator_sha256':sha(Path(__file__).read_bytes()),
        'source_generator_sha256':SOURCE_GENERATOR,'parent_manifest_sha256':PARENT_MANIFEST,
        'parent_preparation_sha256':PARENT_PREPARATION,'parent_source_review_sha256':PARENT_REVIEW,
        'predecessor_readback_sha256':PREDECESSOR,'source_derivation_sha256':c['source_delta_sha'],
        'reverse_pin_sha256':c['pin_sha'],'reverse_guard_sha256':c['guard_sha'],
        'reverse_readback_sha256':c['readback_sha'],'reverse_identity_sha256':c['identity_sha'],
        'new_controls_sha256':c['controls_sha'],'states':36,'source_groups':44,'source_files':SOURCE_FILES,
        'combined_proof_bindings':COMBINED_PROOF_FILES,'deltas':changes,'inverse_recovery':'EXACT',
        'source_imports':0,'wrapper_executions':0,'proof_guard_calls':0,'adapter_calls':0,'controls_repeated':False,
        'Lean_calls':0,'checker_calls':0,'solver_calls':0,'native_queries':0,
        'files':[row(name,raw) for name,raw in sorted(files.items())],'operations_contract_sha256':sha(enc(contract))}
    files['operations_contract.json']=enc(contract)
    files['operations_derivation.json']=enc(derivation)
    history={}
    for name,text in original.items():history['original36_profile/'+name]=text.encode()
    for name,data in files.copy().items():
        if name in changes:
            before_name=changes[name]['parent_path']
            history['diffs/'+name+'.diff']=''.join(difflib.unified_diff(original[before_name].splitlines(True),
                data.decode().splitlines(True),fromfile='completed36_profile/'+before_name,
                tofile='distinct36_reverse_profile/'+name)).encode()
    for name,raw in [('parent_manifest.json',c['parent_manifest_raw']),('parent_preparation_pass.json',c['parent_preparation_raw']),
        ('parent_source_review.json',c['parent_review_raw']),('actual_reverse_pin.json',c['pin_raw']),
        ('actual_reverse_readback.json',c['readback_raw']),('actual_new_controls.json',c['controls_raw'])]:
        history['inputs/'+name]=raw
    destinations={**{output/name:raw for name,raw in files.items()},
                  **{HERE/'operations_history'/name:raw for name,raw in history.items()}}
    for path,raw in destinations.items():
        need(not path.is_symlink() and (not path.exists() or path.is_file() and path.read_bytes()==raw),
             'Frozen destination collision: '+str(path))
    for path,raw in destinations.items():write_frozen(path,raw)
    print(json.dumps({'status':derivation['status'],'operations':5,'source_files':SOURCE_FILES,'source_groups':44,
        'operations_derivation_sha256':sha(enc(derivation)),'operations_contract_sha256':sha(enc(contract)),
        'files':derivation['files'],'wrapper_executions':0,'proof_calls':0,'controls_repeated':False,'native_queries':0}))

if __name__=='__main__':
    main()
