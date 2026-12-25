#!/usr/bin/env python3
"""Inactive remaining C4 consumers exact2/3 with accepted89; native stage/cleanup unchanged."""
import argparse
from io import BytesIO
import zipfile
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import sys
import time
sys.dont_write_bytecode = True
CONTROL_DIR = Path(__file__).resolve().parent
for control_name, control_sha in (
    ("original_gate.py", "74e1e8bd962819ef1c4dc9e556765dba5c01b45d3e6429c2fb03e50870300bee"),
    ("intake.py", "22d0a5d09af330409a0a5c151e2a32f2105a6a2decf98dbb52e4d76f87e075c9"),
):
    control_path = CONTROL_DIR / control_name
    if control_path.is_symlink() or hashlib.sha256(control_path.read_bytes()).hexdigest() != control_sha:
        raise ValueError("Original reviewed control changed before import: " + control_name)
sys.path.insert(0, str(CONTROL_DIR))
import original_gate as original
io = original.io
need, read, sha, load, save = io.need, io.read, io.sha, io.load, io.save
utc, defer_interrupts = original.utc, original.defer_interrupts
environment, audit = original.environment, original.audit
AS_LIMIT, MODULE_BUDGET = original.AS_LIMIT, original.MODULE_BUDGET
PREPARATION_TASK = "p196-r57-c4-existing-four-consumer-input-and-control-preparation-r85"
NATIVE_TASK = "p196-r57-c4-existing-four-consumer-native-verification-r85"
HISTORICAL_TASKS = {PREPARATION_TASK, "p196-r57-wide-b-middle-four-core-verification-r85", "p196-r57-wide-b-middle-four-repaired-core-verification-r85"}
ALLOCATION_SHA = "25f6857627f2f4a3b42d1033988f005ce62133cd7c2d89b1a852151116405683"
MAP_SHA = "1d92276d578987303eb4a66fca66793c706df112c6301f8b5312ed96e6a0a62b"
HANDOFF_SHA = '26fb974ff44d59ea51be51a41c087e014627dafd8712609acd6982f49ea629d1'
PHYSICAL_MODULE = 'P196.X07WideBMiddleFourActual'
PHYSICAL_HANDOFF_SHA = '564323879a4e124bdfcd196a9d27ee92346e0cbbd5046d8be992243eede13b05'
PHYSICAL_REVIEW_SHA = 'defec368d2be0449b260c934e5ad66d0647781459aa47a35541be9d60510fbce'
RECOVERED_TASK = 'p196-r88-empty-marker-one-joint-and-actual-native-2-2'
VALUE_MODULE = 'P196Research70.BWideCFourResidue'
VALUE_HANDOFF_SHA = 'a37d3bfd1aae65493b3938b5657109b2f89dfe61f84d8a8c8c45ced62b69b3bc'
VALUE_REVIEW_SHA = 'c6b3fe586a3357704ffd986c997113b83ee9083bd31299730dcfba434e7d6a59'
PRIORITY_ORDER_EVENT = 6462
PRIORITY_ORDER_SHA = 'cc728119deb2732a38f2909396f1e26266f8e0c7e7263349e40eaa76dffb1a0b'
CURRENT_SCOPE_EVENT = 6466
CURRENT_SCOPE_SHA = 'ed63d92f6133894b16caa8648dcfb7043a7260df9b6ca5d3ecf121b8f7bc121e'
R88_NATIVE_EVIDENCE = {'schema': 'manager85-c4-priority-r88-native-evidence-v1', 'attempt_label': 'r88joint2_retry_20261225T040013Z', 'start_event': 6533, 'grant_event': 6531, 'outer_session': 16338, 'terminal_release_event': 6554, 'terminal_state': 'FAILED', 'new_accepted_endpoints': 0, 'files': {'result': {'path': 'priority_r88/actual-result.json', 'bytes': 3423, 'sha256': 'b55d41af40cca7e42319e6fde3109ff51c862c0b529bfaf065e4c8af8b431bf5', 'original_path': '/workspace/scratch/efe76f9f3d86/manager85/recovered88_task/prepared_packet/attempts/r88joint2_retry_20261225T040013Z/evidence/actual-result.json'}, 'stage': {'path': 'priority_r88/01-physical-one-compile.json', 'bytes': 3266, 'sha256': '180d3f208a8a45d0b8342e60f9da5f46e15bd4f4d0b73fe6383c67c02c2647ab', 'original_path': '/workspace/scratch/efe76f9f3d86/manager85/recovered88_task/prepared_packet/attempts/r88joint2_retry_20261225T040013Z/evidence/01-physical-one-compile.json'}, 'outer': {'path': 'priority_r88/outer_terminal.json', 'bytes': 3478, 'sha256': 'bbb40444a60eed06802f5adac06a3b69f3364c65cb08e2dcac27f2939eebfaa9', 'original_path': '/workspace/scratch/efe76f9f3d86/manager85/recovered88_task/activation_preparation/launch_binding_02/outer_terminal.json'}, 'review': {'path': 'priority_r88/independent_terminal_review.json', 'bytes': 28099, 'sha256': 'e91a5102604b26980486598cf5cc8a007a3362e0dffdf6f22d5fb3548aeedb74', 'original_path': '/workspace/scratch/efe76f9f3d86/manager85/recovered88_task/retry_terminal_review/independent_terminal_review.json'}, 'start': {'path': 'priority_r88/actual_start_event.json', 'bytes': 1571, 'sha256': 'e8cab87786c4bad053e708b08792fe4695da9f9466ad6ab98834e0ac633eca2e', 'original_path': '/workspace/scratch/efe76f9f3d86/manager85/recovered88_task/activation_preparation/launch_binding_02/actual_start_event.json'}, 'grant': {'path': 'priority_r88/grant.final.json', 'bytes': 4221, 'sha256': '3ec8e5f93865d0901c8219c0edde9bf05af5917e82b15cf8eb18c4750197a7cb', 'original_path': '/workspace/scratch/efe76f9f3d86/manager85/recovered88_task/activation_preparation/launch_binding_02/grant.final.json'}, 'release': {'path': 'priority_r88/actual_terminal_release_event.json', 'bytes': 2675, 'sha256': '224d2938b759191db4020e93671c842f8f81edbf94aab3d0dd7efd47b8afbf2d', 'original_path': '/workspace/scratch/efe76f9f3d86/manager85/recovered88_task/retry_terminal_review/actual_terminal_release_event.json'}, 'release_observation': {'path': 'priority_r88/root_release_observation.json', 'bytes': 737, 'sha256': 'ed670cc873ec536f19805cf1c63039457e47243955cf9b846af50d8ee2dee962', 'original_path': '/workspace/scratch/efe76f9f3d86/manager85/recovered88_task/retry_terminal_review/root_release_observation.json'}}}
TARGET_PINS = [('zero_phase_proposal', 'zero_and_phase', 'P196Research57.BWideFourZero', '8b7b05be71bfe5c442d90a4f66dc5191b1329eee46b2622c6880ad5888246847', '6bb6324fc082fad3db25cf5cc9b9783e4357954439f3cf5376e9d4a6aca6a75d'), ('history', 'history', 'P196Research70.BWideCFourHistory', 'b6e2d5761513703722ed079a5e544c22166ee0eca1565e739fbd3883a4f257e3', 'a9ae24a25b0b82d0d1e73a44161c731325de57ddeffd0458e668c900c4e9b922')]
RUNTIME_ROOT = Path("/workspace/scratch/075963184f49/manager88_k1_loaded11_gate/runtime")
ROOT = Path(__file__).resolve().parent.parent

def accepted_rows(mapping):
    rows=[]
    for module,pair in sorted(mapping['accepted_pairs'].items()):
        source,obj=pair['source_availability'],pair['object_availability']
        need(pair['pair_available'] is True and source['status']==obj['status']=='AVAILABLE_EXACT_HASHED_BYTES',
             'Unavailable accepted pair: '+module)
        need(source['sha256']==pair['source']['sha256'] and obj['sha256']==pair['object']['sha256'],
             'Availability/acceptance identity mismatch')
        stem='lean/'+module.replace('.','/')
        rows.append({'module':module,'source_path':stem+'.lean','object_path':stem+'.olean',
            'source_bytes':source['bytes'],'source_sha256':source['sha256'],
            'object_bytes':obj['bytes'],'object_sha256':obj['sha256'],
            'donor_source_path':source['path'],'donor_object_path':obj['path'],
            'imports':pair['actual_imports'],'acceptance_kind':pair['kind'],
            'accepted_kernel_key_provenance':pair['accepted_kernel_key'],'provenance':pair['provenance']})
    return rows

def scope_digest(c):
    body={'targets':c['targets'],'accepted_imports':c['accepted_imports']}
    return sha((json.dumps(body,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode())

def packet(args):
    c=load(args.packet/'input-manifest.json',args.expected_manifest)
    need(c['schema']=='manager85-c4-remaining-two-consumer-local-v1' and c['canonical_gate'] is False,
         'Wrong exact4/7 contract')
    records={r['path']:r for r in c['files']}
    need(len(records)==len(c['files']) and io.inventory(args.packet)==set(records)|{'input-manifest.json'},
         'Closed packet inventory mismatch')
    for name,row in records.items():
        raw=read(io.member(args.packet,name))
        need(len(raw)==row['bytes'] and sha(raw)==row['sha256'],'Packet member changed: '+name)
    allocation=load(args.packet/'evidence/actual_native_allocation6027.json',ALLOCATION_SHA)
    claimed=allocation['claim']['task'];event=allocation['allocation']['event']
    need(claimed['taskId']==NATIVE_TASK and claimed['fence']==1 and claimed['agentNumber']==85
         and event['seq']==6027 and event['sender']['number']==85
         and c['native_owner_agent_number']==c['executor_agent_number']==85
         and c['native_task_id']==NATIVE_TASK and c['native_fence']==2
         and c['native_allocation_event']==6027,
         'Exact6027 native allocation and current fence changed')
    queue=load(args.packet/'evidence/actual_queue6462.json',PRIORITY_ORDER_SHA)
    prior_claim=queue['claims'][RECOVERED_TASK]['task']
    need(prior_claim['taskId']==RECOVERED_TASK and prior_claim['agentNumber']==85
         and prior_claim['fence']==2 and prior_claim['status']=='active'
         and actual_event(queue['event'],85,6385)==PRIORITY_ORDER_EVENT
         and c['priority_route']=={
             'schema':'manager85-c4-after-recovered-two-route-v1',
             'priority_agent_number':85,'priority_native_task_id':RECOVERED_TASK,
             'priority_native_fence':2,'priority_original_scope_event':6139,
             'priority_order_event':PRIORITY_ORDER_EVENT,'priority_order_sha256':PRIORITY_ORDER_SHA,
             'queue_order':[RECOVERED_TASK,NATIVE_TASK]},
         'Actual6462 recovered2/2-before-C4 route changed')
    mapping=load(args.packet/'evidence/availability_map.json',MAP_SHA)
    handoff=load(args.packet/'evidence/consumer_handoff.json',HANDOFF_SHA)
    scope=load(args.packet/'evidence/actual_remaining_allocation6466.json',CURRENT_SCOPE_SHA)
    need(actual_event(scope['event'],85,PRIORITY_ORDER_EVENT,('result',))==CURRENT_SCOPE_EVENT
         and c['current_scope_event']==CURRENT_SCOPE_EVENT,
         'Actual6466 accepted-value and remaining2/3 scope changed')
    descriptor=c['accepted_physical_input']
    physical=load(io.member(args.packet,descriptor['handoff_path']),PHYSICAL_HANDOFF_SHA)
    physical_row=physical['accepted_input']
    review=load(io.member(args.packet,descriptor['review_path']),PHYSICAL_REVIEW_SHA)
    admitted=[row for row in review['module_results'] if row['accepted']]
    need(review['failed_checks']==review['global_failed_checks']==[]
         and review['accepted_new_module_count']==review['accepted_endpoint_count']==1
         and len(admitted)==1 and admitted[0]['module']==physical_row['module']==PHYSICAL_MODULE
         and admitted[0]['eligible_after_global_binding'] is True
         and admitted[0]['object_sha256']==physical_row['object_sha256']=='a321d4f81c153d29eadffeecd62b5540201d68f6f7704cc4bd50d16ea282c94b'
         and physical_row['source_sha256']=='155a3871034fe14d9b9f4d60fa54986ef1b2f1159af5a2b6e11edb68743de914'
         and physical_row['accepted_kernel_key_provenance'] is None
         and physical['same_object_through_compile_replay_audit'] is True,
         'Exact accepted physical source/object and independent receipt required')
    for kind in ('source','object'):
        raw=read(io.member(args.packet,descriptor[kind+'_packet_path']))
        need(len(raw)==physical_row[kind+'_bytes'] and sha(raw)==physical_row[kind+'_sha256'],
             'Accepted physical packet bytes changed')
    value_descriptor=c['accepted_value_input']
    value=load(io.member(args.packet,value_descriptor['handoff_path']),VALUE_HANDOFF_SHA)
    value_row=value['accepted_input']
    value_review=load(io.member(args.packet,value_descriptor['review_path']),VALUE_REVIEW_SHA)
    value_admitted=[row for row in value_review['module_results'] if row['accepted']]
    need(value_review['failed_checks']==value_review['global_failed_checks']==[]
         and value_review['accepted_new_module_count']==1 and value_review['accepted_endpoint_count']==3
         and len(value_admitted)==1 and value_admitted[0]['module']==value_row['module']==VALUE_MODULE
         and value_admitted[0]['eligible_after_global_binding'] is True
         and value_admitted[0]['object_sha256']==value_row['object_sha256']=='a1926d8723f814f220d4c2e1d7ad65317800df9178b5bc363bca6f94df81f227'
         and value_row['source_sha256']=='628cab9c18ffb6275ef5e586badf0a1711f060fbf309d164fff9149244cbd495'
         and value_row['object_bytes']==811880 and value_row['accepted_kernel_key_provenance'] is None
         and value['same_object_through_compile_replay_audit'] is True,
         'Exact accepted value source/object and independent three-endpoint receipt required')
    for kind in ('source','object'):
        raw=read(io.member(args.packet,value_descriptor[kind+'_packet_path']))
        need(len(raw)==value_row[kind+'_bytes'] and sha(raw)==value_row[kind+'_sha256'],
             'Accepted value packet bytes changed')
    need(mapping['accepted_pair_count']==mapping['available_exact_pair_count']==87
         and mapping['missing_pairs']==[] and mapping['unknown_imports']==[]
         and mapping['source_import_mismatches']==[],'Accepted87 closure incomplete')
    need(c['accepted_imports']==sorted(accepted_rows(mapping)+[physical_row,value_row],key=lambda row:row['module']) and len(c['accepted_imports'])==89,
         'Accepted source/object/provenance binding changed')
    need(c['old_dependency_builds']==c['old_dependency_replays']==0
         and c['allowed_axioms']==sorted(io.ALLOWED),'Old native work or axiom policy changed')
    known={r['module'] for r in c['accepted_imports']}
    need(len(known)==89 and all(set(r['imports'])<=known|{'Std'} for r in c['accepted_imports']),
         'Unknown accepted dependency import')
    core=next(r for r in c['accepted_imports'] if r['module']=='P196.X07WideBMiddleFour')
    need(core['source_sha256']=='44bdde0a4a9cde25acc51b099a41d6da365889fa3406cd047c3466c7c47a458f'
         and core['object_sha256']=='aab2a38136942f0ad5fbfaf536d67e8caffb975c8ee490d8f6cbd28bf374e58e',
         'Accepted repaired-core pair changed')
    need(len(c['targets'])==2 and sum(len(r['endpoints']) for r in c['targets'])==3 and {PHYSICAL_MODULE,VALUE_MODULE}.isdisjoint({row['module'] for row in c['targets']}),'Exact4/7 count changed')
    for target,(name,audit_name,module,source_sha,audit_sha) in zip(c['targets'],TARGET_PINS):
        source,audit_row=handoff['consumers'][name],handoff['full_audits'][audit_name]
        need(target['module']==module and target['source_sha256']==source_sha==source['sha256']
             and target['audit_sha256']==audit_sha==audit_row['sha256']
             and target['source_bytes']==source['bytes'] and target['endpoints']==source['endpoints']
             and target['imports']==source['imports'] and module not in known,
             'Selected source/audit/endpoints changed')
        raw=read(io.member(args.packet,target['packet_source_path']))
        need(sha(raw)==source_sha and len(raw)==target['source_bytes'],'Target source changed')
        imports=re.findall(r'(?m)^import\s+([^\n]+)$',raw.decode())
        need(imports==target['imports'] and set(imports)<=known|{'Std'},'Unaccepted target import/order')
        snippet=read(io.member(args.packet,target['audit_path']))
        need(sha(snippet)==audit_sha and len(snippet)==audit_row['bytes'],'Complete audit changed')
        known.add(module)
    need(c['native_scope_sha256']==scope_digest(c),'Exact native-scope digest changed')
    carrier=load(io.member(args.packet,c['accepted_input_carrier']['manifest_path']),
                 c['accepted_input_carrier']['manifest_sha256'])
    need(carrier['schema']=='manager85-c4-accepted-input-carrier-manifest-v1'
         and set(carrier['modules'])=={r['module'] for r in accepted_rows(mapping)},'Carrier scope changed')
    for row in accepted_rows(mapping):
        entry=carrier['modules'][row['module']]
        need(entry['imports']==row['imports'] and entry['accepted_kernel_key']==row['accepted_kernel_key_provenance'],
             'Carrier import/key provenance changed')
        for kind in ('source','object'):
            suffix='.lean' if kind=='source' else '.olean'
            need(entry[kind]['member']=='accepted_inputs/'+row['module'].replace('.','/')+suffix
                 and entry[kind]['sha256']==row[kind+'_sha256'] and entry[kind]['bytes']==row[kind+'_bytes'],
                 'Carrier source/object identity changed')
    priority_native_receipts(args,c)
    return c

def materialize_accepted(args,c):
    carrier=load(io.member(args.packet,c['accepted_input_carrier']['manifest_path']),
                 c['accepted_input_carrier']['manifest_sha256'])
    archive=None;rows=[];origins={}
    try:
        for row in c['accepted_imports']:
            origins[row['module']]={}
            for kind in ('source','object'):
                donor=Path(row['donor_'+kind+'_path'])
                if donor.exists():
                    raw=read(donor);origin='ORIGINAL_HASH_BOUND_PATH'
                elif row['module']==PHYSICAL_MODULE:
                    raw=read(io.member(args.packet,c['accepted_physical_input'][kind+'_packet_path']))
                    origin='EXACT_ACCEPTED_PHYSICAL_PACKET'
                elif row['module']==VALUE_MODULE:
                    raw=read(io.member(args.packet,c['accepted_value_input'][kind+'_packet_path']))
                    origin='EXACT_ACCEPTED_VALUE_PACKET'
                else:
                    if archive is None:
                        descriptor=c['accepted_input_carrier'];data=read(Path(descriptor['archive_path']))
                        need(len(data)==descriptor['archive_bytes'] and sha(data)==descriptor['archive_sha256'],
                             'Accepted carrier archive changed')
                        archive=zipfile.ZipFile(BytesIO(data))
                        need(len(archive.namelist())==len(set(archive.namelist())),'Duplicate carrier member')
                        need(archive.read('manifest.json')==read(io.member(args.packet,descriptor['manifest_path'])),
                             'Carrier internal manifest changed')
                    name=carrier['modules'][row['module']][kind]['member']
                    info=archive.getinfo(name)
                    need(not info.is_dir() and ((info.external_attr>>16)&0o170000) in (0,0o100000),
                         'Nonregular carrier input')
                    raw=archive.read(name);origin='EXACT_SHARED_CARRIER'
                need(len(raw)==row[kind+'_bytes'] and sha(raw)==row[kind+'_sha256'],
                     'Accepted donor bytes changed: '+row['module']+' '+kind)
                io.copy(raw,io.member(args.inputs,row[kind+'_path']))
                origins[row['module']][kind]=origin
            rows.append(copy.deepcopy(row))
    finally:
        if archive is not None:archive.close()
    save(args.output/'accepted-input-materialization.json',{
        'status':'EXACT89_EXISTING_PAIRS_COPIED_WITHOUT_NATIVE_WORK','accepted_input_count':len(rows),
        'source_bytes':sum(r['source_bytes'] for r in rows),'object_bytes':sum(r['object_bytes'] for r in rows),
        'availability_map_sha256':MAP_SHA,'accepted_imports':rows,'origins':origins,
        'old_compilations':0,'old_replays':0,'canonical_trace_or_key_created':False})
    return rows

io.packet = packet

def runtime(args):
    r = load(args.runtime_receipt, args.expected_runtime_receipt)
    need(args.expected_runtime_receipt == "0412d1f1c6cd840a44ffbef95d466d5385baea48f5b59197b7451b32ecb83d1f"
         and r["status"] == "PASS_EXACT_1492_REGULAR_FILES_AND_12_SYMLINKS_NO_NATIVE_EXECUTION"
         and r["original_runtime_root"] == str(RUNTIME_ROOT)
         and r["checker_source_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f",
         "Pinned runtime provenance mismatch")
    need(args.toolchain == RUNTIME_ROOT / "toolchain"
         and args.checker == RUNTIME_ROOT / "checker/.lake/build/bin/lean4checker", "Unpinned executable paths")
    records = {x["path"]: x for x in r["regular_files"]}
    links = {x["path"]: x["target"] for x in r["symlinks"]}
    actual_files, actual_links = set(), {}
    for p in RUNTIME_ROOT.rglob("*"):
        name = p.relative_to(RUNTIME_ROOT.parent).as_posix()
        if p.is_symlink(): actual_links[name] = os.readlink(p)
        elif p.is_file(): actual_files.add(name)
    need(len(records) == 1492 and len(links) == 12
         and actual_files == set(records) and actual_links == links, "Runtime tree changed")
    for name, row in records.items():
        raw = read(io.member(RUNTIME_ROOT.parent, name))
        need(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Runtime file changed: " + name)
    need(sha(read(args.toolchain / "bin/lean")) == original.LEAN_SHA
         and sha(read(args.checker)) == original.CHECKER_SHA
         and not (args.toolchain / "lib/lean/P196").exists(), "Runtime binary/project-shadow mismatch")
    return {"status": "PASS_EXACT_READ_ONLY_RUNTIME", "regular_file_count": 1492,
            "symlink_count": 12, "receipt_sha256": args.expected_runtime_receipt, "shared_runtime_writes": 0}

def final_grant_binding(c,a):
    return {'schema':'manager85-c4-exact2-3-final-grant-binding-v1',
        'native_task_id':NATIVE_TASK,'native_fence':2,'executor_agent_number':85,
        'native_allocation_event':6027,'priority_order_event':PRIORITY_ORDER_EVENT,
        'priority_route':c['priority_route'],'accepted_value_handoff_sha256':VALUE_HANDOFF_SHA,
        'attempt_id':a['attempt_id'],'controller_sha256':a['controller_sha256'],
        'active_manifest_sha256':a['manifest_sha256'],
        'reviewed_inactive_manifest_sha256':a['reviewed_inactive_manifest_sha256'],
        'independent_review_sha256':a['independent_review_sha256'],
        'native_scope_sha256':c['native_scope_sha256'],'targets':c['targets'],
        'accepted_input_count':89,'new_module_count':2,'endpoint_count':3,
        'current_scope_event':CURRENT_SCOPE_EVENT,'accepted_physical_handoff_sha256':PHYSICAL_HANDOFF_SHA,
        'availability_map_sha256':MAP_SHA,
        'source_specification_review_sha256':c['source_specification_review']['sha256'],
        'carrier_archive_sha256':c['accepted_input_carrier']['archive_sha256'],
        'carrier_manifest_sha256':c['accepted_input_carrier']['manifest_sha256'],
        'carrier_seal_sha256':c['accepted_input_carrier']['seal_receipt_sha256'],
        'claim_sha256':a['claim_sha256'],'fresh_census_sha256':a['fresh_census_sha256'],
        'serialized_handoff_sha256':a['serialized_handoff_sha256']}

def actual_event(event,agent,floor,kinds=('message',)):
    need(type(event['seq']) is int and event['seq']>floor and event['kind'] in kinds
         and event['actor']=='agent:'+str(agent) and event['sender']['kind']=='agent'
         and event['sender']['number']==agent and isinstance(event['payload']['text'],str),
         'Actual later coordination event missing or wrong sender')
    return event['seq']

def priority_native_receipts(args,c):
    """Consume the genuine R88 aggregate/nested stage/outer exit and its exact review."""
    spec=c['priority_terminal_evidence']
    need(spec==R88_NATIVE_EVIDENCE,'Exact completed R88 retry evidence changed')
    values={}
    for role,row in spec['files'].items():
        raw=read(io.member(args.packet,row['path']))
        need(len(raw)==row['bytes'] and sha(raw)==row['sha256'],
             'Original R88 receipt changed: '+role)
        values[role]=json.loads(raw)
    def origin(role):
        row=spec['files'][role]
        return {'path':row['original_path'],'bytes':row['bytes'],'sha256':row['sha256']}
    result,stage,outer,review,grant=(values[k] for k in ('result','stage','outer','review','grant'))
    need(result['schema']=='manager88-fixed-marker-one-2-2-actual-result-v1'
         and result['status']=='FAILED_OR_BLOCKED_COMPLETED_PREFIX_PRESERVED'
         and result['new_acceptance_claimed'] is False
         and result['native_processes_started']==result['spawn_attempts']==1
         and result['grant']==origin('grant'),
         'Original R88 aggregate/grant boundary changed')
    need(len(result['native_stages'])==1
         and result['native_stages'][0]=={
             'stage':'01-physical-one-compile','status':'FAILED_OR_INCOMPLETE','receipt':origin('stage')},
         'Original R88 aggregate does not bind its genuine nested receipt')
    need(stage['stage']=='01-physical-one-compile' and stage['kind']=='compile'
         and stage['module']=='P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarOneJointRelation'
         and stage['status']=='FAILED_OR_INCOMPLETE' and stage['exit_code']==-9
         and stage['timed_out'] is True and stage['cleanup_error'] is None
         and stage['spawn_attempted'] is True
         and stage['native_processes_started']==stage['spawn_attempts']==1
         and stage['cwd']==str(Path(spec['files']['stage']['original_path']).parent.parent/'work')
         and isinstance(stage['finished_at_utc'],str) and stage['finished_at_utc']
         and stage['finished_at_utc']<=result['finished_at']
         and 0<=stage['cleanup_seconds']==stage['cumulative_cleanup_seconds']==result['cleanup_seconds']
         and stage['native_seconds']==stage['cumulative_native_seconds']==result['native_seconds']
         and stage['log_bytes']==0
         and stage['log_sha256']=='e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
         'Actual R88 failed compile/owned-group cleanup receipt is incomplete')
    need(outer['exit_code']==1 and json.loads(outer['output'])==result,
         'Actual R88 outer exit/output does not bind the same complete result')
    need(review['schema']=='manager85-r88-retry-two-two-independent-terminal-review-v1'
         and review['status']=='VERIFIED_FAILED_FIRST_COMPILE_TIMEOUT_ZERO_ACCEPTED'
         and review['failed_checks']==0 and len(review['checks'])==62
         and all(row['passed'] is True for row in review['checks'])
         and review['attempt']==spec['attempt_label']
         and review['execution_owner']==85 and review['task']==RECOVERED_TASK and review['fence']==2
         and review['start_event']==spec['start_event']==6533
         and review['grant_event']==spec['grant_event']==6531
         and review['outer_session']==spec['outer_session']==16338 and review['outer_exit']==1
         and review['actual_result']==origin('result') and review['actual_stage']==origin('stage')
         and review['actual_grant']==origin('grant')
         and review['cleanup']['status']=='RECORDED_OWNED_GROUP_KILL_AND_CHILD_WAIT_COMPLETED'
         and review['actual_native']['accepted_modules']==review['actual_native']['accepted_endpoints']==0
         and review['actual_native']['cleanup_error'] is None
         and review['actual_native']['cleanup_seconds']==stage['cleanup_seconds']
         and all(origin(k) in review['evidence_files'] for k in ('result','stage','outer','start','grant')),
         'Exact independent R88 failure/cleanup review missing')
    need(grant['schema']=='manager85-recovered88-marker-one-2-2-activation-v1'
         and grant['status']=='AUTHORIZED_SINGLE_ATTEMPT'
         and grant['task_id']==RECOVERED_TASK and grant['owner']==85 and grant['fence']==2
         and grant['attempt_label']==spec['attempt_label']
         and grant['manifest_sha256']==result['manifest_sha256']
         and actual_event(grant['actual_final_grant_event'],85,PRIORITY_ORDER_EVENT)==6531
         and actual_event(values['start']['event'],85,6531)==6533
         and values['start']['event']['replyTo']==6531,
         'Actual R88 retry grant/start identity changed')
    observation=values['release_observation']
    need(actual_event(values['release'],85,6533,('message','result'))==6554
         and values['release']['replyTo']==6533
         and spec['files']['review']['sha256'] in values['release']['payload']['text']
         and observation['schema']=='manager85-r88-retry-current-slot-release-observation-v1'
         and observation['attempt']==spec['attempt_label']
         and observation['outer_session']==16338 and observation['actual_outer_exit']==1
         and observation['lock_nonblocking_acquired_and_released'] is True
         and observation['lock_bytes_unchanged'] is True
         and observation['review_sha256']==spec['files']['review']['sha256'],
         'Original R88 root release/observed slot boundary changed')
    return values

def authorize(args,c):
    a=load(args.authorization,args.expected_authorization)
    need(c['activation_enabled'] is True and a['activation_enabled'] is True,'Native activation is disabled')
    need(c['preparation_task_id']==PREPARATION_TASK and c['preparation_event']==5975
         and a['preparation_claim_is_native_authorization'] is False
         and a['native_task_id']==NATIVE_TASK and a['native_task_id'] not in HISTORICAL_TASKS
         and a['native_owner_agent_number']==a['executor_agent_number']==85
         and type(a['native_fence']) is int and a['native_fence']==2
         and type(a['native_allocation_event']) is int and a['native_allocation_event']==6027
         and a['current_scope_event']==c['current_scope_event']==CURRENT_SCOPE_EVENT,
         'Exact4/7 task/fence/executor/allocation required; historical grants are rejected')
    need(a['manifest_sha256']==args.expected_manifest
         and a['controller_sha256']==sha(read(Path(__file__)))
         and a['native_scope_sha256']==c['native_scope_sha256'],'Exact native scope mismatch')
    inactive=copy.deepcopy(c);inactive['activation_enabled']=False
    normalized=(json.dumps(inactive,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
    need(sha(normalized)==a['reviewed_inactive_manifest_sha256'],'Activation changed more than the reviewed boolean')
    review=load(Path(a['independent_review_path']),a['independent_review_sha256'])
    need(str(review['status']).startswith('PASS') and review['controller_sha256']==a['controller_sha256']
         and review['manifest_sha256']==a['reviewed_inactive_manifest_sha256'] and review['blockers']==[],
         'Independent exact control review missing')
    claim=load(Path(a['claim_path']),a['claim_sha256']);row=claim['task']
    need(row['taskId']==a['native_task_id'] and row['fence']==a['native_fence']
         and row['agentNumber']==a['executor_agent_number'] and row['status']=='active'
         and row['expiresAt']>int(time.time()*1000),'Actual native claim missing or expired')
    priority=priority_native_receipts(args,c)
    handoff=load(Path(a['serialized_handoff_path']),a['serialized_handoff_sha256'])
    need(handoff['schema']=='manager85-c4-priority-recovered2-actual-handoff-v1'
         and handoff['status']=='ACTUAL_RECOVERED2_TERMINAL_AND_RELEASED_TO_C4'
         and handoff['priority_route']==c['priority_route']
         and handoff['current_scope_event']==CURRENT_SCOPE_EVENT
         and handoff['recipient_native_task_id']==NATIVE_TASK and handoff['recipient_fence']==2
         and handoff['recipient_agent_number']==85 and handoff['recipient_allocation_event']==6027
         and handoff['cleanup_complete'] is True and handoff['native_processes_remaining']==0
         and handoff['terminal_state']=='FAILED'
         and handoff['native_evidence_sha256']==sha((json.dumps(c['priority_terminal_evidence'],ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()),
         'Current recovered2/2 terminal cleanup/release to exact C4 task is absent')
    label=handoff['attempt_label']
    need(label==c['priority_terminal_evidence']['attempt_label']
         and handoff['start_event']==priority['start']['event']
         and handoff['terminal_event']==handoff['release_event']==priority['release'],
         'Actual recovered2/2 attempt label missing')
    start=actual_event(handoff['start_event'],85,PRIORITY_ORDER_EVENT)
    terminal=actual_event(handoff['terminal_event'],85,start,('message','result'))
    release=actual_event(handoff['release_event'],85,terminal-1,('message','result'))
    need(all(re.search(r'(?<![A-Za-z0-9_.-])'+re.escape(label)+r'(?![A-Za-z0-9_.-])',
                       handoff[k]['payload']['text']) is not None
             for k in ('start_event','terminal_event','release_event')),
         'Recovered2/2 start/terminal/release do not bind the same exact actual attempt')
    census=load(Path(a['fresh_census_path']),a['fresh_census_sha256'])
    need(census['task_id']==a['native_task_id'] and census['fence']==a['native_fence']
         and census['native_owner_agent_number']==census['executor_agent_number']==85
         and census['native_allocation_event']==6027 and census['current_scope_event']==CURRENT_SCOPE_EVENT
         and census['priority_order_event']==PRIORITY_ORDER_EVENT
         and census['priority_native_task_id']==RECOVERED_TASK and census['priority_native_fence']==2
         and census['serialized_handoff_sha256']==a['serialized_handoff_sha256']
         and census['conflicting_native_processes']==0
         and census['conflicting_service_allocations']==[]
         and 0<=time.time()-census['observed_at_unix_seconds']<=120,
         'Fresh actual coordination absent or conflicting')
    need(a['historical_core02_or_loaded11_grant_reused'] is False
         and re.fullmatch(r'c4consumers_[A-Za-z0-9][A-Za-z0-9_-]{0,56}',a['attempt_id']) is not None,
         'Historical grant reused or invalid attempt identity')
    grant=load(Path(a['final_grant_path']),a['final_grant_sha256'])
    binding=final_grant_binding(c,a)
    binding_sha=sha((json.dumps(binding,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode())
    need(grant['schema']=='manager85-c4-remaining-two-final-grant-v1' and grant['binding']==binding
         and grant['binding_sha256']==binding_sha,'Final exact4/7 hash grant is absent or mismatched')
    grant_seq=actual_event(grant['event'],85,max(CURRENT_SCOPE_EVENT,release))
    need(type(a['final_grant_event']) is int and a['final_grant_event']==grant_seq
         and binding_sha in grant['event']['payload']['text'],
         'Actual later final grant does not contain the complete exact binding digest')
    return a


def context(args, c, generated):
    inputs = load(args.inputs / "input-context.json")
    need(inputs["status"] == "EXACT_ACCEPTED89_INPUTS_READY"
         and inputs["manifest_sha256"] == args.expected_manifest
         and inputs["canonical_gate"] is False and not inputs["native_invocations"], "Unaccepted input context")
    actual_rows = {r["module"]: r for r in inputs["accepted_imports"]}
    need(len(actual_rows) == len(inputs["accepted_imports"]) == 89, "Accepted87 context count/duplicates changed")
    need(set(actual_rows) == {r["module"] for r in c["accepted_imports"]}, "Input context scope mismatch")
    expected_objects = set()
    for row in c["accepted_imports"]:
        actual = actual_rows[row["module"]]
        need(all(actual[k] == v for k, v in row.items()), "Input provenance changed")
        for kind in ("source", "object"):
            raw = read(io.member(args.inputs, row[kind + "_path"]))
            need(sha(raw) == row[kind + "_sha256"] and len(raw) == actual[kind + "_bytes"],
                 "Accepted input bytes changed: " + row["module"])
        expected_objects.add(row["object_path"])
    for target in c["targets"]:
        src = io.member(args.inputs, target["source_path"])
        raw = read(src)
        need(sha(raw) == target["source_sha256"] and len(raw) == target["source_bytes"], "New source changed")
        obj = src.with_suffix(".olean")
        if target["module"] in generated:
            need(sha(read(obj)) == generated[target["module"]]["object_sha256"], "New object changed between stages")
            expected_objects.add(obj.relative_to(args.inputs).as_posix())
        else:
            need(not obj.exists(), "New object preexists its fresh compile")
    actual_objects = set()
    for path in (args.inputs / "lean").rglob("*"):
        need(not path.is_symlink(), "Project symlink")
        if path.is_file() and path.suffix == ".olean":
            actual_objects.add(path.relative_to(args.inputs).as_posix())
        need(path.suffix != ".trace" and path.name != "kernel-replay-ok.json", "Canonical state forbidden in standalone root")
    need(actual_objects == expected_objects, "Undeclared or missing project object")
    return {"status": "EXACT_INPUT_AND_GENERATED_OBJECTS_UNCHANGED", "accepted_input_count": 89,
            "generated_object_count": len(generated), "input_context_sha256": sha(read(args.inputs / "input-context.json")),
            "sole_project_LEAN_PATH": str(args.inputs / "lean"), "generated": generated}

class Gate(original.Gate):
    def __init__(self,args,c):
        self.args,self.c=args,c
        self.cpu=min(os.sched_getaffinity(0))
        self.receipt={'schema':'p196-c4-remaining-two-consumer-local-result-v1','status':'RUNNING',
            'started_at_utc':utc(),'source_commit':None,'run_id':None,'run_attempt':None,
            'local_attempt_id':args.attempt_id,'manifest_sha256':args.expected_manifest,
            'runtime_receipt_sha256':args.expected_runtime_receipt,'native_scope_sha256':c['native_scope_sha256'],
            'preparation_task_id':PREPARATION_TASK,'preparation_event':5975,'preparation_claim_used_as_native_grant':False,
            'native_owner_agent_number':85,'mathematical_source_owners':['57','70 / authenticated continuation125'],
            'native_task_id':args.native_authorization['native_task_id'],
            'native_task_fence':args.native_authorization['native_fence'],
            'executor_agent_number':args.native_authorization['executor_agent_number'],
            'native_allocation_event':args.native_authorization['native_allocation_event'],
            'current_scope_event':CURRENT_SCOPE_EVENT,'accepted_physical_handoff_sha256':PHYSICAL_HANDOFF_SHA,
            'priority_order_event':PRIORITY_ORDER_EVENT,'priority_route':c['priority_route'],
            'accepted_value_handoff_sha256':VALUE_HANDOFF_SHA,
            'final_grant_event':args.native_authorization['final_grant_event'],
            'final_grant_sha256':args.native_authorization['final_grant_sha256'],
            'serialized_handoff_sha256':args.native_authorization['serialized_handoff_sha256'],
            'availability_map_sha256':MAP_SHA,'consumer_handoff_sha256':HANDOFF_SHA,
            'accepted_core_source_sha256':'44bdde0a4a9cde25acc51b099a41d6da365889fa3406cd047c3466c7c47a458f',
            'accepted_core_object_sha256':'aab2a38136942f0ad5fbfaf536d67e8caffb975c8ee490d8f6cbd28bf374e58e',
            'canonical_gate':False,'canonical_ledger_mutations':False,'new_trace_sha256':None,
            'new_canonical_kernel_key':None,'p196_decided':False,'accepted_input_count':89,
            'new_module_count':2,'endpoint_count':3,'old_dependency_builds':0,'old_dependency_replays':0,
            'modules':[],'resource_limits':{'address_space_bytes':AS_LIMIT,'cpu_affinity':[self.cpu],
            'module_proof_budget_seconds':MODULE_BUDGET,'unconditional_cleanup_seconds_max':5,
            'total_per_module_proof_wall_seconds_upper_bound':1195,'LEAN_NUM_THREADS':1}}
        self.persist()

def run(args, c, gate):
    runtime(args)
    env, generated = environment(args), {}
    lean = str(args.toolchain / "bin/lean")
    base = [lean, "-j1", "-DElab.async=false", "-DwarningAsError=true"]
    for target in c["targets"]:
        context(args, c, generated)
        io.packet(args)
        r = {"module": target["module"], "status": "RUNNING", "source_sha256": target["source_sha256"],
             "source_bytes": target["source_bytes"], "endpoints": target["endpoints"], "stages": [],
             "canonical_gate": False, "canonical_kernel_key": None, "trace_sha256": None,
             "input_context_sha256": sha(read(args.inputs / "input-context.json")),
             "previous_new_module_objects": dict(generated)}
        gate.receipt["modules"].append(r)
        gate.persist()
        src = io.member(args.inputs, target["source_path"])
        obj = src.with_suffix(".olean")
        stem = src.relative_to(args.inputs / "lean").with_suffix("").as_posix()
        deadline = time.monotonic() + MODULE_BUDGET
        try:
            gate.stage(r, "compile", base + ["-o", stem + ".olean", "-i", stem + ".ilean",
                "-c", stem + ".c", stem + ".lean"], env, deadline)
            generated[target["module"]] = {"object_sha256": sha(read(obj)), "object_bytes": obj.stat().st_size}
            r.update(generated[target["module"]])
            save(args.output / target["module"] / "after-compile.json", context(args, c, generated))
            gate.stage(r, "official-replay", [str(args.checker), "--verbose", target["module"]], env, deadline)
            text = read(args.output / target["module"] / "official-replay.log").decode()
            need(re.findall(r"(?m)^replaying\s+(\S+)\s*$", text) == [target["module"]],
                 "Official checker must replay exactly this new module")
            save(args.output / target["module"] / "after-replay.json", context(args, c, generated))
            r["same_object_official_replay"] = True
            snippet = read(io.member(args.packet, target["audit_path"]))
            need(sha(snippet) == target["audit_sha256"], "Audit snippet changed")
            audit_file = args.output / target["module"] / "ImportedAudit.lean"
            io.copy(snippet, audit_file)
            gate.stage(r, "imported-audit", base + [str(audit_file)], env, deadline)
            audit_text = read(args.output / target["module"] / "imported-audit.log").decode()
            r["observed_axioms"] = audit(audit_text, target["endpoints"])
            save(args.output / target["module"] / "after-audit.json", context(args, c, generated))
            r.update(status="PASS_SCOPED", imported_complete_type_ascriptions_passed=True,
                     predicate_body_printed=target["predicate_type_and_body_print"],
                     predicate_body_equality_separately_proved=False, audit_sha256=sha(snippet))
        except BaseException as error:
            r.update(status="FAILED_NOT_ACCEPTED", error={"type": type(error).__name__, "message": str(error)})
            raise
        finally:
            with defer_interrupts():
                r["retained_generated_files"] = []
                for suffix in (".olean", ".ilean", ".c"):
                    file = src.with_suffix(suffix)
                    if file.exists():
                        raw = read(file)
                        r["retained_generated_files"].append({"path": file.relative_to(args.inputs).as_posix(),
                            "bytes": len(raw), "sha256": sha(raw), "accepted": r["status"] == "PASS_SCOPED"})
                save(args.output / target["module"] / "receipt.json", r)
                gate.persist()
    gate.receipt.update(status="PASS_SCOPED", accepted_new_module_count=2,
                        audited_endpoint_count=3, project_dependency_input_count=89)
    gate.persist()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for n in ("packet","inputs","toolchain","checker","runtime-receipt","output","authorization"):
        p.add_argument("--"+n,type=Path,required=True)
    for n in ("expected-manifest","expected-runtime-receipt","expected-authorization"):
        p.add_argument("--"+n,required=True)
    args = p.parse_args()
    for k,v in vars(args).items():
        if isinstance(v,Path): setattr(args,k,Path(os.path.abspath(v)))
    c = packet(args)
    a = authorize(args,c)
    args.attempt_id = a["attempt_id"]
    args.native_authorization = a
    attempt = ROOT / "attempts" / args.attempt_id
    need(args.inputs == attempt/"inputs" and args.output == attempt/"evidence"
         and not attempt.exists(), "Fresh isolated attempt required")
    before = runtime(args)
    attempt.mkdir(parents=True)
    args.inputs.mkdir()
    args.output.mkdir()
    io.copy(read(args.authorization),args.output/"activation-authorization.json")
    for role in ("claim","independent_review","fresh_census","serialized_handoff","final_grant"):
        io.copy(read(Path(a[role+"_path"])),args.output/(role+".json"))
    io.copy(read(args.packet/"input-manifest.json"),args.output/"input-manifest.json")
    for record in c['priority_terminal_evidence']['files'].values():
        io.copy(read(io.member(args.packet,record['path'])),io.member(args.output,record['path']))
    save(args.output/"runtime-before.json",before)
    accepted = materialize_accepted(args,c)
    for target in c["targets"]:
        io.copy(read(io.member(args.packet,target["packet_source_path"])),io.member(args.inputs,target["source_path"]))
    save(args.inputs/"input-context.json",{"status":"EXACT_ACCEPTED89_INPUTS_READY",
         "manifest_sha256":args.expected_manifest,"canonical_gate":False,"native_invocations":0,"accepted_imports":accepted})
    gate = Gate(args,c)
    interrupted_once = False
    def interrupted(number,frame):
        nonlocal interrupted_once
        if interrupted_once: return
        interrupted_once = True
        raise InterruptedError("Received signal "+str(number))
    signal.signal(signal.SIGTERM,interrupted)
    signal.signal(signal.SIGINT,interrupted)
    result = 1
    try:
        run(args,c,gate)
        result = 0
    except BaseException as error:
        gate.receipt.update(status="FAILED_NOT_ACCEPTED",error={"type":type(error).__name__,"message":str(error)})
        print(type(error).__name__+": "+str(error),file=sys.stderr,flush=True)
    finally:
        with defer_interrupts():
            try:
                save(args.output/"runtime-after.json",runtime(args))
                packet(args)
            except BaseException as error:
                gate.receipt.update(status="FAILED_NOT_ACCEPTED",postcheck_error={"type":type(error).__name__,"message":str(error)})
                result = 1
            gate.receipt["finished_at_utc"] = utc()
            gate.persist()
    return result

if __name__ == "__main__":
    raise SystemExit(main())
