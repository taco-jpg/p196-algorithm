#!/usr/bin/env python3
"""Inactive exact G1 two modules/three endpoints with accepted95; native stage/cleanup unchanged."""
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
NATIVE_TASK = 'p196-c4-second-ancestry-and-full-g1-native-2-3-r85'
PREPARATION_TASK = 'p196-c4-second-ancestry-and-full-g1-native-2-3-r85'
HISTORICAL_TASKS = {'p196-r57-c4-existing-four-consumer-input-and-control-preparation-r85', 'p196-r57-c4-existing-four-consumer-native-verification-r85', 'p196-r57-wide-b-middle-four-core-verification-r85', 'p196-r57-wide-b-middle-four-repaired-core-verification-r85'}
ALLOCATION_SHA = '5deeded5d00ef3a0ac5e3f225a9f9027112770c5773cf44edb04793ceafd0bbc'
CLOSURE_SHA = 'ba8660022945434c35cdd01eaccc0e22190cd57c937712bacb25506678bfd92a'
C4_HANDOFF_SHA = '1ca159786a6e0c0fc20133afc902b371e8d1955fe30b7ddcfe10d217766c6f28'
MAP_SHA = '1d92276d578987303eb4a66fca66793c706df112c6301f8b5312ed96e6a0a62b'
PHYSICAL_HANDOFF_SHA = '564323879a4e124bdfcd196a9d27ee92346e0cbbd5046d8be992243eede13b05'
VALUE_HANDOFF_SHA = 'a37d3bfd1aae65493b3938b5657109b2f89dfe61f84d8a8c8c45ced62b69b3bc'
CURRENT_SCOPE_EVENT = 6602
PRIORITY_ORDER_EVENT = 6602
PRIORITY_ROUTE = {'actual_attempt_label': 'r88joint2_b3_20261225T044100Z', 'actual_release_event': 6663, 'actual_start_event': 6654, 'actual_terminal_event': 6663, 'priority_actual_source_sha256': '1250ef290bde17509a8c8c2f91d30892220be82d57cf55443e10203b3e4b0a90', 'priority_agent_number': 85, 'priority_native_fence': 2, 'priority_native_task_id': 'p196-r88-empty-marker-one-joint-and-actual-native-2-2', 'priority_order_event': 6602, 'priority_order_sha256': '5deeded5d00ef3a0ac5e3f225a9f9027112770c5773cf44edb04793ceafd0bbc', 'priority_physical_source_sha256': 'b3efec561eb13ab474ed6176cb6c5caac48fa287ecd06fb6c4a953d67241e612', 'priority_source_publication_commit': '01b4bafa5b15f96f6cb77dad05be56aa6d014f2c', 'queue_order': ['p196-r88-empty-marker-one-joint-and-actual-native-2-2', 'p196-c4-second-ancestry-and-full-g1-native-2-3-r85'], 'schema': 'manager85-g1-after-r88-b3-two-route-inactive-v1'}
R88_NATIVE_EVIDENCE = {'attempt_label': 'r88joint2_b3_20261225T044100Z', 'files': {'grant': {'bytes': 7463, 'original_path': '/workspace/scratch/efe76f9f3d86/manager85/recovered88_task/b3_activation_preparation/r88joint2_b3_20261225T044100Z/grant.authorized.json', 'path': 'priority_r88_b3/grant.json', 'sha256': 'd7e2d294c6421caf84891f2df56b2e7499cf915e0c3c8ec861c33f1dcb8c7252'}, 'outer': {'bytes': 14950, 'original_path': '/workspace/scratch/efe76f9f3d86/manager85/recovered88_task/b3_activation_preparation/r88joint2_b3_20261225T044100Z/original_outer_terminal.json', 'path': 'priority_r88_b3/outer.json', 'sha256': '1d6135944bc1110b16087b981eccb679fadfc81804f25e6aecb96350b2897891'}, 'release': {'bytes': 5390, 'original_path': '/workspace/scratch/efe76f9f3d86/manager85/recovered88_task/b3_activation_preparation/r88joint2_b3_20261225T044100Z/actual_terminal_release.json', 'path': 'priority_r88_b3/release.json', 'sha256': 'bfb6e9208012f59deb1356fd41c9f77b6c5b3cc72e7c5afadd3f0502834a55f6'}, 'release_observation': {'bytes': 222, 'original_path': '/workspace/scratch/efe76f9f3d86/manager85/recovered88_task/b3_activation_preparation/r88joint2_b3_20261225T044100Z/post_terminal_census.json', 'path': 'priority_r88_b3/release_observation.json', 'sha256': 'cc81ea6a1c87e0be3ccb93d4f0020f282dd89d686b6ad2562d51d88377f06c30'}, 'result': {'bytes': 3456, 'original_path': '/workspace/scratch/efe76f9f3d86/manager85/recovered88_task/b3_followon_preparation/packet/attempts/r88joint2_b3_20261225T044100Z/evidence/actual-result.json', 'path': 'priority_r88_b3/result.json', 'sha256': '2fd3c49d8fc4310e02993058be74be97c086d988740dc4e2d74207004ee503da'}, 'review': {'bytes': 32144, 'original_path': '/workspace/scratch/efe76f9f3d86/manager85/recovered88_task/b3_terminal_review/independent_terminal_review.json', 'path': 'priority_r88_b3/review.json', 'sha256': '01b3c5cc5e86531ebc4ef58a3be77a6b225d75fbf30ad4198817a94baa402254'}, 'stage': {'bytes': 3327, 'original_path': '/workspace/scratch/efe76f9f3d86/manager85/recovered88_task/b3_followon_preparation/packet/attempts/r88joint2_b3_20261225T044100Z/evidence/01-physical-one-compile.json', 'path': 'priority_r88_b3/stage.json', 'sha256': 'eae090d9712a045f4a67b2bcf38d083d734c51f2392169f71718f46b7d1d0880'}, 'start': {'bytes': 4341, 'original_path': '/workspace/scratch/efe76f9f3d86/manager85/recovered88_task/b3_activation_preparation/r88joint2_b3_20261225T044100Z/actual_start_and_outer.json', 'path': 'priority_r88_b3/start.json', 'sha256': '94392bd7957a9029f1c8dd31336fde8e2235636915be60c2872133337c9ae2af'}}, 'grant_event': 6652, 'new_accepted_endpoints': 0, 'outer_session': 34167, 'schema': 'manager85-g1-priority-r88-b3-native-evidence-v1', 'start_event': 6654, 'terminal_release_event': 6663, 'terminal_state': 'FAILED'}
EXCLUDED_MODULES = {'P196Research57.BWideThirdMiddleAncestry'}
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


def g1_accepted_rows(closure):
    rows=[]
    for module,item in sorted(closure['accepted_inputs'].items()):
        if 'accepted_row' in item:
            rows.append(copy.deepcopy(item['accepted_row']))
            continue
        original_row=item['original_row']
        need(item['kind']=='ORIGINAL_ACCEPTED_ANCESTRY_DELTA'
             and original_row['acceptance_is_original_only'] is True,
             'Unknown accepted input origin')
        row={'module':module,'imports':original_row['imports'],
             'acceptance_kind':original_row['kind'],
             'accepted_kernel_key_provenance':original_row['accepted_kernel_key'],
             'provenance':{'original_accepted_row':copy.deepcopy(original_row),
                 'original_acceptance':copy.deepcopy(closure['original_delta_acceptance'])}}
        for kind,suffix in (('source','.lean'),('object','.olean')):
            record=original_row[kind]
            row[kind+'_path']='lean/'+module.replace('.','/')+suffix
            row[kind+'_bytes']=record['bytes'];row[kind+'_sha256']=record['sha256']
            locator=record['locator']
            row['donor_'+kind+'_path']=locator.get('path') if locator['kind']=='regular_file' else None
        rows.append(row)
    return rows

def packet(args):
    c=load(args.packet/'input-manifest.json',args.expected_manifest)
    need(c['schema']=='manager85-g1-two-target-local-v1' and c['canonical_gate'] is False,
         'Wrong exact G1 two-module three-endpoint contract')
    records={r['path']:r for r in c['files']}
    need(len(records)==len(c['files']) and io.inventory(args.packet)==set(records)|{'input-manifest.json'},
         'Closed packet inventory mismatch')
    for name,row in records.items():
        raw=read(io.member(args.packet,name))
        need(len(raw)==row['bytes'] and sha(raw)==row['sha256'],'Packet member changed: '+name)
    allocation=load(args.packet/'evidence/actual_g1_allocation6602.json',ALLOCATION_SHA)
    claim=allocation['g1_native_claim']['task'];event=allocation['g1_allocation']
    need(claim['taskId']==NATIVE_TASK and claim['fence']==1 and claim['agentNumber']==85
         and claim['status']=='active' and actual_event(event,85,6599)==6602
         and event['replyTo']==6599
         and c['native_owner_agent_number']==c['executor_agent_number']==85
         and c['native_task_id']==NATIVE_TASK and c['native_fence']==1
         and c['native_allocation_event']==c['current_scope_event']==6602,
         'Original G1 allocation/task/fence changed')
    need(c['priority_route']==PRIORITY_ROUTE and c['priority_terminal_evidence']==R88_NATIVE_EVIDENCE,
         'Actual b3 R88 route or frozen receipt binding changed')
    closure=load(args.packet/'evidence/input_closure_admitted95.json',CLOSURE_SHA)
    need(closure['currently_bound_accepted_input_count']==95
         and closure['target_count']==2 and closure['endpoint_count']==3
         and closure['accepted_C4_pairs_pending_handoff_admission']==0
         and closure['missing_bound_accepted_source_or_object_bytes']==[]
         and closure['unknown_project_imports']==[] and closure['identity_conflicts']==[],
         'Exact admitted95 closure is incomplete')
    need(c['accepted_imports']==g1_accepted_rows(closure) and len(c['accepted_imports'])==95,
         'Accepted source/object/provenance binding changed')
    mapping=load(args.packet/'evidence/availability_map.json',MAP_SHA)
    original87=accepted_rows(mapping)
    rows={r['module']:r for r in c['accepted_imports']}
    need(len(rows)==95 and all(rows[r['module']]==r for r in original87),
         'Original87 accepted rows changed')
    accepted_c4=load(args.packet/'accepted_c4_remaining2/accepted_input_handoff.json',C4_HANDOFF_SHA)
    need(len(accepted_c4['accepted_inputs'])==2
         and all(rows[r['module']]==r for r in accepted_c4['accepted_inputs']),
         'Accepted zero/history original rows changed')
    need(c['old_dependency_builds']==c['old_dependency_replays']==0
         and c['allowed_axioms']==sorted(io.ALLOWED),'Old native work or axiom policy changed')
    known=set(rows)
    need(all(set(r['imports'])<=known|{'Std'} for r in rows.values()),'Unknown accepted dependency import')
    need(len(c['targets'])==2 and sum(len(t['endpoints']) for t in c['targets'])==3,
         'Exact G1 two/three scope changed')
    for target,expected in zip(c['targets'],closure['targets']):
        need(all(target[k]==expected[k] for k in
             ('module','source_sha256','source_bytes','audit_sha256','audit_bytes','endpoints','imports')),
             'Selected source/audit/endpoints changed')
        need(target['module'] not in known and target['module'] not in EXCLUDED_MODULES,
             'Accepted or excluded module selected for native work')
        raw=read(io.member(args.packet,target['packet_source_path']))
        need(sha(raw)==target['source_sha256'] and len(raw)==target['source_bytes'],'Target source changed')
        imports=re.findall(r'(?m)^import\s+([^\n]+)$',raw.decode())
        need(imports==target['imports'] and set(imports)<=known|{'Std'},'Unaccepted target import/order')
        for endpoint,declaration in target['expected_public_declarations'].items():
            name=endpoint.rsplit('.',1)[-1]
            start=raw.decode().index('theorem '+name)
            end=raw.decode().index(':=',start)
            need(raw.decode()[start:end].rstrip()==declaration,'Complete public declaration changed')
        snippet=read(io.member(args.packet,target['audit_path']))
        need(sha(snippet)==target['audit_sha256'] and len(snippet)==target['audit_bytes'],
             'Complete imported type/axiom audit changed')
        need(re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',snippet.decode())==target['endpoints'],
             'Exact audit endpoint selection changed')
        known.add(target['module'])
    need(c['native_scope_sha256']==scope_digest(c),'Exact G1 native-scope digest changed')
    carrier=load(io.member(args.packet,c['accepted_input_carrier']['manifest_path']),
                 c['accepted_input_carrier']['manifest_sha256'])
    need(carrier['schema']=='manager85-c4-accepted-input-carrier-manifest-v1'
         and set(carrier['modules'])=={r['module'] for r in original87},'Original carrier scope changed')
    for row in original87:
        entry=carrier['modules'][row['module']]
        need(entry['imports']==row['imports'] and entry['accepted_kernel_key']==row['accepted_kernel_key_provenance'],
             'Original carrier import/key provenance changed')
        for kind in ('source','object'):
            need(entry[kind]['sha256']==row[kind+'_sha256'] and entry[kind]['bytes']==row[kind+'_bytes'],
                 'Original carrier source/object identity changed')
    need(c['ancestry_delta_carrier']==closure['existing_carriers']['four_delta'],
         'Existing four-pair carrier changed')
    priority_native_receipts(args,c)
    return c

def materialize_accepted(args,c):
    carrier=load(io.member(args.packet,c['accepted_input_carrier']['manifest_path']),
                 c['accepted_input_carrier']['manifest_sha256'])
    closure=load(args.packet/'evidence/input_closure_admitted95.json',CLOSURE_SHA)
    archives={};rows=[];origins={}
    try:
        for row in c['accepted_imports']:
            module=row['module'];origins[module]={}
            for kind in ('source','object'):
                donor=Path(row['donor_'+kind+'_path']) if row['donor_'+kind+'_path'] else None
                if donor is not None and donor.exists():
                    raw=read(donor);origin='ORIGINAL_HASH_BOUND_PATH'
                elif module in c['accepted_packet_fallbacks']:
                    raw=read(io.member(args.packet,c['accepted_packet_fallbacks'][module][kind]))
                    origin='EXACT_ALREADY_ACCEPTED_PACKET_PAIR'
                else:
                    if module in carrier['modules']:
                        key='original87';descriptor=c['accepted_input_carrier']
                        path=descriptor['archive_path'];size=descriptor['archive_bytes'];digest=descriptor['archive_sha256']
                        member=carrier['modules'][module][kind]['member']
                    else:
                        item=closure['accepted_inputs'][module]
                        need(item['kind']=='ORIGINAL_ACCEPTED_ANCESTRY_DELTA','No authenticated input locator')
                        key='four_delta';descriptor=c['ancestry_delta_carrier']
                        path=descriptor['path'];size=descriptor['bytes'];digest=descriptor['sha256']
                        member=item['availability'][kind]['member']
                    if key not in archives:
                        data=read(Path(path));need(len(data)==size and sha(data)==digest,'Accepted carrier archive changed')
                        archive=zipfile.ZipFile(BytesIO(data))
                        need(len(archive.namelist())==len(set(archive.namelist())),'Duplicate carrier member')
                        if key=='original87':
                            need(archive.read('manifest.json')==read(io.member(args.packet,c['accepted_input_carrier']['manifest_path'])),
                                 'Original carrier internal manifest changed')
                        archives[key]=archive
                    archive=archives[key];info=archive.getinfo(member)
                    need(not info.is_dir() and ((info.external_attr>>16)&0o170000) in (0,0o100000),
                         'Nonregular accepted carrier input')
                    raw=archive.read(member);origin='EXACT_EXISTING_'+key.upper()+'_CARRIER'
                need(len(raw)==row[kind+'_bytes'] and sha(raw)==row[kind+'_sha256'],
                     'Accepted donor bytes changed: '+module+' '+kind)
                io.copy(raw,io.member(args.inputs,row[kind+'_path']))
                origins[module][kind]=origin
            rows.append(copy.deepcopy(row))
    finally:
        for archive in archives.values():archive.close()
    save(args.output/'accepted-input-materialization.json',{
        'status':'EXACT95_EXISTING_PAIRS_COPIED_WITHOUT_NATIVE_WORK','accepted_input_count':len(rows),
        'source_bytes':sum(r['source_bytes'] for r in rows),'object_bytes':sum(r['object_bytes'] for r in rows),
        'input_closure_sha256':CLOSURE_SHA,'accepted_imports':rows,'origins':origins,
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


def actual_event(event,agent,floor,kinds=('message',)):
    need(type(event['seq']) is int and event['seq']>floor and event['kind'] in kinds
         and event['actor']=='agent:'+str(agent) and event['sender']['kind']=='agent'
         and event['sender']['number']==agent and isinstance(event['payload']['text'],str),
         'Actual later coordination event missing or wrong sender')
    return event['seq']


def final_grant_binding(c,a):
    return {'schema':'manager85-g1-exact2-3-final-grant-binding-v1',
        'native_task_id':NATIVE_TASK,'native_fence':1,'executor_agent_number':85,
        'native_allocation_event':6602,'priority_order_event':6602,
        'priority_route':c['priority_route'],'attempt_id':a['attempt_id'],
        'controller_sha256':a['controller_sha256'],'active_manifest_sha256':a['manifest_sha256'],
        'reviewed_inactive_manifest_sha256':a['reviewed_inactive_manifest_sha256'],
        'independent_review_sha256':a['independent_review_sha256'],
        'native_scope_sha256':c['native_scope_sha256'],'targets':c['targets'],
        'accepted_input_count':95,'new_module_count':2,'endpoint_count':3,
        'current_scope_event':6602,'input_closure_sha256':CLOSURE_SHA,
        'accepted_c4_handoff_sha256':C4_HANDOFF_SHA,
        'source_specification_review_sha256':c['source_specification_review']['sha256'],
        'carrier_archive_sha256':c['accepted_input_carrier']['archive_sha256'],
        'carrier_manifest_sha256':c['accepted_input_carrier']['manifest_sha256'],
        'carrier_seal_sha256':c['accepted_input_carrier']['seal_receipt_sha256'],
        'ancestry_delta_carrier_sha256':c['ancestry_delta_carrier']['sha256'],
        'claim_sha256':a['claim_sha256'],'fresh_census_sha256':a['fresh_census_sha256'],
        'serialized_handoff_sha256':a['serialized_handoff_sha256']}

def priority_native_receipts(args,c):
    """Consume the exact genuine b3 terminal/cleanup records; no proof acceptance inference."""
    spec=c['priority_terminal_evidence']
    need(spec==R88_NATIVE_EVIDENCE,'Exact completed R88 b3 evidence changed')
    values={}
    for role,row in spec['files'].items():
        raw=read(io.member(args.packet,row['path']))
        need(len(raw)==row['bytes'] and sha(raw)==row['sha256'],'Original b3 receipt changed: '+role)
        values[role]=json.loads(raw)
    def origin(role):
        row=spec['files'][role]
        return {'path':row['original_path'],'bytes':row['bytes'],'sha256':row['sha256']}
    result,stage,outer,review,grant=(values[k] for k in ('result','stage','outer','review','grant'))
    start_event=values['start']['actual_start_response']['structuredContent']['event']
    grant_event=grant['actual_final_grant_event']['structuredContent']['event']
    release_event=values['release']['structuredContent']['event']
    need(spec['attempt_label']=='r88joint2_b3_20261225T044100Z'
         and spec['start_event']==6654 and spec['grant_event']==6652
         and spec['outer_session']==34167 and spec['terminal_release_event']==6663,
         'Wrong actual b3 attempt identity')
    need(result['schema']=='manager88-fixed-marker-one-2-2-actual-result-v1'
         and result['status']=='FAILED_OR_BLOCKED_COMPLETED_PREFIX_PRESERVED'
         and result['new_acceptance_claimed'] is False
         and result['native_processes_started']==result['spawn_attempts']==1
         and result['grant']==origin('grant')
         and result['manifest_sha256']=='3df4b3218bbccf2b8d8847968b10fda954afb5ba3fd5f7e2cd6e774177c8fafa',
         'Original b3 aggregate/grant boundary changed')
    need(result['native_stages']==[{'stage':'01-physical-one-compile',
         'status':'FAILED_OR_INCOMPLETE','receipt':origin('stage')}],
         'Actual b3 aggregate does not bind the single genuine nested receipt')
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
         'Actual b3 failed compile/owned-group cleanup record is incomplete')
    actual_outer=outer['original_outer_terminal']
    need(outer['attempt_label']==spec['attempt_label']
         and actual_outer['exit_code']==1 and json.loads(actual_outer['output'])==result
         and any(row.get('session_id')==34167 for row in outer['observations'])
         and outer['start']['structuredContent']['event']==start_event
         and outer['grant']['structuredContent']['event']==grant_event,
         'Actual b3 outer exit/start/grant does not bind the same complete result')
    need(grant['schema']=='manager85-recovered88-b3-proof-only-2-2-activation-v1'
         and grant['status']=='AUTHORIZED_SINGLE_ATTEMPT'
         and grant['task_id']==c['priority_route']['priority_native_task_id']
         and grant['owner']==85 and grant['fence']==2 and grant['attempt_label']==spec['attempt_label']
         and grant['manifest_sha256']==result['manifest_sha256']
         and grant['repaired_source_sha256']=='b3efec561eb13ab474ed6176cb6c5caac48fa287ecd06fb6c4a953d67241e612'
         and actual_event(grant_event,85,6602)==6652
         and grant['actual_root_grant_event']['event']==grant_event
         and actual_event(start_event,85,6652)==6654 and start_event['replyTo']==6652,
         'Actual b3 grant/start identity changed')
    need(review['schema']=='manager85-r88-b3-two-two-independent-terminal-review-v1'
         and review['status']=='VERIFIED_FAILED_FIRST_COMPILE_TIMEOUT_ZERO_ACCEPTED'
         and review['failed_checks']==0 and len(review['checks'])==74
         and all(row['passed'] is True for row in review['checks'])
         and review['attempt']==spec['attempt_label'] and review['execution_owner']==85
         and review['task']==c['priority_route']['priority_native_task_id'] and review['fence']==2
         and review['start_event']==6654 and review['grant_event']==6652
         and review['actual_release_event']==6663 and review['outer_session']==34167 and review['outer_exit']==1
         and review['actual_result']==origin('result') and review['actual_stage']==origin('stage')
         and review['actual_grant']==origin('grant') and review['actual_outer']==origin('outer')
         and review['cleanup']['status']=='RECORDED_OWNED_GROUP_KILL_AND_CHILD_WAIT_COMPLETED'
         and review['cleanup']['post_terminal_census']==origin('release_observation')
         and review['release_handoff']['actual_release_receipt']==origin('release')
         and review['actual_native']['accepted_modules']==review['actual_native']['accepted_endpoints']==0
         and review['actual_native']['cleanup_error'] is None
         and review['actual_native']['cleanup_seconds']==stage['cleanup_seconds']
         and all(origin(k) in review['evidence_files'] for k in ('result','stage','outer','start','grant','release','release_observation')),
         'Exact independent b3 failure/cleanup review missing')
    census=values['release_observation']
    need(actual_event(release_event,85,6654,('result',))==6663 and release_event['replyTo']==6654
         and spec['files']['result']['sha256'] in release_event['payload']['text']
         and spec['files']['stage']['sha256'] in release_event['payload']['text']
         and spec['files']['release_observation']['sha256'] in release_event['payload']['text']
         and census['original_outer_session']==34167 and census['original_outer_exit']==1
         and census['conflicting_native_processes']==census['inspection_errors']==[]
         and census['visible_namespace_only'] is True
         and result['finished_at']<=census['observed_at_utc'],
         'Actual b3 terminal/release and visible-namespace observation changed')
    values.update(start_event=start_event,terminal_event=release_event,release_event=release_event)
    return values

def authorize(args,c):
    a=load(args.authorization,args.expected_authorization)
    need(c['activation_enabled'] is True and a['activation_enabled'] is True,'Native activation is disabled')
    need(c['preparation_task_id']==NATIVE_TASK and c['preparation_event']==6602
         and a['preparation_claim_is_native_authorization'] is False
         and a['native_task_id']==NATIVE_TASK and a['native_task_id'] not in HISTORICAL_TASKS
         and a['native_owner_agent_number']==a['executor_agent_number']==85
         and type(a['native_fence']) is int and a['native_fence']==1
         and type(a['native_allocation_event']) is int and a['native_allocation_event']==6602
         and a['current_scope_event']==c['current_scope_event']==6602,
         'Exact G1 task/fence/executor/allocation required; historical grants are rejected')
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
    need(row['taskId']==NATIVE_TASK and row['fence']==1 and row['agentNumber']==85
         and row['status']=='active' and row['expiresAt']>int(time.time()*1000),
         'Actual G1 native claim missing or expired')
    priority=priority_native_receipts(args,c)
    handoff=load(Path(a['serialized_handoff_path']),a['serialized_handoff_sha256'])
    need(handoff['recipient_native_task_id']==NATIVE_TASK and handoff['recipient_fence']==1
         and handoff['recipient_agent_number']==85 and handoff['recipient_allocation_event']==6602
         and handoff['priority_route']==c['priority_route']
         and handoff['start_event']==priority['start_event']
         and handoff['terminal_event']==priority['terminal_event']
         and handoff['release_event']==priority['release_event'],
         'Current priority R88 terminal/release to the exact G1 task is absent')
    label=handoff['attempt_label']
    need(isinstance(label,str) and re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_.-]{0,100}',label),
         'Invalid actual priority attempt label')
    start=actual_event(handoff['start_event'],85,6602)
    terminal=actual_event(handoff['terminal_event'],85,start,('message','result'))
    release=actual_event(handoff['release_event'],85,terminal-1,('message','result'))
    need(label==c['priority_terminal_evidence']['attempt_label']
         and handoff['start_event']==priority['start_event']
         and handoff['terminal_event']==priority['terminal_event']
         and handoff['release_event']==priority['release_event'],
         'Exact hash-bound priority attempt/event identity changed')
    census=load(Path(a['fresh_census_path']),a['fresh_census_sha256'])
    need(census['task_id']==NATIVE_TASK and census['fence']==1
         and census['native_owner_agent_number']==census['executor_agent_number']==85
         and census['native_allocation_event']==census['current_scope_event']==6602
         and census['priority_order_event']==6602
         and census['serialized_handoff_sha256']==a['serialized_handoff_sha256']
         and census['conflicting_native_processes']==0
         and census['conflicting_service_allocations']==[]
         and 0<=time.time()-census['observed_at_unix_seconds']<=120,
         'Fresh actual coordination absent or conflicting')
    need(a['historical_grant_reused'] is False
         and re.fullmatch(r'g1consumers_[A-Za-z0-9][A-Za-z0-9_-]{0,56}',a['attempt_id']) is not None,
         'Historical grant reused or invalid G1 attempt identity')
    grant=load(Path(a['final_grant_path']),a['final_grant_sha256'])
    binding=final_grant_binding(c,a)
    binding_sha=sha((json.dumps(binding,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode())
    need(grant['schema']=='manager85-g1-two-target-final-grant-v1' and grant['binding']==binding
         and grant['binding_sha256']==binding_sha,'Final exact G1 hash grant is absent or mismatched')
    grant_seq=actual_event(grant['event'],85,max(6602,release))
    need(type(a['final_grant_event']) is int and a['final_grant_event']==grant_seq
         and binding_sha in grant['event']['payload']['text'],
         'Actual later final grant does not contain the complete exact binding digest')
    return a


def context(args, c, generated):
    inputs = load(args.inputs / "input-context.json")
    need(inputs["status"] == "EXACT_ACCEPTED95_INPUTS_READY"
         and inputs["manifest_sha256"] == args.expected_manifest
         and inputs["canonical_gate"] is False and not inputs["native_invocations"], "Unaccepted input context")
    actual_rows = {r["module"]: r for r in inputs["accepted_imports"]}
    need(len(actual_rows) == len(inputs["accepted_imports"]) == 95, "Accepted95 context count/duplicates changed")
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
    return {"status": "EXACT_INPUT_AND_GENERATED_OBJECTS_UNCHANGED", "accepted_input_count": 95,
            "generated_object_count": len(generated), "input_context_sha256": sha(read(args.inputs / "input-context.json")),
            "sole_project_LEAN_PATH": str(args.inputs / "lean"), "generated": generated}


class Gate(original.Gate):
    def __init__(self,args,c):
        self.args,self.c=args,c
        self.cpu=min(os.sched_getaffinity(0))
        self.receipt={'schema':'p196-g1-two-target-local-result-v1','status':'RUNNING',
            'started_at_utc':utc(),'source_commit':None,'run_id':None,'run_attempt':None,
            'local_attempt_id':args.attempt_id,'manifest_sha256':args.expected_manifest,
            'runtime_receipt_sha256':args.expected_runtime_receipt,'native_scope_sha256':c['native_scope_sha256'],
            'preparation_task_id':PREPARATION_TASK,'preparation_event':6602,'preparation_claim_used_as_native_grant':False,
            'native_owner_agent_number':85,'mathematical_source_owners':['57','82'],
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
            'availability_map_sha256':MAP_SHA,'input_closure_sha256':CLOSURE_SHA,'accepted_c4_handoff_sha256':C4_HANDOFF_SHA,
            'accepted_core_source_sha256':'44bdde0a4a9cde25acc51b099a41d6da365889fa3406cd047c3466c7c47a458f',
            'accepted_core_object_sha256':'aab2a38136942f0ad5fbfaf536d67e8caffb975c8ee490d8f6cbd28bf374e58e',
            'canonical_gate':False,'canonical_ledger_mutations':False,'new_trace_sha256':None,
            'new_canonical_kernel_key':None,'p196_decided':False,'accepted_input_count':95,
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
                        audited_endpoint_count=3, project_dependency_input_count=95)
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
    for record in (c['priority_terminal_evidence'] or {}).get('files',{}).values():
        io.copy(read(io.member(args.packet,record['path'])),io.member(args.output,record['path']))
    save(args.output/"runtime-before.json",before)
    accepted = materialize_accepted(args,c)
    for target in c["targets"]:
        io.copy(read(io.member(args.packet,target["packet_source_path"])),io.member(args.inputs,target["source_path"]))
    save(args.inputs/"input-context.json",{"status":"EXACT_ACCEPTED95_INPUTS_READY",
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
