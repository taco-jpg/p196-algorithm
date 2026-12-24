#!/usr/bin/env python3
"""Copy/hash-only recovery of the candidate; no prepared program is executed."""
import ast,base64,binascii,difflib,gzip,hashlib,json,re,struct,tarfile
from pathlib import Path
HERE=Path('/home/agent/p196-r4-hosted-preparation')
PACKET=Path('/home/agent/p196-r4-input-packet1489')
RECOVERY=Path('/workspace/scratch/f8172274c9e7/fourth_recovery')
ROOT=HERE/'candidate'
CONTROL='research/ci/serotine5_rank_certificate'
PREFIX='research/checkpoints/serotine4-stationary-fourth-projection/input_packet1489'
FAILURE='research/checkpoints/serotine4-stationary-fourth-projection/native014_initial'
BASE='6e670dfbede3d4f83b70e86485af7454cd90fd1d'
CONTROLLER='fd81d910ea3572a2c408a3ffa12e1f1806f3dc1242e12449c3924a79e2f23516'
UTILITY='3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9'
WORKFLOW='.github/workflows/research-serotine5-rank-certificate.yml'
RESTORED=CONTROL+'/inputs/recovered'
TRANSPORTS=CONTROL+'/inputs/transports'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def binding(raw):return {'bytes':len(raw),'sha256':sha(raw),'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode('ascii')+b'\0'+raw).hexdigest()}
def write(path,raw):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as stream:stream.write(raw)
def write_json(path,value):write(path,(json.dumps(value,indent=2,sort_keys=True,ensure_ascii=True)+'\n').encode('ascii'))

def stored_transport(raw):
    encoded=bytearray.fromhex('1f8b08000000000000ff')
    offsets=range(0,len(raw),65535) if raw else (0,)
    for offset in offsets:
        block=raw[offset:offset+65535]
        encoded.append(1 if offset+len(block)==len(raw) else 0)
        encoded.extend(struct.pack('<HH',len(block),len(block)^0xffff))
        encoded.extend(block)
    encoded.extend(struct.pack('<II',binascii.crc32(raw)&0xffffffff,len(raw)&0xffffffff))
    result=base64.b64encode(encoded)+b'\n'
    assert gzip.decompress(base64.b64decode(result[:-1],validate=True))==raw
    return result
assert not ROOT.exists(),'Never overwrite a frozen candidate'
archive_path=PACKET/'p196-executor5-1489-inputs.tar.gz'
assert sha(archive_path.read_bytes())=='9c507f42510b6d8a0890ce2553401a3ffb5662103e6382a39947000210d6ade9'
packet_bytes=(PACKET/'INPUT_PACKET.json').read_bytes()
assert sha(packet_bytes)=='c8c2fc1fca6b87113d052a58485083339bb3ee677d59bb9da4fa81a6bc4e6d28'
packet=json.loads(packet_bytes)
index=json.loads((PACKET/'ARCHIVE_INDEX.json').read_bytes())
parts=json.loads((PACKET/'PARTS.json').read_bytes())
raw_members={}
with tarfile.open(archive_path,mode='r:gz') as archive:
    for member in archive.getmembers():
        assert member.isfile() and member.name not in raw_members and member.name in index['members']
        raw=archive.extractfile(member).read()
        assert {'bytes':len(raw),'sha256':sha(raw)}==index['members'][member.name]
        raw_members[member.name]=raw
assert set(raw_members)==set(index['members']) and len(raw_members)==295
assert raw_members['INPUT_PACKET.json']==packet_bytes
assert sha((HERE/'controller.py').read_bytes())==CONTROLLER
assert sha((HERE/'gate_utility.py').read_bytes())==UTILITY
assert sha((HERE/'original_workflow.yml').read_bytes())=='767755fbbd5ed02fe8197316a27e93e9ac7729863fde36b29d0da986837f80b3'
for name in ('controller.py','gate_utility.py','prepare_exact_inputs.py'):
    raw=(HERE/name).read_bytes()
    ast.parse(raw,filename=name)
    write(ROOT/CONTROL/name,raw)

prior={
 'schema':'p196.serotine5-six-original-source-prior-evidence.v1',
 'status':'PREPARED_INPUTS_ONLY_NO_NEW_ACCEPTANCE','sole_executor':5,'preparation_owner':4,
 'coordination':{'executor_confirmation':'Serotine1911','manager_assignment':'Serotine1913'},
 'base_commit':BASE,'source_checkpoint':packet['source_checkpoint'],
 'frozen_input_packet':{'prefix':PREFIX,'archive_sha256':sha(archive_path.read_bytes()),
  'manifest_sha256':sha(packet_bytes),'accepted_pairs':132,'sources_only':6,'endpoints':21},
 'actual014':{'status':'FAILED','module':packet['target_order'][0],
  'strict_build_exit_code':-9,'wall_timeout':True,'wall_seconds':59.90806602300108,
  'source_sha256':packet['targets'][packet['target_order'][0]]['source_sha256'],
  'output_object_produced':False,'raw_log_bytes':0,'replay_run':False,'imported_audit_run':False,
  'completed_targets':[],'unstarted':packet['target_order'][1:],'cause_inferred':False,
  'archive':FAILURE+'/slot014_initial-evidence.tar.gz',
  'archive_sha256':'de6f684b7ac037e28458b09d303003c80615e0677b336936e85f71e568c1814f',
  'index':FAILURE+'/ARCHIVE_INDEX.json','index_sha256':'c08ac665d7e03bc0f81d5f0016193c6acdd685e0fcbaad88f22e2d184cbeffbc',
  'review':FAILURE+'/INDEPENDENT_REVIEW.json','review_sha256':'b82629742d5971332407ed9925e71dae1944c8958ccbe65435fb808b8d884da5'},
 'earlier_first_three_observed_passes':{'objects_and_raw_evidence_lost_after_RAM_reset':True,
  'acceptance_restored':False,'status':'HISTORICAL_OBSERVATION_ONLY_NOT_USED_AS_ACCEPTANCE'},
 'frozen_packet_qualifications_unchanged':packet['qualifications'],
 'countermodel_additive_supplement':{
  'path':PREFIX+'/Countermodel_OriginalReceipt_f071c04e/COUNTERMODEL_PROVENANCE_SUPPLEMENT.json',
  'raw_receipt_sha256':'f071c04e177e5cc078109687b82bda48b000df11823cc4d59b507e7e397f8353',
  'effect':'Original compile/replay receipt and logs recovered for the exact tuple; frozen packet remains unchanged.',
  'separate_imported_audit_recovered':False,'new_native_actions':0,
  'other_three_raw_receipt_gaps_and_returning_manifest_gap_preserved':True},
 'd13_attribution':packet['d13_attribution'],
 'gate_metadata_semantics':{
  'immutable_controller_requires_new_mathematical_credit_true_for_proof_kind':True,
  'meaning_in_this_plan':'The gate flag marks a pending proof-target acceptance, not new original-result or authorship credit.',
  'OddCutMemory_kind':'proof','OddCutMemory_original_author':'d13',
  'OddCutMemory_original_result_credit':False,'OddCutMemory_new_authorship_credit':False,
  'qualification_required_when_reporting_gate_receipts':True},
 'new_target_objects_supplied':0,'native_runs_in_this_preparation':0,'p196_status':'UNDECIDED'}
write_json(ROOT/CONTROL/'inputs/prior-evidence.json',prior)
assert sha((ROOT/CONTROL/'inputs/prior-evidence.json').read_bytes())=='5c8125fc1ccfec5731fd3c95a0c64eccf5812881067c5049275dcc81575413d9'
input_files={RESTORED+'/'+name:binding(raw) for name,raw in raw_members.items()}
static_local={
 CONTROL+'/controller.py':ROOT/CONTROL/'controller.py',
 CONTROL+'/gate_utility.py':ROOT/CONTROL/'gate_utility.py',
 CONTROL+'/prepare_exact_inputs.py':ROOT/CONTROL/'prepare_exact_inputs.py',
 CONTROL+'/inputs/prior-evidence.json':ROOT/CONTROL/'inputs/prior-evidence.json',
 PREFIX+'/PARTS.json':PACKET/'PARTS.json',
 PREFIX+'/ARCHIVE_INDEX.json':PACKET/'ARCHIVE_INDEX.json',
 PREFIX+'/INPUT_PACKET.json':PACKET/'INPUT_PACKET.json',
 PREFIX+'/reassemble_intake.py':RECOVERY/'portable132_preparation/reassemble_intake.py',
 PREFIX+'/INTAKE_OBSERVED_REAL_PARTS_02.json':RECOVERY/'portable132_preparation/INTAKE_OBSERVED_REAL_PARTS_02.json',
 FAILURE+'/slot014_initial-evidence.tar.gz':RECOVERY/'evidence_snapshots/slot014_initial_0001/slot014_initial-evidence.tar.gz',
 FAILURE+'/ARCHIVE_INDEX.json':RECOVERY/'evidence_snapshots/slot014_initial_0001/ARCHIVE_INDEX.json',
 FAILURE+'/INDEPENDENT_REVIEW.json':RECOVERY/'ACTUAL014_FAILED_INTAKE_REVIEW.json'}
for name in ('COUNTERMODEL_PROVENANCE_SUPPLEMENT.json','countermodel.build03.json','countermodel.compile.log','countermodel.replay.log'):
    static_local[PREFIX+'/Countermodel_OriginalReceipt_f071c04e/'+name]=RECOVERY/'portable132_preparation/Countermodel_OriginalReceipt_f071c04e'/name
for name,path in static_local.items():input_files[name]=binding(path.read_bytes())
for part in parts['parts']:
    input_files[PREFIX+'/'+part['name']]={'bytes':part['bytes'],'sha256':part['sha256'],'git_blob':part['git_blob_sha1']}

accepted={}
transport_bytes=0
for name,record in packet['modules'].items():
    actual=packet['actual_pair_bindings'][name]
    source,obj=actual['source']['path'],actual['object']['path']
    assert sha(raw_members[source])==record['source_sha256']==actual['source']['sha256']
    assert sha(raw_members[obj])==record['object_sha256']==actual['object']['sha256']
    actual_imports=re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',raw_members[source].decode(),re.M)
    assert actual_imports==record['imports']
    assert all(dep in packet['modules'] for dep in actual_imports if dep.startswith('P196.'))
    transport=stored_transport(raw_members[obj])
    target=TRANSPORTS+'/'+name.replace('.','/')+'.olean.gz.b64'
    tb=binding(transport)
    input_files[target]=tb
    transport_bytes+=len(transport)
    accepted[name]=dict(record,source=source,object=obj,source_file=RESTORED+'/'+source,
        source_bytes=len(raw_members[source]),source_git_blob=binding(raw_members[source])['git_blob'],
        object_bytes=len(raw_members[obj]),object_transport=target,object_encoding='gzip-base64',
        object_transport_sha256=tb['sha256'],object_transport_git_blob=tb['git_blob'])
targets={}
ready=set(accepted)
for name in packet['target_order']:
    original=packet['targets'][name]
    raw=raw_members[original['source']]
    assert sha(raw)==original['source_sha256'] and binding(raw)['git_blob']==original['source_git_blob']
    assert all(dep in ready for dep in original['imports'] if dep.startswith('P196.'))
    assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',raw.decode(),re.M)==original['imports']
    namespace=name.removeprefix('P196.')
    assert re.findall(r'^namespace ([A-Za-z0-9_.]+)\s*$',raw.decode(),re.M)==[namespace]
    printed=re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',raw.decode(),re.M)
    assert [namespace+'.'+endpoint for endpoint in printed]==original['endpoints']
    assert not re.search(rb'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',raw)
    targets[name]=dict(original,source_file=RESTORED+'/'+original['source'],
        object='lib/'+name.replace('.','/')+'.olean',kind='proof',new_mathematical_credit=True,
        gate_flag_semantics='Pending proof-target acceptance only; not original-result/authorship credit.')
    if name.endswith('.OddCutMemory'):
        targets[name].update(original_author='d13',original_result_credit=False,new_authorship_credit=False)
    ready.add(name)
    write(HERE/'source_snapshots_for_review'/(name.rsplit('.',1)[-1]+'.lean.txt'),raw)
assert len(accepted)==132 and len(targets)==6
assert sum(len(b['endpoints']) for b in targets.values())==21
generated=sorted([RESTORED+'/'+n for n in raw_members]+[b['object_transport'] for b in accepted.values()])
assert len(generated)==len(set(generated))==427
plan={
 'schema':'p196.serotine5.exact-six-original-sources.v1',
 'status':'PREPARED_UNRUN_NO_NEW_ACCEPTANCE','branch':'research/serotine5-rank-certificate',
 'base_commit':BASE,'required_candidate_parent_count':1,'control_path':CONTROL,
 'controller_sha256':CONTROLLER,'utility_path':CONTROL+'/gate_utility.py','utility_sha256':UTILITY,
 'gate_wall_budget_seconds':6000,
 'limits':{'cpu_affinity_count':1,'threads':1,'address_space_bytes':8*1024**3,
  'proof_action_cpu_seconds':1200,'proof_action_wall_seconds':1210,'workflow_attempt_must_equal':1},
 'runtime':{'compiler_sha256':'92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023',
  'checker_sha256':'4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9',
  'checker_commit':'e11f65c651edd58d68ba260015d2bfde5102cd7f','toolchain':'leanprover/lean4:v4.19.0'},
 'scope':{'accepted_inputs':132,'pending_new_targets':6,'endpoints':21,
  'existing_pairs_compile_or_replay':False,'graph_generation':False,
  'OddBlocks_or_OddSource_included':False,'p196_status':'UNDECIDED'},
 'budget_note':{'module_admission_reserve_seconds':4590,'verification_step_minutes':110,
  'workflow_job_minutes':150,'all_step_timeout_minutes_sum':150,
  'unmodified_behavior':'If elapsed+4590 exceeds6000 at a module boundary, preserve a partial prefix and stop with paused status. No guarantee of six completions.'},
 'original_intake_sha256':'1d91503f64e17e0995e380245a6bf77b67a89a543f15d952eba2d180a4e1aa1e',
 'input_binding_note':'Controller path/transport adapters derived from exact packet bytes; original intake fields and qualifications remain unchanged in restored INPUT_PACKET.json and intake_with_paths.json.',
 'source_checkpoint':packet['source_checkpoint'],'accepted_modules':accepted,
 'target_order':packet['target_order'],'targets':targets,
 'd13_attribution':packet['d13_attribution'],'gate_metadata_semantics':prior['gate_metadata_semantics'],
 'prior_evidence':CONTROL+'/inputs/prior-evidence.json',
 'bootstrap':{'script':CONTROL+'/prepare_exact_inputs.py','packet_directory':PREFIX,
  'reassembler':PREFIX+'/reassemble_intake.py',
  'reassembler_sha256':'aabf99cf5a28e2501be50ebd8f26295af8730d0bff3f543bea898a4ffd2e0ed8',
  'restored_directory':RESTORED,'transport_directory':TRANSPORTS,
  'archive_members':sorted(raw_members),'generated_input_files':generated,
  'transport_encoding':{'format':'gzip-base64','gzip_header_hex':'1f8b08000000000000ff',
   'deflate':'stored blocks of at most65535 bytes, little-endian LEN/NLEN and exact final flag',
   'trailer':'CRC32 and input size modulo2^32, both little-endian',
   'base64':'standard alphabet, unwrapped, exactly one final LF',
   'compression_library_used_for_encoding':False,'decode_round_trip_required':True}},
 'input_files':dict(sorted(input_files.items())),
 'manifest_trust_chain':'Workflow PINS_SHA256 binds this plan. This plan binds every executable and static/generated input except itself and the workflow; the candidate manifest binds both without a self-hash cycle.'}
write_json(ROOT/CONTROL/'source_pins.json',plan)
pins_sha=sha((ROOT/CONTROL/'source_pins.json').read_bytes())
assert pins_sha=='7605e944a7837edb8c5804792b8737b7a61edc6d11bbbc84b7e4ee6ff747957a'
workflow=(HERE/'original_workflow.yml').read_text()
workflow=workflow.replace('timeout-minutes: 330','timeout-minutes: 150',1)
workflow=workflow.replace('PINS_SHA256: 06f061b968e8d995d717875ee7b4ea6075862cd55e1007d7f3b2090bba4d01b5','PINS_SHA256: '+pins_sha,1)
workflow=workflow.replace('- uses: actions/checkout@v4\n        timeout-minutes: 5','- uses: actions/checkout@v4\n        timeout-minutes: 3',1)
needle="          assert hashlib.sha256(runner.read_bytes()).hexdigest()==plan['controller_sha256']\n"
assert workflow.count(needle)==1
workflow=workflow.replace(needle,needle+
 "          bootstrap=Path(plan['bootstrap']['script'])\n"+
 "          binding=plan['input_files'][bootstrap.as_posix()]\n"+
 "          assert len(bootstrap.read_bytes())==binding['bytes'] and hashlib.sha256(bootstrap.read_bytes()).hexdigest()==binding['sha256']\n",1)
needle='          python3 research/ci/serotine5_rank_certificate/controller.py --prepare-only'
assert workflow.count(needle)==1
workflow=workflow.replace(needle,
 '          python3 -I -B research/ci/serotine5_rank_certificate/prepare_exact_inputs.py --expected-pins-sha256 "$PINS_SHA256" --report-directory "$RUNNER_TEMP/serotine5-input-bootstrap"\n'+needle,1)
workflow=workflow.replace('- name: Install the pinned Lean release\n        timeout-minutes: 10','- name: Install the pinned Lean release\n        timeout-minutes: 8',1)
workflow=workflow.replace('- name: Restore official checker cache\n        timeout-minutes: 5','- name: Restore official checker cache\n        timeout-minutes: 2',1)
workflow=workflow.replace('id: runtime_bind\n        timeout-minutes: 15','id: runtime_bind\n        timeout-minutes: 12',1)
workflow=workflow.replace('timeout-minutes: 275','timeout-minutes: 110',1)
workflow=workflow.replace("if: always()\n        timeout-minutes: 15","if: always()\n        timeout-minutes: 8",1)
workflow=workflow.replace('          path: ${{ runner.temp }}/serotine5-rank-certificate/\n',
 '          path: |\n            ${{ runner.temp }}/serotine5-rank-certificate/\n            ${{ runner.temp }}/serotine5-input-bootstrap/\n',1)
workflow=workflow.replace('      - name: Preserve the already bound official checker cache\n',
 '      - name: Preserve the already bound official checker cache\n        timeout-minutes: 2\n',1)
assert sha(workflow.encode())=='a183d024dfca9350999f8d542302ab6de69bd541333ed64b96267a949bde08e5'
write(ROOT/WORKFLOW,workflow.encode())
diff=''.join(difflib.unified_diff((HERE/'original_workflow.yml').read_text().splitlines(True),
 workflow.splitlines(True),fromfile='a/'+WORKFLOW,tofile='b/'+WORKFLOW))
write(HERE/'WORKFLOW_DIFF.patch',diff.encode())
write(HERE/'CONTROL_DIFF.patch',b'')

candidate_files={p.relative_to(ROOT).as_posix():binding(p.read_bytes()) for p in sorted(ROOT.rglob('*')) if p.is_file()}
manifest={'schema':'p196.serotine5-six-target-candidate-files.v1','status':'PREPARED_UNRUN',
 'base_commit':BASE,'branch':plan['branch'],'required_commit_parents':[BASE],
 'new_or_changed_paths':[WORKFLOW,CONTROL+'/source_pins.json',CONTROL+'/prepare_exact_inputs.py',CONTROL+'/inputs/prior-evidence.json'],
 'byte_identical_control_paths':[CONTROL+'/controller.py',CONTROL+'/gate_utility.py'],
 'files':candidate_files,'large_input_transports_for_publication':False,'dynamic_files_not_in_candidate':generated}
write_json(HERE/'CANDIDATE_FILES.json',manifest)
assert sha((HERE/'CANDIDATE_FILES.json').read_bytes())=='a1ef6b9ec9a6a7c1e2bb55db7ad8b24b1cd8b8d5455d4c94e9c17963b68dbcdc'
report={
 'schema':'p196.serotine5-six-target-static-preparation.v1','status':'READY_FOR_INDEPENDENT_SOURCE_REVIEW_NOT_EXECUTED',
 'base_commit':BASE,'branch':plan['branch'],'candidate_files':candidate_files,
 'accepted_pairs':132,'source_targets':6,'endpoints':21,
 'archive_members_read_and_hash_bound':295,'project_import_closure_checked':True,
 'deterministic_transports_computed_and_round_trip_checked_in_memory':132,
 'transport_bytes_if_materialized':transport_bytes,'transport_files_materialized':0,
 'native_calls':0,'compiler_calls':0,'checker_calls':0,'mock_calls':0,
 'controller_invocations':0,'reassembler_invocations':0,'bootstrap_invocations':0,
 'controller_or_gate_imports':0,'candidate_publications':0,'refs_activated':0,
 'source_modifications':0,'controller_modifications':0,'gate_utility_modifications':0,
 'all_dynamic_inputs_bound':True,'input_file_bindings':len(input_files),'dynamic_input_file_bindings':len(generated),
 'validation_performed':'Actual packet byte reads, hashes, import/endpoint header checks, transport encoding/decoding, and Python AST parsing only. No prepared program was executed or imported.',
 'preserved_preparation_failure':{'path':'assembly_failure01/candidate_assembly.log',
  'sha256':'4578e6884bfab729628c6657a4e9f28969c58204ba81a843b8a16ea1404f2f34',
  'cause':'The assembly-only endpoint header check initially omitted the existing Lean namespace prefix.',
  'repair':'Require the exact original namespace and qualify the printed endpoint names before comparison; no source or endpoint edits.'},
 'historical_evidence':prior,
 'limitations':['Bootstrap and original controller prepare-only have not been run by this preparation.',
  'The unchanged4590s admission reserve may yield a partial prefix under a6000s gate budget.',
  'Gate credit flag requires the explicit d13 qualification supplied in plan/prior-evidence/README.',
  'Original frozen receipt gaps and missing returning manifest remain qualified; Countermodel supplement is additive.',
  'A GitHub tree read failed with Transport closed; no tree result was used. Exact published paths supplied by root.']}
write_json(HERE/'PREPARATION_REPORT.json',report)
assert sha((HERE/'PREPARATION_REPORT.json').read_bytes())=='9b7679d3ad9da55f8a0883e0b3305b93cf8653a1630d3210b4856165eb3d22ea'
print(json.dumps({'status':report['status'],'candidate_files':len(candidate_files),'source_pins_sha256':pins_sha,
 'input_bindings':len(input_files),'generated_bindings':len(generated),'transport_bytes':transport_bytes,'native_calls':0},indent=2))
