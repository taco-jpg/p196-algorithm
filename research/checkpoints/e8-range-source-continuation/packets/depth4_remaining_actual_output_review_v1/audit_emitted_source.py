#!/usr/bin/env python3
"""Independent read-only source/metadata audit; never import the emitter or Lean."""
from pathlib import Path, PurePosixPath
import hashlib
import json
import re
import stat

N = Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
O = N / 'generated/depth4_remaining_sources_v1'
T = N / 'tooling/depth4_remaining_sources_v1'
R = Path(__file__).resolve().parent
INV = N / 'tooling/depth4_remaining_emission_v1'
PENDING = 'UNCOMPILED_PENDING_ORIGINAL_STRICT_KERNEL_GATE'
PARAM = 'NeutralNineCap.EightBulkDepthChainProduction.D2Inverse'
PRED = 'NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4'
IMPORTS = ['P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4',
           'P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained']
OPTIONS = ['set_option autoImplicit false', 'set_option Elab.async false',
           'set_option maxHeartbeats 12000000', 'set_option maxRecDepth 1000']
RECEIPT_SHA = 'c07e6da60b6f3ee3c4c84b9866b0879794587daa4a3f5a78ace48ed778fd9e00'
SPEC_SHA = 'effbf29535ce48e013ca3d921b640b388ea32addba356b547f6a14d1f3eb8da8'
EMITTER_SHA = 'bd38e004f689dbdbb82e80b52d5d794c93f7f4e88a32468847833f986701de3f'
FIRST_SHA = 'f9a777a7e4f4f267802cb811d9505d1bbff99b8a22a03401545d1c168017f2e1'
PEER_SHA = '132e7729a400c79298aa6d3346a4c530407c91ebdc369a1cf0d40b2b6c3ac6e2'

def sha(b):
    return hashlib.sha256(b).hexdigest()

def data(p):
    assert stat.S_ISREG(p.lstat().st_mode) and not p.is_symlink(), str(p)
    return p.read_bytes()

def obj(p):
    return json.loads(data(p))

def pin(p):
    b = data(p)
    return {'path': str(p), 'sha256': sha(b), 'bytes': len(b)}

def jwrite(p, value):
    b = (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    with p.open('xb') as f:
        f.write(b)
    assert data(p) == b
    return pin(p)

def match(pattern, text):
    m = re.fullmatch(pattern, text)
    assert m is not None, text
    return m

if not __debug__:
    raise RuntimeError('Optimized Python is not allowed for this static audit')

receipt = obj(O / 'GENERATION_RECEIPT.json')
assert sha(data(O / 'GENERATION_RECEIPT.json')) == RECEIPT_SHA
assert receipt['status'] == 'SOURCE_EMISSION_PASS_NO_PROOF_EXECUTION'
spec = obj(T / 'INPUT_SPEC.json')
assert sha(data(T / 'INPUT_SPEC.json')) == SPEC_SHA
assert sha(data(T / 'emit_remaining_d4_sources.py')) == EMITTER_SHA
peer = N / 'tooling/depth4_remaining_emitter_review_v1/source_review.spatial_cap_search.json'
assert sha(data(peer)) == PEER_SHA

# Exact file membership and byte identities, including the receipt that cannot list itself.
members = receipt['generated_members']
assert len(members) == 256
listed = {}
member_checks = []
for record in members:
    name = record['path']
    q = PurePosixPath(name)
    assert not q.is_absolute() and q.as_posix() == name
    assert all(x not in ('', '.', '..') for x in q.parts)
    assert name not in listed
    p = O / name
    assert p.resolve().is_relative_to(O.resolve())
    b = data(p)
    assert len(b) == record['bytes'] and sha(b) == record['sha256'], name
    listed[name] = record
    member_checks.append(record)
actual = set()
for p in O.rglob('*'):
    mode = p.lstat().st_mode
    assert not p.is_symlink()
    if stat.S_ISDIR(mode):
        continue
    assert stat.S_ISREG(mode)
    actual.add(p.relative_to(O).as_posix())
assert actual == set(listed) | {'GENERATION_RECEIPT.json'}
assert not any(x.endswith(('.olean', '.ilean')) for x in actual)

manifest = obj(O / 'sources/manifest.json')
plans = obj(O / 'metadata/source_plan_records.json')
audits = obj(O / 'metadata/EXPANDED_ENDPOINT_AUDIT.json')
prior = obj(O / 'metadata/PRIOR_RANGE_BINDING.json')
status = obj(O / 'STATUS.json')
started = obj(O / 'GENERATION_STARTED.json')
assert len(manifest['new_blocks']) == len(plans) == len(audits) == 231
assert manifest['status'] == status['status'] == PENDING
assert manifest['domain'] == spec['domain'] == prior['domain'] == 237443
assert spec['gap'] == manifest['new_gap'] == prior['new_gap'] == [1088, 237443]
assert spec['bounds'] == {
    'modules': 231, 'new_indices': 236355, 'private_decisions': 924, 'joins': 693,
    'maximum_indices_per_decision': 256, 'maximum_indices_per_module': 1024,
    'maximum_private_decisions_per_module': 4, 'maximum_balanced_join_depth': 2,
    'maximum_source_bytes': 4096}
assert spec['parameter'] == manifest['public_parameter'] == PARAM
assert spec['predicate'] == PRED and spec['options'] == OPTIONS
assert receipt['output'] == started['output'] == str(O)
assert receipt['producer_sha256'] == started['producer_sha256'] == manifest['producer_sha256'] == EMITTER_SHA
assert receipt['spec_sha256'] == started['spec_sha256'] == manifest['spec_sha256'] == SPEC_SHA
assert data(O / 'provenance/INPUT_SPEC.json') == data(T / 'INPUT_SPEC.json')
assert data(O / 'provenance/emit_remaining_d4_sources.py') == data(T / 'emit_remaining_d4_sources.py')

# Source/API input pins only; do not open any imported object bytes.
input_checks = []
assert len(spec['inputs']) == 17
for key, record in spec['inputs'].items():
    p = Path(record['path'])
    b = data(p)
    assert len(b) == record['bytes'] and sha(b) == record['sha256'], key
    assert receipt['original_input_pins'][key] == record['sha256']
    suffix = '.lean' if p.suffix == '.lean' else '.json'
    copied = O / 'provenance' / (key + suffix)
    assert data(copied) == b, key
    input_checks.append({'key': key, 'original': pin(p), 'copied': pin(copied)})
accepted_map = obj(Path(spec['inputs']['accepted_map']['path']))
accepted_receipt = obj(Path(spec['inputs']['accepted_receipt']['path']))
assert len(accepted_map) == accepted_receipt['pairs'] == spec['accepted_input_pairs'] == 316
assert accepted_receipt['modules_sha256'] == spec['inputs']['accepted_map']['sha256']
assert accepted_receipt['source_plan_sha256'] == spec['inputs']['accepted_input_plan']['sha256']
assert accepted_receipt['status'] == 'EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION'
api_modules = {
    'packed_api': 'P196.PackedRankData',
    'accepted_depth3_api': 'P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3',
    'd2_api': 'P196.NeutralNineCap.EightBulkDepthTwoProduction',
    'retained_api': 'P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained',
    'accepted256_template': 'P196.NeutralNineCap.DepthChainProduction.Depth3.Source000064Count000256'}
api_bindings = []
for key, module in api_modules.items():
    entry = accepted_map[module]
    assert entry['source_sha256'] == spec['inputs'][key]['sha256']
    api_bindings.append({'module': module, 'source_sha256': entry['source_sha256'],
        'object_sha256': entry['object_sha256'], 'endpoints': entry['endpoints'],
        'original_target_receipt_sha256': entry['provenance']['target_receipt_sha256']})
for module, digest in spec['pending_D4_dependencies'].items():
    assert module not in accepted_map
    assert manifest['pending_D4_dependencies'][module] == digest
assert spec['pending_D4_dependencies_accepted'] is False
assert manifest['pending_D4_dependencies_accepted'] is False
assert status['pending_D4_dependencies_accepted'] is False

# All prior ranges are metadata-only and are excluded from new emission.
assert spec['accepted_D4_ranges'] == prior['accepted_D4_ranges'] == []
assert spec['prepared_D4_ranges'] == prior['prepared_ranges'] == [[0, 64], [64, 1024]]
assert len(manifest['prior_prepared_blocks']) == 2
for record, start, count, key in zip(manifest['prior_prepared_blocks'], [0,64], [64,1024],
                                    ['prepared64_source','prepared1024_source']):
    assert record['start'] == start and record['count'] == count
    assert record['status'] == PENDING and record['accepted'] is False
    assert record['object_sha256'] is None and record['accepted_receipt_sha256'] is None
    assert record['source_sha256'] == spec['inputs'][key]['sha256']
    assert record['bytes'] == spec['inputs'][key]['bytes']
    assert record['module'] not in accepted_map
assert manifest['prior_prepared_indices'] == prior['prepared_indices'] == status['prepared_prior_D4_indices'] == 1088
assert manifest['prior_accepted_D4_indices'] == prior['accepted_D4_indices'] == status['accepted_earlier_D4_indices'] == 0
assert manifest['prior_prepared_blocks_accepted'] is False
assert prior['prepared_ranges_accepted'] is False and spec['prepared_D4_ranges_accepted'] is False
assert manifest['accepted_sources_reemitted'] is False

# Parse each entire source into the exact small declaration grammar, then check typed intervals.
# These regexes inspect existing source; they do not emit Lean or evaluate rangeCheck.
check_pattern = (
    r'private theorem (checked_[0-3]) \(hI : D2Inverse\) :\n'
    r'    rangeCheck \(sourceCheck4 hI\) ([0-9]+) ([0-9]+)=true := by\n'
    r'  change rangeCheck \(sourceCheck4\n'
    r'    \(NeutralNineCap\.EightBulkDepthTwoProduction\.all_retained_inverse\n'
    r'      NeutralNineCap\.RangeAssemblies\.DepthTwoRetained\.full_range\)\) ([0-9]+) ([0-9]+) = true\n'
    r'  decide \+kernel')
half_pattern = (
    r'private theorem (left_half|right_half) \(hI : D2Inverse\) :\n'
    r'    ValidRange \(sourceCheck4 hI\) ([0-9]+) ([0-9]+) :=\n'
    r'  ValidRange\.join \(sourceCheck4 hI\) ([0-9]+) ([0-9]+) ([0-9]+)\n'
    r'    \(rangeCheck_sound _ _ _ \((checked_[0-3]) hI\)\)\n'
    r'    \(rangeCheck_sound _ _ _ \((checked_[0-3]) hI\)\)')
valid_pattern = (
    r'theorem valid \(hI : D2Inverse\) : ValidRange \(sourceCheck4 hI\) ([0-9]+) ([0-9]+) :=\n'
    r'  ValidRange\.join \(sourceCheck4 hI\) ([0-9]+) ([0-9]+) ([0-9]+) \(left_half hI\) \(right_half hI\)')
scope = obj(Path(spec['inputs']['prototype_scope']['path']))
assert len(scope['partition']) == 231
assert scope['accepted_D4_indices'] == 0 and scope['prior_prepared_ranges_accepted'] is False
assert scope['future_gap'] == [1088,237443]
assert scope['prototype_sha256'] == FIRST_SHA
source_checks = []
source_paths = set()
source_modules = set()
total_bytes = 0
for ordinal, (block, plan, audit, old_range) in enumerate(zip(manifest['new_blocks'],plans,audits,scope['partition'])):
    start = 1088 + 1024 * ordinal
    count = min(1024, 237443-start)
    assert 1 <= count <= 1024
    module = f'P196.NeutralNineCap.DepthChainProduction.Depth4.Source{start:06d}Count{count:06d}'
    namespace = module.removeprefix('P196.')
    relative = module.replace('.', '/') + '.lean'
    assert module not in source_modules and relative not in source_paths
    assert module not in accepted_map
    source_modules.add(module); source_paths.add(relative)
    p = O / 'sources' / relative
    b = data(p); text = b.decode('utf-8'); chunks = text.strip().split('\n\n')
    assert len(chunks) == 12, (module,len(chunks))
    assert chunks[0].splitlines() == ['import '+x for x in IMPORTS]
    prefix = 'Four' if ordinal == 0 else 'Bounded'
    assert chunks[1] == (
        f'/-! {prefix} fresh private depth-four certificates joined into one interval.\n'
        'The public D2 inverse parameter and exact production predicate are preserved.\n'
        'This source remains uncompiled until its original native acceptance gate. -/\n'
        f'namespace {namespace}')
    assert chunks[2] == 'open P196.PackedRankData\nopen NeutralNineCap.EightBulkDepthChainProduction'
    assert chunks[3].splitlines() == OPTIONS
    intervals = []
    checks = {}
    for i, paragraph in enumerate(chunks[4:8]):
        m = match(check_pattern, paragraph)
        name, lo, size, closed_lo, closed_size = m.groups()
        lo,size,closed_lo,closed_size = map(int,[lo,size,closed_lo,closed_size])
        assert name == 'checked_'+str(i)
        expected_start = start + 256*i
        expected_count = min(256,start+count-expected_start)
        assert (lo,size) == (closed_lo,closed_size) == (expected_start,expected_count)
        assert 0 < size <= 256 and 1088 <= lo < lo+size <= 237443
        checks[name] = (lo,size)
        intervals.append({'start':lo,'count':size})
    joins = []
    halves = {}
    for i, paragraph in enumerate(chunks[8:10]):
        m = match(half_pattern,paragraph)
        name,lo,size,jstart,left,right,lname,rname = m.groups()
        lo,size,jstart,left,right = map(int,[lo,size,jstart,left,right])
        assert name == ['left_half','right_half'][i]
        assert (lname,rname) == (f'checked_{2*i}',f'checked_{2*i+1}')
        assert (lo,size) == (jstart,left+right)
        assert checks[lname] == (lo,left) and checks[rname] == (lo+left,right)
        halves[name] = (lo,size)
        joins.append({'name':name,'start':lo,'count':size,'left_count':left,'right_count':right,'same_hI':True})
    m = match(valid_pattern,chunks[10])
    lo,size,jstart,left,right = map(int,m.groups())
    assert (lo,size) == (jstart,left+right) == (start,count)
    assert halves['left_half'] == (start,left) and halves['right_half'] == (start+left,right)
    joins.append({'name':'valid','start':start,'count':count,'left_count':left,'right_count':right,'same_hI':True})
    assert chunks[11] == f'#print axioms valid\nend {namespace}'
    assert text.endswith('\n') and len(b) <= 4096
    assert len(intervals) == 4 and sum(x['count'] for x in intervals) == count
    expanded = f'forall hI : {PARAM}, forall i : Nat, {start} <= i -> i < {start} + {count} -> {PRED} hI i = true'
    public_type = f'forall hI : {PARAM}, P196.PackedRankData.ValidRange ({PRED} hI) {start} {count}'
    assert block['ordinal'] == ordinal and block['start'] == start and block['count'] == count
    assert block['kind'] == 'source' and block['depth'] == 4
    assert block['module'] == module and block['path'] == relative
    assert block['source_sha256'] == sha(b) and block['bytes'] == len(b)
    assert block['imports'] == IMPORTS and block['options'] == OPTIONS
    assert block['parameter'] == PARAM and block['theorem'] == namespace+'.valid'
    assert block['private_intervals'] == intervals and block['private_decision_count'] == 4
    assert block['balanced_join_count'] == 3 and block['expanded_public_type'] == expanded
    assert block['status'] == PENDING and block['object_sha256'] is None and block['accepted_receipt_sha256'] is None
    assert block['first_prototype_copied_exactly'] is (ordinal == 0)
    assert old_range == {'start':start,'count':count,'end':start+count,'private_checks':intervals}
    assert plan['module'] == module and plan['path'] == 'research/checkpoints/e8-prefix-certificate-recovery/sources/'+relative
    assert plan['sha256'] == sha(b) and plan['bytes'] == len(b) and plan['imports'] == IMPORTS
    assert plan['endpoints'] == [namespace+'.valid']
    assert plan['range'] == {'kind':'source','depth':4,'start':start,'count':count,'parameter':PARAM}
    assert plan['private_intervals'] == intervals
    assert plan['classification'] == 'NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE'
    assert plan['new_mathematical_credit'] is True  # Prospective gate target kind, not actual acceptance.
    assert plan['source_scope'] == ('At most four private decisions of at most256 indices; each retains hI and changes only its proof argument to the accepted closed D2Inverse before decide +kernel. Balanced accepted joins use the same hI. One valid endpoint; no whole-depth or HeadRigid7 assertion.')
    assert audit['module'] == module and audit['public_endpoint'] == namespace+'.valid'
    assert audit['parameter'] == PARAM and audit['public_type'] == public_type and audit['expanded_public_type'] == expanded
    assert audit['joins'] == joins and audit['status'] == PENDING
    assert audit['new_predicate_evaluations_during_generation'] == 0
    assert audit['private_checks'] == [dict(name='checked_'+str(i),start=x['start'],count=x['count'],
        closed_inverse_before_decide=True,public_parameter_preserved=True) for i,x in enumerate(intervals)]
    total_bytes += len(b)
    source_checks.append({'ordinal':ordinal,'module':module,'source_sha256':sha(b),'bytes':len(b),
        'start':start,'count':count,'end':start+count,'public_endpoint':namespace+'.valid',
        'expanded_public_type':expanded,'private_checks':intervals,'joins':joins,
        'whole_source_grammar_checked':True,'same_hI_and_closed_inverse_checked':True,
        'accepted':False,'proof_execution':False})

assert len(source_paths) == 231
assert {x.removeprefix('sources/') for x in actual if x.startswith('sources/') and x.endswith('.lean')} == source_paths
assert data(O/'sources'/manifest['new_blocks'][0]['path']) == data(Path(spec['inputs']['first_source']['path']))
assert sha(data(O/'sources'/manifest['new_blocks'][0]['path'])) == FIRST_SHA
assert total_bytes == receipt['source_bytes'] == 592414
assert sum(x['count'] for x in source_checks) == receipt['new_indices'] == manifest['new_indices'] == 236355
assert receipt['private_decisions'] == manifest['private_decisions'] == status['private_decisions'] == 924
assert receipt['balanced_joins'] == manifest['balanced_joins'] == status['joins'] == 693
assert all(a['end'] == b['start'] for a,b in zip(source_checks,source_checks[1:]))
assert source_checks[0]['start'] == 1088 and source_checks[-1]['end'] == 237443
assert manifest['metadata_partition_covers_domain'] is True and manifest['metadata_partition_is_not_a_proof'] is True

for key in ['HeadRigid7_proved','full_range_assembly_generated','native9_success_assumed']:
    assert receipt[key] is False and status[key] is False
assert manifest['HeadRigid7_claimed'] is False and manifest['full_range_assembly_included'] is False
assert manifest['P196_status'] == status['P196_status'] == 'UNDECIDED'
assert manifest['proofs_or_predicates_executed'] is False
for key in ['emitter_graph_queries','emitter_intake_calls','emitter_predicate_evaluations','emitter_proof_calls',
            'emitter_subprocess_or_network_calls','repo_or_workflow_mutations']:
    assert receipt[key] == 0
for key in ['checker_calls','compiler_calls','graph_queries','intake_calls','predicate_evaluations','source_repo_mutations']:
    assert status[key] == 0
assert status['gate_staged'] is False

# Original invocation, stdout, stderr and generation receipt remain exactly bound.
inv = obj(INV/'INVOCATION.json'); inv_started = obj(INV/'INVOCATION_STARTED.json')
assert inv['exit_code'] == 0 and inv['status'] == 'COMPLETED'
assert inv['seconds'] == 0.5708956210000906
assert inv['generation_receipt_sha256'] == RECEIPT_SHA and inv['generation_receipt_bytes'] == 57638
assert inv['source_sha256'] == EMITTER_SHA and inv['spec_sha256'] == SPEC_SHA
assert inv['independent_review_sha256'] == PEER_SHA
assert inv['native10_scope_changed'] is False and inv['future_D4_dependencies_uncompiled'] is True
assert inv['proof_or_predicate_calls'] == 0
assert inv['argv'] == ['python3',str(T/'emit_remaining_d4_sources.py'),'--spec',str(T/'INPUT_SPEC.json'),
                       '--spec-sha256',SPEC_SHA,'--output',str(O)]
for key,value in inv_started.items():
    if key != 'status':
        assert inv[key] == value
assert sha(data(INV/'stdout.log')) == inv['stdout_sha256']
assert sha(data(INV/'stderr.log')) == inv['stderr_sha256'] and data(INV/'stderr.log') == b''
stdout = json.loads(data(INV/'stdout.log'))
assert stdout == {'decisions':924,'indices':236355,'joins':693,'modules':231,'output':str(O),
                  'receipt_sha256':RECEIPT_SHA,'status':'SOURCE_EMISSION_PASS_NO_PROOF_EXECUTION'}

# A final readback detects changes to any original member during this audit.
for record in members:
    b = data(O/record['path'])
    assert sha(b) == record['sha256'] and len(b) == record['bytes']
assert sha(data(O/'GENERATION_RECEIPT.json')) == RECEIPT_SHA

result = {
    'schema':'e8-depth4-remaining-actual-source-output-static-review-v1',
    'status':'PASS_ACTUAL_SOURCE_EMISSION_AND_METADATA_ONLY_NO_KERNEL_ACCEPTANCE',
    'reviewer':'periodic_gluing', 'auditor_source':pin(Path(__file__).resolve()),
    'output_directory':str(O), 'actual_generation_receipt':pin(O/'GENERATION_RECEIPT.json'),
    'actual_invocation':pin(INV/'INVOCATION.json'), 'actual_stdout':pin(INV/'stdout.log'),
    'actual_stderr':pin(INV/'stderr.log'), 'producer':pin(T/'emit_remaining_d4_sources.py'),
    'specification':pin(T/'INPUT_SPEC.json'), 'independent_producer_source_review':pin(peer),
    'source_manifest':pin(O/'sources/manifest.json'), 'source_plan_records':pin(O/'metadata/source_plan_records.json'),
    'expanded_endpoint_audit':pin(O/'metadata/EXPANDED_ENDPOINT_AUDIT.json'),
    'packet_members_checked':257,'receipt_listed_payload_members':256,
    'all_member_sha256_and_lengths_match':True,'exact_membership_and_no_special_files':True,
    'unchanged_provenance_input_checks':input_checks,'accepted_api_metadata_bindings':api_bindings,
    'inherited_object_bytes_opened':0,'source_modules':231,'source_bytes':total_bytes,
    'new_interval':[1088,237443],'new_indices':236355,'private_checks':924,'balanced_joins':693,
    'maximum_decision_count':256,'maximum_module_count':1024,'maximum_join_depth':2,
    'final_tail':[236608,835],'final_private_tail':[237376,67],
    'first_prototype_exact':True,'prepared_ranges_excluded':[[0,64],[64,1024]],
    'prepared_ranges_accepted':False,'accepted_D4_indices':0,
    'pending_D4_dependencies':spec['pending_D4_dependencies'],'pending_dependencies_accepted':False,
    'all_sources':source_checks,'all_original_members':member_checks,
    'prospective_credit_field_interpretation':'new_mathematical_credit is a future target classification only; every source has pending status and no object or accepted receipt.',
    'public_hI_preserved':True,'closed_inverse_matches_accepted_D2_api':True,
    'complete_source_grammar_and_typed_joins_checked':True,
    'expanded_endpoint_abi_checked':True,'unrecognized_code_fragments':0,
    'kernel_acceptance_claimed':False,'HeadRigid7_claimed':False,'P196_status':'UNDECIDED',
    'this_review_execution':{'source_metadata_auditor':1,'emitter_invocations':0,'producer_imports':0,
       'lean_or_checker_calls':0,'predicate_evaluations':0,'intake_calls':0,'graph_queries':0,
       'repo_or_original_packet_mutations':0,'network_calls':0},
    'blockers':[]}
out = jwrite(R/'STATIC_SOURCE_AND_OUTPUT_CHECKS.json',result)
print(json.dumps({'status':result['status'],'result':out,'modules':231,'indices':236355,'accepted_D4_indices':0},sort_keys=True))
