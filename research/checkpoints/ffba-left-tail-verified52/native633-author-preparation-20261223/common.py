"""Native633 static authoring only. No subject tool is imported or executed."""
from pathlib import Path
import copy
import hashlib
import json
import re

BASE = Path(__file__).resolve().parents[2]
ROOT = BASE / 'native633'
OLD = BASE / 'native632'
INTAKE = BASE / 'native632_original_intake'
ROOT_INPUTS = BASE / 'native633_root_scope'
REPAIR_DIR = BASE / 'phase40_sources_repairca075'
PREFIX = 'research/checkpoints/ffba-left-tail-verified52/'
OLD_PROVIDER_PREFIX = 'original631-selected301-byte-provider-20261223'
OLD_CONTROL_PREFIX = 'native632-two-late-zero-runtime-controls-20261223'
PROVIDER_PREFIX = 'original632-selected309-byte-provider-20261223'
CONTROL_PREFIX = 'native633-phase40-sources-runtime-controls-20261223'
PREP_PREFIX = 'native633-author-preparation-20261223'
BRANCH = 'ci/ffba-phase40-sources-repair633-20261223'
WORKFLOW_PATH = '.github/workflows/ffba-phase40-sources-native633.yml'
ARTIFACT_ID = 17941591868
ARTIFACT_BYTES = 997355313
ARTIFACT_SHA = '451deebeaccfd820386d213ec9507ba555fc16c461845d56b06007f8069c8e0c'
ORIGINAL_RUN = 52023951421
ORIGINAL_JOB = 160854501706
ORIGINAL_HEAD = '70f83148cc11fb2fd234fdeaed9bdf8b8ebd9e27'
ORIGINAL_TREE = 'aa1d42813f034f11532ffa78f1215178b097c06d'
MAIN_ROOT = 'p196_native632_two_late_zero_remaining/lean'
RUNTIME_SUFFIX = 'p196_native632_original631_copy301/runtime/P196_Completion36_Runtime_51818078399.zip'
NEW_PROVIDER_WORK = 'p196_native633_original632_copy309'
NEW_TARGET_WORK = 'p196_native633_phase40_sources_remaining'
DOWNLOAD_NAME = 'P196_Original632_52023951421.zip'
PAIR_BYTES = 225087055
RUNTIME_BYTES = 560416578
TOTAL_BYTES = 785503633
MINIMUM_FREE = 1849967810
CORE_SHA = 'd0be56e01fead8520a07103508baa8285c0d8d9a4e7632651327bfa841146003'

def require(value, message):
    if not value:
        raise AssertionError(message)

def identity(value):
    raw = value.encode() if isinstance(value, str) else value
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def text(path):
    return path.read_text(encoding='utf-8')

def js(value):
    return json.dumps(value, indent=2, ensure_ascii=False) + '\n'

def read_json(path):
    return json.loads(text(path))

def put(relative, value):
    path = ROOT / relative
    require(ROOT in path.parents, 'Preparation destination')
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(value if isinstance(value, str) else js(value), encoding='utf-8')
    return path

def literal_map(value, mapping):
    pattern = '|'.join(re.escape(k) for k in sorted(mapping, key=len, reverse=True))
    return re.sub(pattern, lambda m: mapping[m.group()], value)

def integer_map(value, mapping):
    return re.sub(r'\b[0-9]+\b', lambda m: str(mapping[int(m.group())])
                  if int(m.group()) in mapping else m.group(), value)

def line_inverse(before, after):
    a, b = before.splitlines(keepends=True), after.splitlines(keepends=True)
    require(len(a) == len(b), 'Line counts')
    edits = [{'line': i + 1, 'before': x, 'after': y}
             for i, (x, y) in enumerate(zip(a, b)) if x != y]
    forward, reverse = a[:], b[:]
    for edit in edits:
        i = edit['line'] - 1
        require(forward[i] == edit['before'] and reverse[i] == edit['after'], 'Line identity')
        forward[i], reverse[i] = edit['after'], edit['before']
    require(''.join(forward) == after and ''.join(reverse) == before, 'Whole inverse')
    return {'before': identity(before), 'after': identity(after), 'edits': edits,
            'forward_exact': True, 'inverse_exact': True}

CORE_TEXT = text(INTAKE / 'core644.json')
CORE = json.loads(CORE_TEXT)
require(identity(CORE_TEXT) == {'bytes': 276260, 'sha256': CORE_SHA,
        'git_blob': 'ad6355a934f0b67db1b10297fd515dfdbf59c905'} and CORE['accepted_count'] == 644,
        'Exact current644 core')
ACCEPTANCE_TEXT = text(INTAKE / 'acceptance644.json')
ACCEPTANCE = json.loads(ACCEPTANCE_TEXT)
require(identity(ACCEPTANCE_TEXT)['sha256'] == 'ae480eaacc7f5e2024c4c77a6d155c72a52e9d0f2ddae88021da7194687fe5d8', 'Exact acceptance644')
OLD_PLAN_TEXT = text(OLD / 'controls/target_plan.json')
OLD_PLAN = json.loads(OLD_PLAN_TEXT)
OLD_SELECTED_TEXT = text(OLD / 'provider/selected301_pairs.json')
OLD_SELECTED = json.loads(OLD_SELECTED_TEXT)
INTAKE_SCOPE_TEXT = text(INTAKE / 'remaining9_accepted309_scope.json')
INTAKE_SCOPE = json.loads(INTAKE_SCOPE_TEXT)
require(identity(INTAKE_SCOPE_TEXT)['sha256'] == 'ed6e1369334c68cda334caff9ade4b0bde508dde8670bfab05005a51cfcced4e', 'Exact Root remaining9 intake scope')
require(INTAKE_SCOPE['accepted_count'] == 644 and INTAKE_SCOPE['targets'] == OLD_PLAN['targets'][8:]
        and len(INTAKE_SCOPE['accepted_closure']) == 309, 'Root fixed9/309 and literal old positions9-17')
PAIRS = INTAKE_SCOPE['accepted_closure']

# These files are supplied by Root after immutable644 publication. No substitute
# parent or inferred workflow inventory is accepted by the preparation scripts.
ROOT_PIN_TEXT = text(ROOT_INPUTS / 'ENV_FIXED_INPUT_PINS.json')
ROOT_PINS = json.loads(ROOT_PIN_TEXT)
for name, expected in ROOT_PINS['files'].items():
    require(identity((ROOT_INPUTS / name).read_bytes()) == expected, 'Exact Root input: ' + name)
SCOPE_TEXT = text(ROOT_INPUTS / 'ROOT_SCOPE.json')
SCOPE = json.loads(SCOPE_TEXT)
AUTHORITY_COMMIT = ROOT_PINS['candidate_parent']
AUTHORITY_TREE = ROOT_PINS['candidate_parent_tree']
require(ROOT_PINS['accepted_count'] == 644 and ROOT_PINS['inherited_workflows'] == 65,
        'Root published644 and actual65')
require(ROOT_PINS['branch'] == BRANCH and ROOT_PINS['workflow_path'] == WORKFLOW_PATH, 'Fixed new workflow proposal')
CANDIDATE_TEXT = text(ROOT_INPUTS / 'executed632_candidate_binding.json')
CANDIDATE = json.loads(CANDIDATE_TEXT)
ACTUAL = CANDIDATE['candidate']
require(ACTUAL['candidate'] == ORIGINAL_HEAD and ACTUAL['tree'] == ORIGINAL_TREE and ACTUAL['workflows'] == 65,
        'Exact executed632 candidate/tree')

OLD_BINDING_TEXT = text(OLD / 'LOCAL_BINDING.json')
OLD_BINDING = json.loads(OLD_BINDING_TEXT)
for row in OLD_BINDING['files']:
    path = OLD / row['section'] / row['path']
    require(identity(path.read_bytes()) == {'bytes': row['bytes'], 'sha256': row['sha256'],
            'git_blob': row['computed_git_blob']}, 'Whole baseline bytes: ' + row['path'])
prior_peer = read_json(BASE / 'native632_cap_peer/review.json')
require(prior_peer == CANDIDATE['complete_cap_report'], 'Complete Cap2854 report literal in Root binding')
for key, path in [('author_map', OLD / 'COMPLETE_RECOVERY_MAP.json'), ('author_binding', OLD / 'LOCAL_BINDING.json')]:
    expected = prior_peer[key]
    require(identity(path.read_bytes())['sha256'] == expected['sha256'] and path.stat().st_size == expected['bytes'],
            'Root adopted baseline ' + key)
actual_files = ACTUAL['actual_files']
require(isinstance(actual_files, dict), 'Actual632 file-map shape')
for row in OLD_BINDING['files']:
    if row['section'] not in ['provider', 'controls']:
        continue
    prefix = OLD_PROVIDER_PREFIX if row['section'] == 'provider' else OLD_CONTROL_PREFIX
    observed = actual_files[PREFIX + prefix + '/' + row['path']]
    require((observed['sha'], observed['size']) == (row['computed_git_blob'], row['bytes']),
            'Actual executed sibling: ' + row['path'])
wf = identity(text(OLD / 'controls/workflow.template.yml.txt'))
require(actual_files['.github/workflows/ffba-two-late-zero-native632.yml']['sha'] == wf['git_blob'], 'Actual active632 workflow')
intake_inputs = read_json(INTAKE / 'intake_inputs.json')
require(intake_inputs['plan_text'] == OLD_PLAN_TEXT and intake_inputs['batch']['plan_sha256'] == identity(OLD_PLAN_TEXT)['sha256'], 'Executed original632 plan')
require(intake_inputs['candidate'] == ACTUAL and intake_inputs['cap_report'] == prior_peer, 'Complete Root executed evidence reused')

REPAIR = text(REPAIR_DIR / 'RootEightPhaseFortyThreeSevenPhaseFortySources.lean')
require(identity(REPAIR) == {'bytes': 15035,
        'sha256': '74f5c428d81f3ba32b48ff79b03f514cc8db94384dbf1f60d8ba2f1a8109767b',
        'git_blob': '46e1ec83e67b0c6a2c9885eabffac7e23b114ec1'}, 'Exact74f5 repair')
TARGETS = copy.deepcopy(OLD_PLAN['targets'][8:])
TARGETS[0].update(source_sha256=identity(REPAIR)['sha256'], source_git_blob=identity(REPAIR)['git_blob'], source_bytes=identity(REPAIR)['bytes'])
peer_config = ROOT / 'preparation/repair_peer_binding.json'
REPAIR_PEER = read_json(peer_config) if peer_config.exists() else None
TARGETS[0]['source_review'] = {
    'status': 'COMPLETE_INDEPENDENT_REPAIR_REVIEW_ATTACHED' if REPAIR_PEER else 'PENDING_INDEPENDENT_CAP_REPAIR_REVIEW_BEFORE_SEAL',
    'path': 'adopted_peers/target_01_repair_cap_peer.json',
    'new_gate_native_status': 'PENDING_FIRST_EXECUTION_OF_REPAIRED_74F5',
    'source_only_author_packet': identity((REPAIR_DIR / 'COMPLETE_AUTHOR_MAP.json').read_bytes()),
    'prior_full_source_review': copy.deepcopy(OLD_PLAN['targets'][8]['source_review']),
    'prior_failed_source': {
        'source_sha256': OLD_PLAN['targets'][8]['source_sha256'], 'source_git_blob': OLD_PLAN['targets'][8]['source_git_blob'],
        'original_run': ORIGINAL_RUN, 'position': 9, 'compile_status': 'EXIT_1_OMEGA_UNPROVED_SCALAR_GOAL',
        'checker_status': 'UNSTARTED', 'accepted': False, 'original_log': 'PERMANENTLY_CLOSED_NO_REACQUISITION'}}
if REPAIR_PEER:
    report = text(BASE / REPAIR_PEER['report_relative'])
    require(identity(report) == REPAIR_PEER['report'], 'Exact independent74f5 peer')
    TARGETS[0]['source_review'].update(REPAIR_PEER['report'], checks=REPAIR_PEER['checks'], complete_report_read=True)
AUTHORITY = {row['module']: {'ordinal': i + 1, **row} for i, row in enumerate(CORE['pairs'])}
needed, prior = set(), set()
def visit(module):
    if not module.startswith('P196.') or module in needed:
        return
    require(module in AUTHORITY, 'Missing accepted dependency: ' + module)
    needed.add(module)
    for child in AUTHORITY[module]['imports']:
        visit(child)
for target in TARGETS:
    require(target['module'] not in AUTHORITY and target['module'] not in prior, 'Accepted/duplicate target')
    for dep in target['direct_imports']:
        if dep not in prior:
            visit(dep)
    prior.add(target['module'])
require([row for row in AUTHORITY.values() if row['module'] in needed] == PAIRS, 'Independent exact309 closure')
require(len(TARGETS) == 9 and sum(len(t['expected_audits']) for t in TARGETS) == 44, 'Fixed9/44')
require(TARGETS[1:] == OLD_PLAN['targets'][9:] and sum(t['source_bytes'] for t in TARGETS) == 89065, 'Literal old10-17 and exact89065 bytes')
require(PAIRS[:-8] == read_json(OLD / 'controls/accepted301_closure.json')['pairs'] and
        [row['ordinal'] for row in PAIRS[-8:]] == list(range(637, 645)), 'Only accepted637-644 appended')
CLOSURE = {'schema': 'p196-native633-accepted309-closure/v1', 'accepted_count': 644, 'core_sha256': CORE_SHA,
           'targets': [t['module'] for t in TARGETS], 'pairs': PAIRS,
           'root_scope_sha256': identity(SCOPE_TEXT)['sha256'],
           'intake_scope_sha256': identity(INTAKE_SCOPE_TEXT)['sha256'],
           'serialization': 'Pairs copied literally from Root remaining9 intake scope; standalone formatting is author-generated.'}
CLOSURE_TEXT = js(CLOSURE)
SELECTED = copy.deepcopy(OLD_SELECTED)
for row in SELECTED:
    row['original_location'], row['provenance'] = MAIN_ROOT, 'ORIGINAL632_SELECTED301_INPUT'
    for kind in ['source', 'object']:
        row[kind]['archive_suffix'] = MAIN_ROOT + '/' + row[kind]['relative']
        row[kind]['original_absolute_path'] = '/home/runner/work/_temp/' + row[kind]['archive_suffix']
        row[kind]['full_archive_member'] = None
successes = ACCEPTANCE['successful_targets']
require(len(successes) == 8 and ACCEPTANCE['accepted_ordinals'] == list(range(637, 645)) and
        ACCEPTANCE['whole_batch_acceptance'] is False, 'Exact eight original632 successes')
for pair, success, old_target in zip(PAIRS[-8:], successes, OLD_PLAN['targets'][:8]):
    new_pair = {**pair, 'original_location': MAIN_ROOT, 'provenance': 'ORIGINAL632_ACCEPTED_PREFIX_TARGET'}
    require(new_pair['module'] == success['module'] == old_target['module'], 'Exact accepted prefix module')
    for kind, extension, size in [('source', '.lean', old_target['source_bytes']), ('object', '.olean', success['object_bytes'])]:
        relative = new_pair['module'].replace('.', '/') + extension
        suffix = MAIN_ROOT + '/' + relative
        new_pair[kind] = {'relative': relative, 'original_absolute_path': '/home/runner/work/_temp/' + suffix,
                          'archive_suffix': suffix, 'full_archive_member': None, 'bytes': size,
                          'sha256': new_pair[kind + '_sha256'], 'mode': '0444'}
    require(new_pair['source']['original_absolute_path'] == success['original_builder_result']['source'] and
            new_pair['object']['original_absolute_path'] == success['object_path'], 'Exact original632 source/object paths')
    SELECTED.append(new_pair)
require(sum(row['source']['bytes'] + row['object']['bytes'] for row in SELECTED) == PAIR_BYTES, 'Exact selected proof bytes')
require(PAIR_BYTES + RUNTIME_BYTES == TOTAL_BYTES and ARTIFACT_BYTES + TOTAL_BYTES + 64 * 1024 * 1024 == MINIMUM_FREE, 'Exact transport bounds')
