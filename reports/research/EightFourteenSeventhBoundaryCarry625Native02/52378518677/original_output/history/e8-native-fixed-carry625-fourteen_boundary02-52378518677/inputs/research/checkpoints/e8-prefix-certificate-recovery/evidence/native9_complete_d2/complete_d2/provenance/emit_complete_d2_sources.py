#!/usr/bin/env python3
"""Emit only bounded, uncompiled D2 source certificates from fixed metadata.
No Lean, predicate, graph, intake, subprocess, or network action is performed.
The historical accepted282 map and pending native8 plan stay distinct.
"""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import re

ROOT = Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
DOMAIN = 219488
GAPS = [(16640, 54400), (54464, 109504), (109568, 109824),
        (109888, 164096), (164160, 165120), (165184, 175360),
        (175424, 218880), (218944, 219488)]
PRODUCTION = 'P196.NeutralNineCap.EightBulkDepthTwoProduction'
PREDICATE = 'NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck'
MODULE_PREFIX = 'P196.NeutralNineCap.DepthTwoProduction'
NS_PREFIX = 'NeutralNineCap.DepthTwoProduction'
STATUS = 'UNCOMPILED_CONDITIONAL_ON_NATIVE8_D2_ACCEPTANCE'
OPTIONS = ['set_option autoImplicit false', 'set_option Elab.async false',
           'set_option maxHeartbeats 12000000', 'set_option maxRecDepth 1000']
FIXED_INPUTS = {
    'accepted_map': '48ed7c333a9c2acfd9fa6742e32a70107e2f0cc2ccfb1d7f390fb159c452c48e',
    'accepted_receipt': 'c79f97a6bc0518b483fefd66e634d22f5a561fdfd2ffb52a9ab885c8942a49e3',
    'accepted_input_plan': 'edb731079c700f49d0c743a4b4ad3dda15b7f75e98a829576a2a79792f1a0bb8',
    'pending_plan': 'e3f0450dbade0734584aa16042160a6da3c3903535f762b99f330d1320774c38',
    'prior_manifest': 'd42026385749861ba48538cebab4022aa93c5147a532cf9d9ac1114c85eb8d04',
    'gap_assessment': 'e0a4c6a57ea771c0400d8f5b7bc7856af27ac155390b59ee616c5de05ff1ffb5',
    'first_source': '604886c51ed358b08e74ff283e9006638b30091fd9651c45a5111f2328d532b2',
    'first_review': 'a9e4a06b3fcb3b700dc0ffe076f88ae61e5df100f53ad318ec93f5233776deeb',
    'packed_api': '90d0df45f4b8c8bdbd1858bb5a874bf56c3d62d8627c45b85238a337f03ccdc9',
    'production_api': '556a4bf505cd3932eebf7f9c3642466615f3d6b9279a9f2cbf6fad6eaccfedc4',
    'accepted256_template': '5150d22b53391aa3f8e2b56d7a0ce2a3d7d4ae7f93d3519b0273db989912ad94',
}
HEX256 = re.compile(r'[0-9a-f]{64}')


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode('utf-8')


def exact_int(value):
    return isinstance(value, int) and not isinstance(value, bool)


def safe_relative(value):
    need(isinstance(value, str) and bool(value), 'empty/nonstring relative path')
    p = PurePosixPath(value)
    need(not p.is_absolute() and str(p) == value, 'noncanonical relative path')
    need(all(x not in ('', '.', '..') for x in p.parts), 'unsafe path component')
    return p


def read_bound(binding, expected_sha):
    need(isinstance(binding, dict), 'invalid input binding')
    p = Path(binding['path'])
    need(p.is_absolute() and p.resolve() == p, 'input path must be canonical absolute')
    need(p.is_file() and not p.is_symlink(), 'input must be an ordinary file')
    n = binding['bytes']
    need(exact_int(n) and 0 <= n <= 2 * 1024 * 1024, 'input size outside bound')
    need(binding['sha256'] == expected_sha, 'unexpected input pin')
    need(p.stat().st_size == n, 'input size mismatch: ' + str(p))
    raw = p.read_bytes()
    need(len(raw) == n and digest(raw) == expected_sha, 'input bytes mismatch: ' + str(p))
    return p, raw


def leaf_id(start, count):
    return 'Source%06dCount%06d' % (start, count)


def module_name(start, count):
    return MODULE_PREFIX + '.' + leaf_id(start, count)


def namespace_name(start, count):
    return NS_PREFIX + '.' + leaf_id(start, count)


def theorem_name(start, count):
    return namespace_name(start, count) + '.valid'


def parse_source_module(module):
    m = re.fullmatch(re.escape(MODULE_PREFIX) + r'\.Source([0-9]{6})Count([0-9]{6})', module)
    need(m is not None, 'unexpected D2 source module: ' + str(module))
    start, count = int(m.group(1)), int(m.group(2))
    need(0 <= start < start + count <= DOMAIN, 'D2 source interval outside domain')
    need(module == module_name(start, count), 'noncanonical D2 source module')
    return start, count


def certificate_plan(start, count):
    need(exact_int(start) and exact_int(count), 'noninteger requested interval')
    need(0 <= start < start + count <= DOMAIN and count <= 1024, 'invalid module interval')
    checks, position = [], start
    while position < start + count:
        width = min(256, start + count - position)
        checks.append({'kind': 'leaf', 'name': 'checked_' + str(len(checks)),
                       'start': position, 'count': width})
        position += width
    need(1 <= len(checks) <= 4, 'private check count outside bound')
    joins = []

    def build(nodes, name):
        if len(nodes) == 1:
            return nodes[0]
        split = len(nodes) // 2
        left = build(nodes[:split], 'left_half')
        right = build(nodes[split:], 'right_half')
        need(left['start'] + left['count'] == right['start'], 'nonadjacent balanced join')
        node = {'kind': 'join', 'name': name, 'start': left['start'],
                'count': left['count'] + right['count'], 'left': left, 'right': right}
        joins.append(node)
        return node

    root = build(checks, 'valid')
    need(root['start'] == start and root['count'] == count, 'root coverage mismatch')
    need(len(joins) == len(checks) - 1, 'join count mismatch')
    names = [x['name'] for x in joins]
    need(len(names) == len(set(names)), 'duplicate internal join name')
    return {'start': start, 'count': count, 'checks': checks, 'joins': joins, 'root': root}


def range_expression(node):
    if node['kind'] == 'leaf':
        return '(rangeCheck_sound sourceCheck %d %d %s)' % (
            node['start'], node['count'], node['name'])
    return node['name']


def render_source(cert):
    start, count = cert['start'], cert['count']
    ns = namespace_name(start, count)
    lines = ['import ' + PRODUCTION, '',
             '/-! Uncompiled bounded composite interval [%d,%d).' % (start, start + count),
             'Each private decision covers at most 256 indices; joins add no new decision. -/',
             'namespace ' + ns, '', 'open P196.PackedRankData',
             'open NeutralNineCap.EightBulkDepthTwoProduction', ''] + OPTIONS + ['']
    for node in cert['checks']:
        lines += ['private theorem %s :' % node['name'],
                  '    rangeCheck sourceCheck %d %d=true := by' % (node['start'], node['count']),
                  '  decide +kernel', '']
    for node in cert['joins']:
        if node is cert['root']:
            continue
        left, right = node['left'], node['right']
        lines += ['private theorem %s : ValidRange sourceCheck %d %d :=' % (
                      node['name'], node['start'], node['count']),
                  '  ValidRange.join sourceCheck %d %d %d' % (
                      node['start'], left['count'], right['count']),
                  '    ' + range_expression(left), '    ' + range_expression(right), '']
    lines += ['theorem valid :', '    ValidRange %s %d %d :=' % (PREDICATE, start, count)]
    root = cert['root']
    if root['kind'] == 'leaf':
        lines += ['  rangeCheck_sound sourceCheck %d %d %s' % (
            start, count, root['name'])]
    else:
        left, right = root['left'], root['right']
        lines += ['  ValidRange.join sourceCheck %d %d %d' % (start, left['count'], right['count']),
                  '    ' + range_expression(left), '    ' + range_expression(right)]
    lines += ['', '#print axioms valid', 'end ' + ns, '']
    return '\n'.join(lines).encode('utf-8')


def expanded_audit(cert):
    start, count = cert['start'], cert['count']
    return {
        'module': module_name(start, count), 'status': STATUS,
        'public_endpoint': theorem_name(start, count),
        'public_type': 'P196.PackedRankData.ValidRange %s %d %d' % (PREDICATE, start, count),
        'expanded_public_type': 'forall i : Nat, %d <= i -> i < %d + %d -> %s i = true' % (
            start, start, count, PREDICATE),
        'private_checks': [{
            'source_name': n['name'], 'start': n['start'], 'count': n['count'],
            'proposition': 'P196.PackedRankData.rangeCheck %s %d %d = true' % (
                PREDICATE, n['start'], n['count']),
            'proof_form': 'by decide +kernel',
        } for n in cert['checks']],
        'joins': [{
            'source_name': n['name'], 'start': n['start'], 'count': n['count'],
            'left_count': n['left']['count'], 'right_start': n['right']['start'],
            'right_count': n['right']['count'],
            'API': 'P196.PackedRankData.ValidRange.join',
        } for n in cert['joins']],
        'private_internal_Lean_names': 'Not predicted; public #print axioms audits the transitive proof.',
        'object_sha256': None, 'strict_receipt': None, 'official_replay_receipt': None,
        'predicate_evaluated_by_emitter': False,
    }


def check_source_text(raw, cert):
    """Structural source readback only; no Lean parser or predicate evaluator."""
    need(len(raw) <= 4096, 'source exceeds fixed 4096-byte bound')
    text = raw.decode('utf-8')
    start, count = cert['start'], cert['count']
    ns = namespace_name(start, count)
    need(re.findall(r'^import ([A-Za-z0-9_.]+)$', text, re.M) == [PRODUCTION],
         'source imports changed')
    need(re.findall(r'^set_option .+$', text, re.M) == OPTIONS, 'source options changed')
    need(re.findall(r'^namespace (.+)$', text, re.M) == [ns], 'namespace changed')
    need(re.findall(r'^end (.+)$', text, re.M) == [ns], 'namespace closing changed')
    need(re.findall(r'^#print axioms (.+)$', text, re.M) == ['valid'], 'endpoint audit changed')
    need(re.findall(r'^theorem (\w+)', text, re.M) == ['valid'], 'public endpoints changed')
    body = re.compile(
        r'private theorem (checked_[0-9]+) :\n'
        r'    rangeCheck sourceCheck ([0-9]+) ([0-9]+)=true := by\n'
        r'  decide \+kernel')
    found = [(name, int(s), int(c)) for name, s, c in body.findall(text)]
    expected = [(n['name'], n['start'], n['count']) for n in cert['checks']]
    need(found == expected, 'private decision text or interval changed')
    need(text.count('decide +kernel') == len(expected), 'unexpected extra decision')
    need(text.count('rangeCheck_sound sourceCheck') == len(expected), 'check converted more than once')
    need(text.count('ValidRange.join sourceCheck') == len(cert['joins']), 'join count changed')
    need(('ValidRange %s %d %d :=' % (PREDICATE, start, count)) in text,
         'expanded public endpoint type changed')
    need(re.search(r'\b(sorry|admit|axiom|native_decide|implemented_by)\b', text) is None,
         'forbidden proof form in emitted source')


def validate_inputs(raws):
    modules = json.loads(raws['accepted_map'])
    receipt = json.loads(raws['accepted_receipt'])
    pending = json.loads(raws['pending_plan'])
    prior = json.loads(raws['prior_manifest'])
    assessment = json.loads(raws['gap_assessment'])
    review = json.loads(raws['first_review'])
    need(isinstance(modules, dict) and len(modules) == 282, 'accepted map count changed')
    need(receipt['status'] == 'EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION',
         'unexpected historical intake status')
    need(receipt['pairs'] == 282 and receipt['modules_sha256'] == FIXED_INPUTS['accepted_map'],
         'accepted receipt/map mismatch')
    need(receipt['source_plan_sha256'] == FIXED_INPUTS['accepted_input_plan'],
         'accepted receipt/input-plan mismatch')
    need(receipt['chain_length'] == 9 and receipt['all_original_bytes_unchanged'] is True,
         'historical intake provenance mismatch')
    for field in ('compilers_invoked', 'checkers_invoked', 'graph_queries_invoked'):
        need(receipt[field] == 0, 'unexpected action in historical metadata intake')
    expected_native_input = {
        'pairs': 282, 'source_plan_sha256': FIXED_INPUTS['accepted_input_plan'],
        'intake_receipt_sha256': FIXED_INPUTS['accepted_receipt'],
        'modules_sha256': FIXED_INPUTS['accepted_map'],
    }
    need(pending['native_input'] == expected_native_input, 'native8 input binding changed')
    order, targets = pending['target_order'], pending['modules']
    need(len(order) == 34 and len(set(order)) == 34 and set(order) == set(targets),
         'pending target list changed')
    expected_counts = {'modules': 34, 'restoration_modules': 0, 'new_proof_modules': 34,
                       'literal_data_modules': 0, 'printed_endpoints': 34,
                       'restored_endpoints': 0, 'new_endpoints': 34}
    need(pending['target_counts'] == expected_counts, 'pending target counts changed')
    pending_d2 = order[:32]
    need(all(m.startswith(MODULE_PREFIX + '.Source') for m in pending_d2),
         'first32 pending targets are not D2 source leaves')
    need(all(m.startswith('P196.NeutralNineCap.DepthChainProduction.Depth3.Source')
             for m in order[32:]), 'last2 pending targets are not D3')
    need(all(m not in modules for m in order), 'pending target already in historical accepted map')
    need(sum(parse_source_module(m)[1] for m in pending_d2) == 8000,
         'pending D2 range total changed')
    for module in pending_d2:
        start, count = parse_source_module(module)
        item = targets[module]
        need(item['module'] == module and item['imports'] == [PRODUCTION],
             'pending source/import binding changed')
        need(item['endpoints'] == [theorem_name(start, count)], 'pending endpoint changed')
        need(item['new_mathematical_credit'] is True and
             item['classification'] == 'NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE',
             'unexpected pending classification')
        need(HEX256.fullmatch(item['sha256']) is not None, 'invalid pending source hash')

    all_prior = prior['all_blocks']
    need(isinstance(all_prior, list) and len(all_prior) == 142, 'prior record count changed')
    names = [x['module'] for x in all_prior]
    need(len(set(names)) == 142, 'duplicate prior module')
    old_sources = [x for x in all_prior if x['kind'] == 'source']
    old_retained = [x for x in all_prior if x['kind'] == 'retained']
    need(len(old_sources) == 77 and len(old_retained) == 65, 'prior source/retained split changed')
    need(len(prior['new_blocks']) == 32, 'prior new-block count changed')
    need([x['module'] for x in prior['new_blocks']] == pending_d2,
         'pending plan does not match original new32 order')
    need(sum(x['count'] for x in old_sources) == 17088, 'prior source range total changed')
    accepted_source_names = {m for m in modules if m.startswith(MODULE_PREFIX + '.Source')}
    need(len(accepted_source_names) == 45, 'historical accepted source count changed')
    need({x['module'] for x in old_sources} == accepted_source_names | set(pending_d2),
         'prior source domain differs from accepted plus reserved leaves')
    classified, intervals = [], []
    for item in old_sources:
        module = item['module']
        start, count = parse_source_module(module)
        need(exact_int(item['start']) and exact_int(item['count']) and
             (item['start'], item['count']) == (start, count), 'prior interval/module mismatch')
        need(item['theorem'] == theorem_name(start, count), 'prior theorem mismatch')
        binding = {'module': module, 'start': start, 'count': count,
                   'source_sha256': item['source_sha256']}
        if module in modules:
            actual = modules[module]
            need(actual['source_sha256'] == item['source_sha256'], 'accepted source mismatch')
            need(HEX256.fullmatch(actual['object_sha256']) is not None, 'missing accepted object pin')
            binding.update({'status': 'ACCEPTED_IN_ORIGINAL_282_MAP',
                            'object_sha256': actual['object_sha256']})
        else:
            need(module in pending_d2 and targets[module]['sha256'] == item['source_sha256'],
                 'reserved native8 source mismatch')
            binding.update({'status': 'PENDING_NATIVE8_NOT_ACCEPTED_BY_THIS_EMITTER',
                            'object_sha256': None})
        classified.append(binding)
        intervals.append((start, start + count))
    intervals.sort()
    cursor, complement = 0, []
    for start, end in intervals:
        need(cursor <= start, 'overlapping accepted/reserved intervals')
        if cursor < start:
            complement.append((cursor, start))
        cursor = end
    if cursor < DOMAIN:
        complement.append((cursor, DOMAIN))
    need(complement == GAPS, 'exact eight-gap complement mismatch')

    schedule = assessment['conditional_complete_scheduling']
    need(schedule['domain'] == DOMAIN and schedule['covered_before_calibration'] == 17088 and
         schedule['remaining_indices'] == 202400 and schedule['full_256_decisions'] == 787 and
         schedule['short_tail_decisions'] == 6 and schedule['total_decisions_at_most256'] == 793,
         'independent gap assessment changed')
    selected = [s for s in schedule['module_schedules'] if s['maximum_indices_per_module'] == 1024]
    need(len(selected) == 1 and selected[0]['total_modules'] == 200 and
         selected[0]['maximum_fresh_decisions_per_module'] == 4 and
         selected[0]['maximum_balanced_join_depth'] == 2, 'wrong module schedule')
    need([(x['start'], x['end']) for x in selected[0]['gaps']] == GAPS,
         'assessment gap list changed')
    need(review['status'] == 'PASS_SOURCE_API_AND_METADATA_ONLY_KERNEL_PENDING',
         'first composite source review status changed')
    for key, module in [('packed_api', 'P196.PackedRankData'),
                        ('production_api', PRODUCTION),
                        ('accepted256_template', module_name(64, 256))]:
        need(modules[module]['source_sha256'] == FIXED_INPUTS[key], 'accepted API source pin changed')
        need(HEX256.fullmatch(modules[module]['object_sha256']) is not None,
             'accepted API object binding absent')
    return modules, pending, all_prior, classified


def build_schedule(modules, pending, all_prior):
    specs = []
    reserved_names = set(modules) | set(pending['target_order']) | {x['module'] for x in all_prior}
    prior_intervals = [(x['start'], x['start'] + x['count']) for x in all_prior if x['kind'] == 'source']
    for gap_index, (lower, upper) in enumerate(GAPS):
        cursor = lower
        while cursor < upper:
            count = min(1024, upper - cursor)
            cert = certificate_plan(cursor, count)
            cert['gap_index'] = gap_index
            need(module_name(cursor, count) not in reserved_names, 'new module name collides with prior target')
            need(all(cursor + count <= a or b <= cursor for a, b in prior_intervals),
                 'new interval overlaps an accepted/reserved interval')
            specs.append(cert)
            cursor += count
        need(cursor == upper, 'gap partition did not reach endpoint')
    need(len(specs) == 200 and (specs[0]['start'], specs[0]['count']) == (16640, 1024),
         'module count or first calibration changed')
    need(sum(c['count'] for c in specs) == 202400, 'new coverage count mismatch')
    need(sum(len(c['checks']) for c in specs) == 793, 'private decision total mismatch')
    need(sum(n['count'] == 256 for c in specs for n in c['checks']) == 787,
         'full private decision count mismatch')
    need(sum(n['count'] < 256 for c in specs for n in c['checks']) == 6,
         'short private decision count mismatch')
    need(sum(len(c['joins']) for c in specs) == 593, 'balanced join count mismatch')
    need(len({module_name(c['start'], c['count']) for c in specs}) == 200,
         'duplicate generated module')
    return specs


def write_new(root, relative, raw):
    path = root.joinpath(*safe_relative(relative).parts)
    path.parent.mkdir(parents=True, exist_ok=True)
    need(path.parent.resolve().is_relative_to(root), 'output escaped owned directory')
    with path.open('xb') as stream:
        stream.write(raw)
    reread = path.read_bytes()
    need(reread == raw, 'written file readback mismatch: ' + relative)
    return {'path': relative, 'bytes': len(raw), 'sha256': digest(raw)}


def output_binding(cert, raw, ordinal):
    start, count = cert['start'], cert['count']
    module = module_name(start, count)
    relative = module.replace('.', '/') + '.lean'
    return {
        'kind': 'source', 'start': start, 'count': count,
        'module': module, 'path': relative, 'source_sha256': digest(raw),
        'bytes': len(raw), 'theorem': theorem_name(start, count),
        'status': STATUS, 'ordinal': ordinal, 'gap_index': cert['gap_index'],
        'imports': [PRODUCTION], 'options': OPTIONS,
        'private_intervals': [{'start': n['start'], 'count': n['count']} for n in cert['checks']],
        'balanced_join_count': len(cert['joins']),
        'public_type': 'P196.PackedRankData.ValidRange %s %d %d' % (PREDICATE, start, count),
        'copied_first_calibration': ordinal == 0,
        'object_sha256': None, 'accepted_receipt_sha256': None,
    }


def plan_record(block):
    return {
        'module': block['module'],
        'path': 'research/checkpoints/e8-prefix-certificate-recovery/sources/' + block['path'],
        'sha256': block['source_sha256'], 'bytes': block['bytes'],
        'imports': [PRODUCTION], 'endpoints': [block['theorem']],
        'classification': 'NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE',
        'new_mathematical_credit': True,
        'range': {'kind': 'source', 'depth': 2, 'start': block['start'], 'count': block['count']},
        'source_scope': (
            'Uncompiled bounded composite D2 source certificate; at most four private closed '
            'decide +kernel goals of at most256 indices, joined using rangeCheck_sound and '
            'balanced ValidRange.join. One public valid endpoint; no earlier/native8 interval '
            'reevaluation. Gate prerequisite: actual acceptance of all32 reserved native8 D2 leaves.'),
    }


def main():
    if not __debug__:
        raise RuntimeError('Run without Python optimization; original safety checks must remain enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--spec', required=True)
    parser.add_argument('--spec-sha256', required=True)
    parser.add_argument('--output', required=True)
    args = parser.parse_args()
    need(HEX256.fullmatch(args.spec_sha256) is not None, 'invalid specification hash')
    source_path = Path(__file__).resolve()
    source_raw = source_path.read_bytes()
    spec_path = Path(args.spec)
    need(spec_path.is_absolute() and spec_path.resolve() == spec_path and
         spec_path.is_file() and not spec_path.is_symlink(), 'spec must be canonical regular file')
    need(spec_path.stat().st_size <= 128 * 1024, 'specification exceeds128KiB bound')
    spec_raw = spec_path.read_bytes()
    need(digest(spec_raw) == args.spec_sha256, 'specification hash mismatch')
    spec = json.loads(spec_raw)
    need(spec['schema'] == 'e8-native9-complete-d2-source-spec-v1', 'wrong specification schema')
    need(spec['status'] == 'SOURCE_ONLY_EMITTER_NOT_RUN', 'specification must retain source-only status')
    need(spec['producer_sha256'] == digest(source_raw), 'producer source pin mismatch')
    need(spec['domain'] == DOMAIN and spec['gaps'] == [list(x) for x in GAPS],
         'domain/gaps changed')
    need(spec['bounds'] == {
        'modules': 200, 'new_indices': 202400, 'private_decisions': 793,
        'maximum_indices_per_module': 1024, 'maximum_private_decisions_per_module': 4,
        'maximum_indices_per_decision': 256, 'maximum_balanced_join_depth': 2,
        'maximum_source_bytes': 4096,
    }, 'source bounds changed')
    need(spec['predicate'] == PREDICATE and spec['options'] == OPTIONS, 'proof template changed')
    need(spec['required_native8_D2_acceptances_before_gate'] == 32,
         'future actual-acceptance prerequisite changed')
    need(spec['emitter_may_invoke_proofs'] is False and spec['emitter_may_stage_gate'] is False,
         'emitter cannot acquire proof/staging authority')
    need(set(spec['inputs']) == set(FIXED_INPUTS), 'input binding set changed')
    raw_inputs, input_paths = {}, []
    for name, expected_sha in FIXED_INPUTS.items():
        path, raw = read_bound(spec['inputs'][name], expected_sha)
        raw_inputs[name] = raw
        input_paths.append(path)
    modules, pending, all_prior, classified = validate_inputs(raw_inputs)
    specs = build_schedule(modules, pending, all_prior)
    first = raw_inputs['first_source']
    check_source_text(first, specs[0])
    need(digest(first) == FIXED_INPUTS['first_source'], 'first source changed')

    output = Path(args.output)
    need(output.is_absolute() and output.resolve() == output, 'output must be canonical absolute')
    need(output.parent == ROOT / 'generated' and output.parent.is_dir() and
         output.parent.resolve() == output.parent, 'output must be a fresh direct child of owned generated/')
    need(re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_.-]{0,95}', output.name) is not None,
         'invalid owned output name')
    need(not output.exists() and not output.is_symlink(), 'output already exists; no overwrite or resume')
    for path in input_paths + [source_path, spec_path]:
        need(not output.is_relative_to(path) and not path.is_relative_to(output),
             'output overlaps input or producer/specification')
    output.mkdir(mode=0o700, parents=False, exist_ok=False)
    try:
        generated = []
        generated.append(write_new(output, 'GENERATION_STARTED.json', json_bytes({
            'schema': 'e8-native9-source-emission-started-v1',
            'status': 'SOURCE_EMISSION_STARTED_NO_PROOFS',
            'producer_sha256': digest(source_raw), 'spec_sha256': digest(spec_raw),
            'output': str(output), 'expected_modules': 200,
        })))
        generated.append(write_new(output, 'provenance/INPUT_SPEC.json', spec_raw))
        generated.append(write_new(output, 'provenance/emit_complete_d2_sources.py', source_raw))
        for name, raw in raw_inputs.items():
            extension = '.lean' if name in (
                'first_source', 'packed_api', 'production_api', 'accepted256_template') else '.json'
            generated.append(write_new(output, 'provenance/' + name + extension, raw))
        blocks, audits = [], []
        for ordinal, cert in enumerate(specs):
            # The reviewed first source is copied, never regenerated by render_source.
            raw = first if ordinal == 0 else render_source(cert)
            check_source_text(raw, cert)
            block = output_binding(cert, raw, ordinal)
            generated.append(write_new(output, 'sources/' + block['path'], raw))
            blocks.append(block)
            audits.append(expanded_audit(cert))
        need(len(blocks) == 200 and sum(x['bytes'] for x in blocks) <= 200 * 4096,
             'source payload bound exceeded')
        need(blocks[0]['source_sha256'] == FIXED_INPUTS['first_source'] and
             blocks[0]['bytes'] == len(first), 'copied first source lost byte identity')
        prior_binding = {
            'schema': 'e8-native9-prior-range-binding-v1',
            'status': 'HISTORICAL_ACCEPTED_AND_PENDING_RESERVATIONS_DISTINGUISHED',
            'original_manifest_sha256': FIXED_INPUTS['prior_manifest'],
            'original_manifest_copy': '../provenance/prior_manifest.json',
            'original_records': len(all_prior),
            'accepted_source_leaves_in_original282': 45,
            'pending_native8_source_leaves': 32,
            'retained_records_not_part_of_source_gap': 65,
            'source_ranges': classified,
            'original_record_values_preserved_in_exact_manifest_copy': True,
            'historical_record_statuses_not_promoted_to_current_acceptance': True,
        }
        generated.append(write_new(output, 'metadata/PRIOR_RANGE_BINDING.json', json_bytes(prior_binding)))
        audit = {
            'schema': 'e8-native9-composite-expanded-endpoint-audit-v1',
            'status': STATUS, 'modules': audits, 'public_endpoint_count': 200,
            'private_decision_count': 793, 'balanced_join_count': 593,
            'kernel_axiom_audit_performed': False,
        }
        generated.append(write_new(output, 'metadata/EXPANDED_ENDPOINT_AUDIT.json', json_bytes(audit)))
        records = [plan_record(b) for b in blocks]
        generated.append(write_new(output, 'metadata/source_plan_records.json', json_bytes({
            'schema': 'e8-native9-proposed-source-plan-records-v1',
            'status': STATUS, 'not_a_frozen_or_executable_gate_plan': True,
            'actual_future_input_pins_required': True,
            'target_order': [b['module'] for b in blocks],
            'modules': {item['module']: item for item in records},
            'target_counts': {
                'modules': 200, 'restoration_modules': 0, 'new_proof_modules': 200,
                'literal_data_modules': 0, 'printed_endpoints': 200,
                'restored_endpoints': 0, 'new_endpoints': 200,
            },
        })))
        manifest = {
            'schema': 'e8-depth2-composite-production-blocks-v1', 'status': STATUS,
            'generator_sha256': digest(source_raw), 'spec_sha256': digest(spec_raw),
            'domain': DOMAIN, 'predicate': PREDICATE, 'options': OPTIONS,
            'new_blocks': blocks,
            'all_prior_records': {
                'path': '../provenance/prior_manifest.json',
                'sha256': FIXED_INPUTS['prior_manifest'],
                'classification_path': '../metadata/PRIOR_RANGE_BINDING.json',
            },
            'historical_accepted_input': pending['native_input'],
            'pending_native8_plan_sha256': FIXED_INPUTS['pending_plan'],
            'pending_native8_target_count': 34, 'pending_native8_D2_target_count': 32,
            'gate_prerequisite': (
                'Bind an actual future accepted intake proving all32 native8 D2 targets. '
                'The historical282 map and pending34 source plan do not supply that acceptance.'),
            'gaps': [list(x) for x in GAPS], 'new_source_indices': 202400,
            'conditional_total_source_indices': DOMAIN,
            'private_decision_count': 793, 'full256_decisions': 787,
            'short_decisions': 6, 'join_count': 593,
            'first_source_copied_byte_identical': True,
            'assembly_rule': (
                'After actual leaf acceptance, unchanged87ff may assemble original and new '
                'accepted endpoints using their real source/object/receipt bindings.'),
            'candidate_predicates_evaluated': False, 'CSR_read': False, 'graph_query': False,
            'Lean_compile': False, 'official_replay': False, 'intake_invoked': False,
            'HeadRigid7_proved': False, 'accepted_objects_created': 0,
        }
        generated.append(write_new(output, 'sources/manifest.json', json_bytes(manifest)))
        generated.append(write_new(output, 'STATUS.json', json_bytes({
            'status': STATUS, 'modules_emitted': 200, 'source_only': True,
            'first_source_sha256': FIXED_INPUTS['first_source'],
            'source_gate_staged': False, 'compiler_or_checker_invoked': False,
            'accepted_count': 0, 'all_source_checks_proved': False, 'HeadRigid7_proved': False,
        })))
        # Rehash every created payload member and every original input before success.
        for item in generated:
            p = output.joinpath(*safe_relative(item['path']).parts)
            need(p.stat().st_size == item['bytes'] and digest(p.read_bytes()) == item['sha256'],
                 'final output readback changed')
        for name, expected_sha in FIXED_INPUTS.items():
            read_bound(spec['inputs'][name], expected_sha)
        need(spec_path.read_bytes() == spec_raw and source_path.read_bytes() == source_raw,
             'producer/specification changed during emission')
        receipt = {
            'schema': 'e8-native9-source-emission-receipt-v1',
            'status': 'SOURCE_EMISSION_PASS_ALL200_UNCOMPILED',
            'proof_acceptance': False, 'producer_sha256': digest(source_raw),
            'spec_sha256': digest(spec_raw), 'source_manifest_sha256': digest(json_bytes(manifest)),
            'modules': 200, 'private_decisions': 793, 'balanced_joins': 593,
            'source_indices': 202400, 'first_source_copied': True,
            'copied_first_source_sha256': FIXED_INPUTS['first_source'],
            'compiler_calls': 0, 'checker_calls': 0, 'predicate_calls': 0,
            'intake_calls': 0, 'graph_queries': 0, 'source_checkout_writes': 0,
            'files': generated,
            'scope': 'Metadata arithmetic and source-byte emission only; future gates remain unexecuted.',
        }
        write_new(output, 'GENERATION_RECEIPT.json', json_bytes(receipt))
        print(json.dumps({
            'status': receipt['status'], 'output': str(output),
            'manifest_sha256': receipt['source_manifest_sha256'],
            'receipt_sha256': digest(json_bytes(receipt)), 'modules': 200,
        }, sort_keys=True))
    except BaseException as error:
        failure = {
            'schema': 'e8-native9-source-emission-failure-v1',
            'status': 'SOURCE_EMISSION_FAILED_PARTIAL_OUTPUT_RETAINED',
            'error_type': type(error).__name__, 'error': str(error),
            'producer_sha256': digest(source_raw), 'spec_sha256': digest(spec_raw),
            'proof_acceptance': False, 'compiler_calls': 0, 'checker_calls': 0,
            'predicate_calls': 0, 'intake_calls': 0, 'graph_queries': 0,
        }
        with (output / 'GENERATION_FAILURE.json').open('xb') as stream:
            stream.write(json_bytes(failure))
        raise


if __name__ == '__main__':
    main()
