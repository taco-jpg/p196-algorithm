#!/usr/bin/env python3
"""Emit bounded uncompiled D4 certificates from accepted generic and pending D4 source metadata.
No Lean, predicate, graph, intake, subprocess or network action is performed.
The explicit D2Inverse parameter and the closed decision proof are preserved.
"""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import re

ROOT = Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
DOMAIN = 237443
GAP = (1088, 237443)
PREPARED_RANGES = [(0, 64), (64, 1024)]
PRODUCTION = 'P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4'
RETAINED = 'P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained'
MODULE_PREFIX = 'P196.NeutralNineCap.DepthChainProduction.Depth4'
NS_PREFIX = 'NeutralNineCap.DepthChainProduction.Depth4'
PRODUCTION_NS = 'NeutralNineCap.EightBulkDepthChainProduction'
PARAMETER = PRODUCTION_NS + '.D2Inverse'
PREDICATE = PRODUCTION_NS + '.sourceCheck4'
STATUS = 'UNCOMPILED_PENDING_ORIGINAL_STRICT_KERNEL_GATE'
OPTIONS = ['set_option autoImplicit false', 'set_option Elab.async false',
           'set_option maxHeartbeats 12000000', 'set_option maxRecDepth 1000']
FIXED_INPUTS = {'accepted_map': 'ab4639cb504240a75c2d2757cdc4f639beef07b9c4647905a8e97d2419b21324',
 'accepted_receipt': '4ad88619ed2060557bc2d9581ba8f8128b0fda772c07ab208bb56215a7635a06',
 'accepted_input_plan': '22a4cf82125c1f239e828cc0efcf4a8ca9c2e3419a4efa7d2c2e40ce41254d9f',
 'first_source': 'f9a777a7e4f4f267802cb811d9505d1bbff99b8a22a03401545d1c168017f2e1',
 'prototype_scope': 'b35d42a046f804602627ecb833864a3b73cebc556f18d8e8d5a81085dc91634a',
 'first_review': 'ecb62d6f2b41351f27320b9824a1a020fa522713d1e3acf0c29ca60b6ef30d1d',
 'packed_api': '90d0df45f4b8c8bdbd1858bb5a874bf56c3d62d8627c45b85238a337f03ccdc9',
 'accepted_depth3_api': '8fad50294bb2d515c5ee19a22b3d89be8beef2a9365893bca960ddc37c5622f4',
 'pending_production_api': '100d226a5b260c9a29a746599762c9a55bbc9ca92c0a7c7218a98cd8678e62b7',
 'pending_production_review': 'cdbc0c2ef9864f41c7810bf683d7fd146202ae1c27f3d5cea2de6e989a0708f7',
 'pending_dependency_scope': 'ffea0829a2a0317a4a40e67d51e5608f6a153ac5cb3bea0afab16f197ed52d6f',
 'd2_api': '556a4bf505cd3932eebf7f9c3642466615f3d6b9279a9f2cbf6fad6eaccfedc4',
 'retained_api': '95a0e860e82aaa30c55b5068d90572da890d15520595cd7b682bdffc1a24779d',
 'accepted256_template': 'f9badb40625aa7a024370e9950be77a75c5998ffb9b58ae51dbc94eff72c6a2e',
 'prepared64_source': 'b1edecccd3c8d93edf76dba7ccfbf320a588d4d4e37d1a1d2ad040ea6a11be67',
 'prepared1024_source': '002a253e6fd3a2dfb6f0d0ba3711735da9814c3e91e87aa5ef4db0d6011d673d',
 'prepared_source_review': '66e5992567cf55f818a41d13f2c35f56979381d1a60789e7c686cea99bb3692e'}
PENDING_DEPENDENCIES = {'P196.NeutralNineCap.RankDataRecovered.Depth4': 'f29801e379f6037f3637261ce46ace0055018fdd730252d5dbf0e2e954912c1a',
 'P196.NeutralNineCap.RetainedTreeRecovered.Depth4': '090b257aee4ee528767279f6f1441d9721ad6e321d8979563c993517e47ac57f',
 'P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4': '100d226a5b260c9a29a746599762c9a55bbc9ca92c0a7c7218a98cd8678e62b7'}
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
    need(m is not None, 'unexpected D4 source module')
    start, count = int(m.group(1)), int(m.group(2))
    need(0 <= start < start + count <= DOMAIN, 'D4 interval outside domain')
    need(module == module_name(start, count), 'noncanonical D4 source module')
    return start, count


def certificate_plan(start, count):
    need(exact_int(start) and exact_int(count), 'noninteger requested interval')
    need(GAP[0] <= start < start + count <= GAP[1] and count <= 1024,
         'module outside reserved gap or bound')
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
        need(left['start'] + left['count'] == right['start'], 'nonadjacent join')
        node = {'kind': 'join', 'name': name, 'start': left['start'],
                'count': left['count'] + right['count'], 'left': left, 'right': right}
        joins.append(node)
        return node

    root = build(checks, 'valid')
    need(root['start'] == start and root['count'] == count, 'root interval mismatch')
    need(len(joins) == len(checks) - 1, 'join count mismatch')
    names = [x['name'] for x in joins]
    need(len(names) == len(set(names)), 'duplicate internal join name')
    return {'start': start, 'count': count, 'checks': checks, 'joins': joins, 'root': root}


def range_expression(node):
    if node['kind'] == 'leaf':
        return '(rangeCheck_sound _ _ _ (%s hI))' % node['name']
    return '(%s hI)' % node['name']


def render_source(cert):
    start, count = cert['start'], cert['count']
    ns = namespace_name(start, count)
    lines = ['import ' + PRODUCTION, 'import ' + RETAINED, '',
             '/-! Bounded fresh private depth-four certificates joined into one interval.',
             'The public D2 inverse parameter and exact production predicate are preserved.',
             'This source remains uncompiled until its original native acceptance gate. -/',
             'namespace ' + ns, '', 'open P196.PackedRankData',
             'open ' + PRODUCTION_NS, ''] + OPTIONS + ['']
    for node in cert['checks']:
        a, n = node['start'], node['count']
        lines += ['private theorem %s (hI : D2Inverse) :' % node['name'],
                  '    rangeCheck (sourceCheck4 hI) %d %d=true := by' % (a, n),
                  '  change rangeCheck (sourceCheck4',
                  '    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse',
                  '      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) %d %d = true' % (a, n),
                  '  decide +kernel', '']
    for node in cert['joins']:
        if node is cert['root']:
            continue
        left, right = node['left'], node['right']
        lines += ['private theorem %s (hI : D2Inverse) :' % node['name'],
                  '    ValidRange (sourceCheck4 hI) %d %d :=' % (node['start'], node['count']),
                  '  ValidRange.join (sourceCheck4 hI) %d %d %d' % (
                      node['start'], left['count'], right['count']),
                  '    ' + range_expression(left), '    ' + range_expression(right), '']
    lines += ['theorem valid (hI : D2Inverse) : ValidRange (sourceCheck4 hI) %d %d :=' % (start, count)]
    root = cert['root']
    if root['kind'] == 'leaf':
        lines += ['  rangeCheck_sound _ _ _ (%s hI)' % root['name']]
    else:
        left, right = root['left'], root['right']
        lines += ['  ValidRange.join (sourceCheck4 hI) %d %d %d %s %s' % (
            start, left['count'], right['count'], range_expression(left), range_expression(right))]
    lines += ['', '#print axioms valid', 'end ' + ns, '']
    return '\n'.join(lines).encode('utf-8')


def comparable_body(raw):
    text = raw.decode('utf-8')
    # Only the single documentation block and outer blank lines may differ
    # when the immutable first prototype is compared with the renderer.
    need(text.count('/-!') == 1 and text.count('-/') == 1, 'unexpected comment form')
    return re.sub(r'/-!.*?-/', '', text, count=1, flags=re.S).strip()


def check_source_text(raw, cert):
    text = raw.decode('utf-8')
    need(comparable_body(raw) == comparable_body(render_source(cert)),
         'emitted proof text differs from the exact bounded renderer')
    need(re.findall(r'^import (\S+)$', text, re.M) == [PRODUCTION, RETAINED], 'import drift')
    need(re.findall(r'^set_option .+$', text, re.M) == OPTIONS, 'option drift')
    need(re.findall(r'^#print axioms (.+)$', text, re.M) == ['valid'], 'endpoint print drift')
    need(text.count('  decide +kernel\n') == len(cert['checks']), 'decision count drift')
    need(text.count('  change rangeCheck (sourceCheck4\n') == len(cert['checks']),
         'closed-inverse decision conversion missing')
    need(text.count('theorem valid (hI : D2Inverse)') == 1, 'public parameter/type drift')
    need(not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|partial)\b', text),
         'forbidden proof token')
    need('Source%06dCount%06d' % (cert['start'], cert['count']) in text,
         'module/range identity mismatch')


def expanded_audit(cert):
    start, count = cert['start'], cert['count']
    return {
        'module': module_name(start, count), 'status': STATUS,
        'public_endpoint': theorem_name(start, count),
        'parameter': PARAMETER,
        'public_type': 'forall hI : %s, P196.PackedRankData.ValidRange (%s hI) %d %d' % (
            PARAMETER, PREDICATE, start, count),
        'expanded_public_type': 'forall hI : %s, forall i : Nat, %d <= i -> i < %d + %d -> %s hI i = true' % (
            PARAMETER, start, start, count, PREDICATE),
        'private_checks': [{'name': n['name'], 'start': n['start'], 'count': n['count'],
            'public_parameter_preserved': True, 'closed_inverse_before_decide': True}
            for n in cert['checks']],
        'joins': [{'name': n['name'], 'start': n['start'], 'left_count': n['left']['count'],
            'right_count': n['right']['count'], 'count': n['count'], 'same_hI': True}
            for n in cert['joins']],
        'new_predicate_evaluations_during_generation': 0,
    }


def validate_inputs(raws):
    modules = json.loads(raws['accepted_map'])
    receipt = json.loads(raws['accepted_receipt'])
    input_plan = json.loads(raws['accepted_input_plan'])
    scope = json.loads(raws['prototype_scope'])
    first_review = json.loads(raws['first_review'])
    production_review = json.loads(raws['pending_production_review'])
    dependencies = json.loads(raws['pending_dependency_scope'])
    prepared_review = json.loads(raws['prepared_source_review'])
    need(first_review['status'] == 'PASS_SOURCE_API_AND_METADATA_REVIEW_ONLY_KERNEL_PENDING' and
         first_review['source']['sha256'] == FIXED_INPUTS['first_source'] and
         first_review['scope']['sha256'] == FIXED_INPUTS['prototype_scope'],
         'actual prototype source-review binding mismatch')
    need(isinstance(modules, dict) and len(modules) == 316, 'accepted map is not the exact316 map')
    need(receipt['status'] == 'EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION',
         'accepted intake status mismatch')
    need(receipt['pairs'] == 316 and receipt['accepted_target_count'] == 34,
         'accepted intake count mismatch')
    need(receipt['source_plan_sha256'] == FIXED_INPUTS['accepted_input_plan'] and
         receipt['modules_sha256'] == FIXED_INPUTS['accepted_map'], 'accepted intake binding mismatch')
    need(receipt['all_original_bytes_unchanged'] is True and
         receipt['new_mathematical_results_in_this_intake'] == 0,
         'metadata-only intake provenance mismatch')
    need(all(receipt[k] == 0 for k in ('compilers_invoked', 'checkers_invoked', 'graph_queries_invoked')),
         'unexpected intake execution provenance')
    need(isinstance(input_plan, dict), 'invalid original input plan')
    need(scope['schema'] == 'e8-depth4-remaining-source-prototype-scope-v1' and
         scope['prototype_sha256'] == FIXED_INPUTS['first_source'] and
         scope['prototype_bytes'] == len(raws['first_source']), 'prototype scope binding mismatch')
    need(scope['future_gap'] == list(GAP) and scope['future_modules'] == 231 and
         scope['new_indices'] == 236355 and scope['private_decisions'] == 924 and
         scope['joins'] == 693, 'prototype source-only scope mismatch')
    need(scope['prior_prepared_ranges_excluded'] == [[a, a+n] for a, n in PREPARED_RANGES] and
         scope['prior_prepared_ranges_accepted'] is False and scope['accepted_D4_indices'] == 0,
         'prepared calibration ranges must not acquire acceptance')
    need(not any(m.startswith(MODULE_PREFIX + '.') for m in modules),
         'frozen generic input map unexpectedly contains a D4 source certificate')
    checks = {
        'P196.PackedRankData': 'packed_api',
        'P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3': 'accepted_depth3_api',
        'P196.NeutralNineCap.EightBulkDepthTwoProduction': 'd2_api',
        RETAINED: 'retained_api',
        'P196.NeutralNineCap.DepthChainProduction.Depth3.Source000064Count000256': 'accepted256_template',
    }
    for m, key in checks.items():
        need(modules[m]['source_sha256'] == FIXED_INPUTS[key] == digest(raws[key]),
             'accepted generic source/API identity mismatch: ' + m)
    need(production_review['status'] == 'PASS_SOURCE_API_AND_GATE_SCOPE_REVIEW_ONLY_KERNEL_PENDING' and
         production_review['source']['sha256'] == FIXED_INPUTS['pending_production_api'] and
         production_review['three_module_scope']['sha256'] == FIXED_INPUTS['pending_dependency_scope'],
         'pending production source review mismatch')
    need(production_review['bindings']['accepted_Depth3_source'] == FIXED_INPUTS['accepted_depth3_api'] and
         production_review['bindings']['accepted_Depth3_object'] ==
         modules['P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3']['object_sha256'],
         'accepted predecessor pair differs from pending source review')
    need(dependencies['status'] == 'COMPLETE_SOURCE_METADATA_REVIEWED_NO_GATE_STAGED' and
         dependencies['target_order'] == list(PENDING_DEPENDENCIES),
         'pending dependency order/scope mismatch')
    pending = {x['module']: x for x in dependencies['modules']}
    need(set(pending) == set(PENDING_DEPENDENCIES), 'pending dependency set mismatch')
    for module, pin in PENDING_DEPENDENCIES.items():
        need(module not in modules and pending[module]['sha256'] == pin and
             pending[module]['accepted_in_actual316'] is False,
             'pending D4 source must not be promoted into accepted metadata')
    need(digest(raws['pending_production_api']) == PENDING_DEPENDENCIES[PRODUCTION],
         'pending production bytes mismatch')
    production_text = raws['pending_production_api'].decode('utf-8')
    need('abbrev D2Inverse : Prop :=' in raws['accepted_depth3_api'].decode('utf-8') and
         'def sourceCheck4 (hI : D2Inverse) : Nat → Bool :=' in production_text,
         'production API does not expose the same inherited parameter/predicate')
    need(re.findall(r'^import (\S+)$', production_text, re.M) == pending[PRODUCTION]['imports'],
         'pending production imports differ from exact reviewed scope')
    need('theorem all_retained_inverse' in raws['d2_api'].decode('utf-8') and
         'theorem full_range' in raws['retained_api'].decode('utf-8'),
         'accepted closed inverse APIs missing')
    template = raws['accepted256_template'].decode('utf-8')
    need('private theorem checked (hI : D2Inverse)' in template and
         '  change rangeCheck (sourceCheck3\n' in template and
         'NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range' in template and
         template.count('  decide +kernel') == 1, 'accepted closed-inverse template drift')
    need(prepared_review['status'] == 'PASS_SOURCE_API_AND_TEMPLATE_REVIEW_ONLY_KERNEL_PENDING',
         'prepared calibration source review status mismatch')
    reviewed = {x['module']: x for x in prepared_review['sources']}
    selected = {}
    for (a, n), key in zip(PREPARED_RANGES, ['prepared64_source', 'prepared1024_source']):
        module = module_name(a, n)
        need(module not in modules and reviewed[module]['sha256'] == FIXED_INPUTS[key] == digest(raws[key]),
             'prepared calibration source binding mismatch')
        need(reviewed[module]['range'] == {'kind':'source','depth':4,'start':a,'count':n,'parameter':PARAMETER},
             'prepared calibration interval/parameter changed')
        text = raws[key].decode('utf-8')
        need(re.findall(r'^import (\S+)$', text, re.M) == [PRODUCTION, RETAINED] and
             re.findall(r'^set_option .+$', text, re.M) == OPTIONS,
             'prepared calibration imports/options changed')
        need('theorem valid (hI : D2Inverse) : ValidRange (sourceCheck4 hI) %d %d' % (a, n) in text,
             'prepared calibration public type changed')
        selected[module] = {'source_sha256':FIXED_INPUTS[key], 'bytes':len(raws[key]),
                            'input_key':key, 'source_review_sha256':FIXED_INPUTS['prepared_source_review']}
    need(set(reviewed) == set(selected), 'prepared calibration inventory changed')
    return modules, selected, scope


def build_schedule(modules, scope):
    certs, position = [], GAP[0]
    while position < GAP[1]:
        width = min(1024, GAP[1] - position)
        certs.append(certificate_plan(position, width))
        position += width
    need(len(certs) == 231 and sum(x['count'] for x in certs) == 236355, 'new coverage mismatch')
    need(sum(len(x['checks']) for x in certs) == 924, 'private decision count mismatch')
    need(sum(len(x['joins']) for x in certs) == 693, 'balanced join count mismatch')
    need(sum(x['count'] == 1024 for x in certs) == 230 and certs[-1]['count'] == 835,
         'module tail mismatch')
    private = [n for c in certs for n in c['checks']]
    need(sum(n['count'] == 256 for n in private) == 923 and private[-1]['count'] == 67,
         'private decision tail mismatch')
    plan_rows = [{'start': c['start'], 'count': c['count'], 'end': c['start']+c['count'],
                  'private_checks': [{'start': n['start'], 'count': n['count']} for n in c['checks']]}
                 for c in certs]
    need(scope['partition'] == plan_rows, 'original reserved partition mismatch')
    names = [module_name(c['start'], c['count']) for c in certs]
    need(len(set(names)) == 231 and not (set(names) & set(modules)), 'target overlaps accepted module')
    complete = sorted(PREPARED_RANGES + [(c['start'], c['count']) for c in certs])
    position = 0
    for a, n in complete:
        need(a == position and n > 0, 'prepared/new metadata partition gap or overlap')
        position += n
    need(position == DOMAIN and len(complete) == 233, 'complete metadata partition mismatch')
    return certs


def write_new(root, relative, raw):
    path = root / safe_relative(relative)
    need(not path.exists() and not path.is_symlink(), 'output path already exists')
    path.parent.mkdir(parents=True, exist_ok=True)
    need(path.parent.resolve() == path.parent, 'output parent changed to symlink')
    with path.open('xb') as f:
        f.write(raw)
    need(path.read_bytes() == raw, 'output readback mismatch')
    return {'path': str(path.relative_to(root)), 'bytes': len(raw), 'sha256': digest(raw)}


def output_binding(cert, raw, ordinal):
    start, count = cert['start'], cert['count']
    module = module_name(start, count)
    return {
        'ordinal': ordinal, 'kind': 'source', 'depth': 4, 'start': start, 'count': count,
        'module': module, 'path': module.replace('.', '/') + '.lean',
        'source_sha256': digest(raw), 'bytes': len(raw), 'theorem': theorem_name(start, count),
        'parameter': PARAMETER, 'imports': [PRODUCTION, RETAINED], 'options': OPTIONS,
        'private_intervals': [{'start': n['start'], 'count': n['count']} for n in cert['checks']],
        'private_decision_count': len(cert['checks']), 'balanced_join_count': len(cert['joins']),
        'status': STATUS, 'object_sha256': None, 'accepted_receipt_sha256': None,
        'first_prototype_copied_exactly': ordinal == 0,
        'expanded_public_type': expanded_audit(cert)['expanded_public_type'],
    }


def plan_record(block):
    return {
        'module': block['module'],
        'path': 'research/checkpoints/e8-prefix-certificate-recovery/sources/' + block['path'],
        'sha256': block['source_sha256'], 'bytes': block['bytes'], 'imports': block['imports'],
        'endpoints': [block['theorem']],
        'classification': 'NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE',
        'new_mathematical_credit': True,
        'range': {'kind': 'source', 'depth': 4, 'start': block['start'], 'count': block['count'],
                  'parameter': PARAMETER},
        'private_intervals': block['private_intervals'],
        'source_scope': 'At most four private decisions of at most256 indices; each retains hI '
                        'and changes only its proof argument to the accepted closed D2Inverse '
                        'before decide +kernel. Balanced accepted joins use the same hI. '
                        'One valid endpoint; no whole-depth or HeadRigid7 assertion.',
    }


def main():
    if not __debug__:
        raise RuntimeError('Run without Python optimization; safety checks must remain enabled.')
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
    need(spec['schema'] == 'e8-depth4-remaining-source-spec-v1', 'wrong specification schema')
    need(spec['status'] == 'SOURCE_ONLY_EMITTER_NOT_RUN', 'spec must retain source-only status')
    need(spec['producer_sha256'] == digest(source_raw), 'producer source pin mismatch')
    need(spec['domain'] == DOMAIN and spec['gap'] == list(GAP), 'domain/gap changed')
    need(spec['bounds'] == {
        'modules': 231, 'new_indices': 236355, 'private_decisions': 924, 'joins': 693,
        'maximum_indices_per_module': 1024, 'maximum_private_decisions_per_module': 4,
        'maximum_indices_per_decision': 256, 'maximum_balanced_join_depth': 2,
        'maximum_source_bytes': 4096,
    }, 'source bounds changed')
    need(spec['predicate'] == PREDICATE and spec['parameter'] == PARAMETER and
         spec['options'] == OPTIONS, 'proof template or public parameter changed')
    need(spec['accepted_input_pairs'] == 316 and spec['accepted_D4_ranges'] == [] and
         spec['prepared_D4_ranges'] == [list(x) for x in PREPARED_RANGES] and
         spec['prepared_D4_ranges_accepted'] is False and
         spec['pending_D4_dependencies'] == PENDING_DEPENDENCIES and
         spec['pending_D4_dependencies_accepted'] is False, 'generic/prepared input scope changed')
    need(spec['emitter_may_invoke_proofs'] is False and spec['emitter_may_stage_gate'] is False and
         spec['native9_success_assumed'] is False, 'emitter cannot acquire proof/staging authority')
    need(set(spec['inputs']) == set(FIXED_INPUTS), 'input binding set changed')
    raw_inputs, input_paths = {}, []
    for name, expected_sha in FIXED_INPUTS.items():
        path, raw = read_bound(spec['inputs'][name], expected_sha)
        raw_inputs[name] = raw
        input_paths.append(path)
    modules, selected, scope = validate_inputs(raw_inputs)
    certs = build_schedule(modules, scope)
    first = raw_inputs['first_source']
    check_source_text(first, certs[0])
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
            'schema': 'e8-depth4-remaining-source-emission-started-v1',
            'status': 'SOURCE_EMISSION_STARTED_NO_PROOFS',
            'producer_sha256': digest(source_raw), 'spec_sha256': digest(spec_raw),
            'output': str(output), 'expected_modules': 231,
        })))
        generated.append(write_new(output, 'provenance/INPUT_SPEC.json', spec_raw))
        generated.append(write_new(output, 'provenance/emit_remaining_d4_sources.py', source_raw))
        source_inputs = {'first_source', 'packed_api', 'accepted_depth3_api', 'pending_production_api',
                         'd2_api', 'retained_api', 'accepted256_template', 'prepared64_source', 'prepared1024_source'}
        for name, raw in raw_inputs.items():
            extension = '.lean' if name in source_inputs else '.json'
            generated.append(write_new(output, 'provenance/' + name + extension, raw))
        blocks, audits = [], []
        for ordinal, cert in enumerate(certs):
            # The first output is the immutable prototype byte string.
            # Renderer output is compared textually but never substitutes its bytes.
            raw = first if ordinal == 0 else render_source(cert)
            check_source_text(raw, cert)
            need(len(raw) <= 4096, 'individual source payload bound exceeded')
            block = output_binding(cert, raw, ordinal)
            generated.append(write_new(output, 'sources/' + block['path'], raw))
            blocks.append(block)
            audits.append(expanded_audit(cert))
        need(len(blocks) == 231 and sum(x['bytes'] for x in blocks) <= 231 * 4096,
             'source payload bound exceeded')
        need(blocks[0]['source_sha256'] == FIXED_INPUTS['first_source'] and
             (output / 'sources' / blocks[0]['path']).read_bytes() == first,
             'first prototype output was not preserved exactly')

        prior = []
        for m in sorted(selected, key=parse_source_module):
            item = selected[m]
            a, n = parse_source_module(m)
            prior.append({'module': m, 'start': a, 'count': n, 'status': STATUS,
                          'source_sha256': item['source_sha256'], 'bytes':item['bytes'],
                          'source_review_sha256':item['source_review_sha256'],
                          'input_key':item['input_key'], 'accepted':False,
                          'object_sha256':None, 'accepted_receipt_sha256':None})
        manifest = {
            'schema': 'e8-depth4-remaining-uncompiled-source-manifest-v1',
            'status': STATUS, 'producer_sha256': digest(source_raw),
            'spec_sha256': digest(spec_raw), 'domain': DOMAIN, 'new_gap': list(GAP),
            'accepted_input_pairs': 316, 'accepted_input_map_sha256': FIXED_INPUTS['accepted_map'],
            'accepted_input_receipt_sha256': FIXED_INPUTS['accepted_receipt'],
            'accepted_input_plan_sha256': FIXED_INPUTS['accepted_input_plan'],
            'prior_prepared_blocks': prior, 'prior_prepared_indices': 1088,
            'prior_prepared_blocks_accepted': False, 'prior_accepted_D4_indices': 0,
            'pending_D4_dependencies': PENDING_DEPENDENCIES, 'pending_D4_dependencies_accepted': False,
            'new_blocks': blocks, 'new_module_count': 231, 'new_indices': 236355,
            'private_decisions': 924, 'balanced_joins': 693,
            'metadata_partition_covers_domain': True, 'metadata_partition_is_not_a_proof': True,
            'public_parameter': PARAMETER, 'closed_inverse_preserves_same_public_hI': True,
            'first_source_copied_exact': True,
            'accepted_sources_reemitted': False, 'proofs_or_predicates_executed': False,
            'full_range_assembly_included': False, 'HeadRigid7_claimed': False,
            'P196_status': 'UNDECIDED',
        }
        generated.append(write_new(output, 'sources/manifest.json', json_bytes(manifest)))
        generated.append(write_new(output, 'metadata/EXPANDED_ENDPOINT_AUDIT.json', json_bytes(audits)))
        generated.append(write_new(output, 'metadata/source_plan_records.json',
                                   json_bytes([plan_record(b) for b in blocks])))
        generated.append(write_new(output, 'metadata/PRIOR_RANGE_BINDING.json', json_bytes({
            'status': 'READ_ONLY_PREPARED_RANGE_METADATA_NO_ACCEPTANCE',
            'map_sha256': FIXED_INPUTS['accepted_map'], 'receipt_sha256': FIXED_INPUTS['accepted_receipt'],
            'input_plan_sha256': FIXED_INPUTS['accepted_input_plan'],
            'prepared_ranges': [list(x) for x in PREPARED_RANGES], 'prepared_indices': 1088,
            'accepted_D4_ranges': [], 'accepted_D4_indices': 0, 'prepared_ranges_accepted': False,
            'new_gap': list(GAP), 'new_indices': 236355, 'domain': DOMAIN,
            'accepted_source_objects_and_receipts_unchanged': True,
        })))
        generated.append(write_new(output, 'STATUS.json', json_bytes({
            'status': STATUS, 'source_emission_completed': True,
            'new_modules': 231, 'new_indices': 236355, 'private_decisions': 924, 'joins': 693,
            'accepted_earlier_D4_indices': 0, 'prepared_prior_D4_indices': 1088,
            'pending_D4_dependencies_accepted': False, 'original_prototype_copied_exactly': True,
            'source_scope_is_metadata_only': True, 'predicate_evaluations': 0,
            'compiler_calls': 0, 'checker_calls': 0, 'intake_calls': 0,
            'graph_queries': 0, 'source_repo_mutations': 0, 'gate_staged': False,
            'native9_success_assumed': False, 'full_range_assembly_generated': False,
            'HeadRigid7_proved': False, 'P196_status': 'UNDECIDED',
        })))
        for name, expected_sha in FIXED_INPUTS.items():
            _, again = read_bound(spec['inputs'][name], expected_sha)
            need(again == raw_inputs[name], 'input changed during emission: ' + name)
        need(source_path.read_bytes() == source_raw and spec_path.read_bytes() == spec_raw,
             'producer/specification changed during emission')
        for entry in generated:
            path = output / entry['path']
            need(path.is_file() and not path.is_symlink() and
                 path.stat().st_size == entry['bytes'] and digest(path.read_bytes()) == entry['sha256'],
                 'generated member readback mismatch')
        receipt = {
            'schema': 'e8-depth4-remaining-source-emission-receipt-v1',
            'status': 'SOURCE_EMISSION_PASS_NO_PROOF_EXECUTION',
            'producer_sha256': digest(source_raw), 'spec_sha256': digest(spec_raw),
            'original_input_pins': FIXED_INPUTS, 'accepted_input_pairs': 316,
            'output': str(output), 'new_modules': 231, 'new_indices': 236355,
            'private_decisions': 924, 'balanced_joins': 693,
            'maximum_private_decision_indices': 256, 'maximum_decisions_per_module': 4,
            'maximum_module_indices': 1024,
            'first_source_original_sha256': digest(first),
            'first_output_sha256': blocks[0]['source_sha256'],
            'input_bytes_unchanged': True, 'all_output_members_read_back': True,
            'generated_members': generated, 'source_bytes': sum(x['bytes'] for x in blocks),
            'emitter_proof_calls': 0, 'emitter_predicate_evaluations': 0,
            'emitter_intake_calls': 0, 'emitter_graph_queries': 0,
            'emitter_subprocess_or_network_calls': 0,
            'repo_or_workflow_mutations': 0, 'native9_success_assumed': False,
            'full_range_assembly_generated': False, 'HeadRigid7_proved': False,
        }
        rec = write_new(output, 'GENERATION_RECEIPT.json', json_bytes(receipt))
        print(json.dumps({'status': receipt['status'], 'output': str(output),
                          'receipt_sha256': rec['sha256'], 'modules': 231, 'indices': 236355,
                          'decisions': 924, 'joins': 693}, sort_keys=True))
    except BaseException as exc:
        failure = {'schema': 'e8-depth4-remaining-source-emission-failure-v1',
                   'status': 'SOURCE_EMISSION_FAILED_NO_PROOF_EXECUTION',
                   'producer_sha256': digest(source_raw), 'spec_sha256': digest(spec_raw),
                   'error_type': type(exc).__name__, 'error': str(exc),
                   'proof_or_predicate_calls': 0, 'partial_output_preserved': True}
        failure_path = output / 'GENERATION_FAILURE.json'
        if not failure_path.exists():
            failure_path.write_bytes(json_bytes(failure))
        raise


if __name__ == '__main__':
    main()
