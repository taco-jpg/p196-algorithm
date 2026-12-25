"""Read-only source/metadata audit; never imports the producer or executes Lean."""
from pathlib import Path, PurePosixPath
import hashlib
import json
import re
import sys

ROOT = Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
INPUT = ROOT / 'generated/native10_d3_complete_sources_v1'
OUTPUT = ROOT / 'tooling/native10_d3_generated_source_review_v1'
PINS = {
    'GENERATION_RECEIPT.json': 'c95f5f4c97b468e311c1fbd28355126a50d52d75589d54f523c0f9f146cd3ae4',
    'sources/manifest.json': '5b10fd1917153839f9f44d686a7995fc670e9247663dd39814066dfe1812be9c',
    'metadata/source_plan_records.json': 'e4b6e1b2375e11a93aba1426be3fb204cb7282420f0ffb82dfdf1127b1945285',
    'provenance/INPUT_SPEC.json': 'edf0965343c6641ec9d7142772d16be5e635208b814c78790f1c3dd25bf8cf3d',
    'provenance/emit_complete_d3_sources.py': '28ff06080f18b174e4fa6b664aa23adaf1ee1b4203d649e2611d8c8e985c6af0',
}
PARAMETER = 'NeutralNineCap.EightBulkDepthChainProduction.D2Inverse'
PREDICATE = 'NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3'
IMPORTS = ['P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3',
           'P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained']
OPTIONS = ['set_option autoImplicit false', 'set_option Elab.async false',
           'set_option maxHeartbeats 12000000', 'set_option maxRecDepth 1000']
PENDING = 'UNCOMPILED_PENDING_ORIGINAL_STRICT_KERNEL_GATE'
stage = 'start'

def need(condition, label):
    if not condition:
        raise RuntimeError(label)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def read(rel):
    p = INPUT / rel
    need(p.is_file() and not p.is_symlink(), 'regular input file: ' + rel)
    return p.read_bytes()

def parse_arguments(text):
    args = []
    while text.strip():
        text = text.lstrip()
        need(text.startswith('('), 'join argument opens with parenthesis')
        depth = 0
        for i, c in enumerate(text):
            depth += (c == '(') - (c == ')')
            need(depth >= 0, 'balanced join argument')
            if depth == 0:
                args.append(text[:i+1])
                text = text[i+1:]
                break
        else:
            raise RuntimeError('unclosed join argument')
    need(len(args) == 2, 'exactly two join arguments')
    return args

def main():
    global stage
    stage = 'fixed original pins'
    originals = {}
    for path, sha in PINS.items():
        b = read(path)
        need(digest(b) == sha, 'fixed pin: ' + path)
        originals[path] = {'sha256': sha, 'bytes': len(b)}
    receipt = json.loads(read('GENERATION_RECEIPT.json'))
    manifest = json.loads(read('sources/manifest.json'))
    plans = json.loads(read('metadata/source_plan_records.json'))
    expanded = json.loads(read('metadata/EXPANDED_ENDPOINT_AUDIT.json'))
    spec = json.loads(read('provenance/INPUT_SPEC.json'))
    accepted = json.loads(read('provenance/accepted_map.json'))
    accepted_receipt = json.loads(read('provenance/accepted_receipt.json'))
    stage = 'exact output membership and hashes'
    members = receipt['generated_members']
    need(len(members) == 96, '96 generated members')
    names = [x['path'] for x in members]
    need(len(set(names)) == len(names), 'unique member paths')
    for item in members:
        p = PurePosixPath(item['path'])
        need(not p.is_absolute() and p.as_posix() == item['path'] and
             all(x not in ('', '.', '..') for x in p.parts), 'canonical member path')
        b = read(item['path'])
        need(len(b) == item['bytes'] and digest(b) == item['sha256'], 'member pin: ' + item['path'])
    actual = set()
    for p in INPUT.rglob('*'):
        need(not p.is_symlink(), 'no symlink in original generated tree')
        if p.is_file():
            actual.add(p.relative_to(INPUT).as_posix())
    need(actual == set(names) | {'GENERATION_RECEIPT.json'}, 'exact 97 original files')
    stage = 'original provenance input bytes'
    input_records = []
    need(receipt['original_input_pins'] == {k: v['sha256'] for k, v in spec['inputs'].items()}, 'receipt/spec exact input hashes')
    for label, pin in spec['inputs'].items():
        suffix = '.lean' if pin['path'].endswith('.lean') else '.json'
        copy = read('provenance/' + label + suffix)
        original = Path(pin['path'])
        need(original.is_file() and not original.is_symlink(), 'original provenance file: ' + label)
        need(copy == original.read_bytes(), 'copied original bytes: ' + label)
        need(len(copy) == pin['bytes'] and digest(copy) == pin['sha256'], 'input pin: ' + label)
        input_records.append({'label': label, 'bytes': len(copy), 'sha256': pin['sha256']})
    need(len(input_records) == 11 and len(accepted) == 316 and accepted_receipt['pairs'] == 316,
         'eleven original inputs and accepted316')
    need(manifest['accepted_input_map_sha256'] == digest(read('provenance/accepted_map.json')),
         'manifest accepted map')
    need(manifest['accepted_input_receipt_sha256'] == digest(read('provenance/accepted_receipt.json')),
         'manifest accepted receipt')
    need(manifest['accepted_input_plan_sha256'] == digest(read('provenance/accepted_input_plan.json')),
         'manifest accepted plan')
    need(manifest['prior_accepted_indices'] == 576 and manifest['domain'] == 78964,
         'prior count and domain')
    prior = manifest['prior_accepted_blocks']
    need([(x['start'], x['count']) for x in prior] == [(0, 64), (64, 256), (78708, 256)],
         'three distinct original accepted intervals')
    for item in prior:
        old = accepted[item['module']]
        need(item['source_sha256'] == old['source_sha256'] and
             item['object_sha256'] == old['object_sha256'] and
             item['original_provenance'] == old['provenance'] and
             item['original_target_receipt_sha256'] == old['provenance']['target_receipt_sha256'],
             'original source/object/receipt provenance: ' + item['module'])
    template = read('provenance/accepted256_template.lean').decode('utf-8')
    tm = re.search(r'(?m)^private theorem checked \(hI : D2Inverse\) :\n.*?^  decide \+kernel\n',
                   template, re.S | re.M)
    need(tm is not None, 'accepted private checked template')
    template_checked = tm.group(0)
    stage = 'independent restricted source and typed-range reading'
    blocks = manifest['new_blocks']
    need(len(blocks) == len(plans) == len(expanded) == 77, '77 sources and metadata records')
    audits = []
    cursor = 320
    all_checks = []
    all_joins = []
    total_bytes = 0
    for ordinal, (block, plan, ep) in enumerate(zip(blocks, plans, expanded)):
        label = str(ordinal)
        start, count = block['start'], block['count']
        need(start == cursor and count == min(1024, 78708-start), 'earliest exact gap block: ' + label)
        cursor += count
        stem = 'Source%06dCount%06d' % (start, count)
        namespace = 'NeutralNineCap.DepthChainProduction.Depth3.' + stem
        module = 'P196.' + namespace
        rel = module.replace('.', '/') + '.lean'
        b = read('sources/' + rel)
        text = b.decode('utf-8')
        sha = digest(b)
        total_bytes += len(b)
        need(block['ordinal'] == ordinal and block['module'] == module and block['path'] == rel and
             block['source_sha256'] == sha and block['bytes'] == len(b), 'source identity: ' + label)
        need(block['status'] == PENDING and block['object_sha256'] is None and
             block['accepted_receipt_sha256'] is None, 'no acceptance metadata: ' + label)
        need(re.findall(r'(?m)^import (\S+)$', text) == IMPORTS and block['imports'] == IMPORTS,
             'exact imports: ' + label)
        need(re.findall(r'(?m)^set_option .+$', text) == OPTIONS and block['options'] == OPTIONS,
             'exact options: ' + label)
        need(re.findall(r'(?m)^namespace (\S+)$', text) == [namespace] and
             re.findall(r'(?m)^end (\S+)$', text) == [namespace] and
             re.findall(r'(?m)^#print axioms (\S+)$', text) == ['valid'], 'namespace and endpoint: ' + label)
        declarations = list(re.finditer(
            r'(?m)^(private )?theorem ([a-zA-Z0-9_]+) \(hI : D2Inverse\) :(.*?)(?=^(?:private )?theorem |^#print axioms)',
            text, re.S | re.M))
        need(declarations, 'recognized declarations: ' + label)
        prologue = re.sub(r'/\-!.*?\-/', '', text[:declarations[0].start()], flags=re.S)
        prologue_lines = [x for x in prologue.splitlines() if x]
        need(prologue_lines == ['import ' + x for x in IMPORTS] + ['namespace ' + namespace,
             'open P196.PackedRankData', 'open NeutralNineCap.EightBulkDepthChainProduction'] + OPTIONS,
             'no extra prologue declarations: ' + label)
        need(text[declarations[-1].end():] == '#print axioms valid\nend ' + namespace + '\n',
             'no extra suffix declarations: ' + label)
        typed = {}
        checked_records = []
        join_records = []
        intervals = []
        for declaration in declarations:
            private, name, body = declaration.group(1), declaration.group(2), declaration.group(3)
            if name.startswith('checked_'):
                need(private == 'private ', 'private finite check: ' + label)
                cm = re.match(r'\s*rangeCheck \(sourceCheck3 hI\) (\d+) (\d+)=true := by\n', body)
                need(cm is not None, 'finite check type: ' + label)
                s, n = map(int, cm.groups())
                need(0 < n <= 256 and s == start + sum(x['count'] for x in intervals),
                     'distinct adjacent private range: ' + label)
                expected = template_checked.replace('private theorem checked (', 'private theorem ' + name + '(')
                expected = expected.replace(name + '(', name + ' (')
                expected = expected.replace(') 64 256=true', ') %d %d=true' % (s, n))
                expected = expected.replace(')) 64 256 = true', ')) %d %d = true' % (s, n))
                need(declaration.group(0).rstrip() == expected.rstrip(),
                     'exact accepted closed-inverse proof body: ' + label + '/' + name)
                need(name == 'checked_' + str(len(intervals)), 'private check numbering: ' + label)
                typed[name] = (s, n, 0, (name,))
                intervals.append({'start': s, 'count': n})
                checked_records.append({'name': name, 'start': s, 'count': n,
                    'public_parameter_preserved': True, 'closed_inverse_before_decide': True})
            else:
                need(name in ('left_half', 'right_half', 'valid'), 'only range join declarations: ' + label)
                need((private is None) == (name == 'valid'), 'only valid is public: ' + label)
                jm = re.fullmatch(r'\s*ValidRange \(sourceCheck3 hI\) (\d+) (\d+) :=\s*(.*?)\s*', body, re.S)
                need(jm is not None, 'join theorem signature: ' + label)
                s, n = int(jm.group(1)), int(jm.group(2))
                code = ' '.join(jm.group(3).split())
                call = re.match(r'ValidRange\.join \(sourceCheck3 hI\) (\d+) (\d+) (\d+) ', code)
                need(call is not None, 'accepted join call: ' + label)
                call_start, left, right = map(int, call.groups())
                args = parse_arguments(code[call.end():])
                refs = []
                for arg in args:
                    match = re.fullmatch(r'\(rangeCheck_sound _ _ _ \((checked_\d+) hI\)\)', arg)
                    if match is None:
                        match = re.fullmatch(r'\((left_half|right_half) hI\)', arg)
                    need(match is not None and match.group(1) in typed, 'prior typed same-hI argument: ' + label)
                    refs.append(typed[match.group(1)])
                need(call_start == s and n == left+right and refs[0][:2] == (s,left) and
                     refs[1][:2] == (s+left,right), 'typed adjacency and exact sums: ' + label)
                leaves = refs[0][3] + refs[1][3]
                need(len(leaves) == len(set(leaves)), 'no repeated private certificate in join: ' + label)
                typed[name] = (s,n,1+max(refs[0][2],refs[1][2]),leaves)
                join_records.append({'name': name, 'start': s, 'count': n,
                    'left_count': left, 'right_count': right, 'same_hI': True})
        need(typed['valid'][:2] == (start,count) and typed['valid'][2] <= 2 and
             typed['valid'][3] == tuple('checked_' + str(i) for i in range(len(intervals))),
             'public endpoint exact range and balanced complete dependency: ' + label)
        need(len(intervals) in (3,4) and sum(x['count'] for x in intervals) == count and
             intervals == block['private_intervals'] and len(intervals) == block['private_decision_count'] and
             len(join_records) == block['balanced_join_count'] == len(intervals)-1,
             'source interval metadata matches: ' + label)
        endpoint = namespace + '.valid'
        expanded_type = ('forall hI : ' + PARAMETER + ', forall i : Nat, %d <= i -> i < %d + %d -> ' %
                         (start,start,count) + PREDICATE + ' hI i = true')
        need(block['theorem'] == endpoint and block['parameter'] == PARAMETER and
             block['expanded_public_type'] == expanded_type, 'expanded endpoint metadata: ' + label)
        need(ep['module'] == module and ep['private_checks'] == checked_records and
             ep['joins'] == join_records and ep['expanded_public_type'] == expanded_type and
             ep['public_endpoint'] == endpoint and ep['parameter'] == PARAMETER and ep['status'] == PENDING,
             'source-bound expanded audit record: ' + label)
        need(plan['module'] == module and plan['sha256'] == sha and plan['bytes'] == len(b) and
             plan['path'] == 'research/checkpoints/e8-prefix-certificate-recovery/sources/' + rel and
             plan['imports'] == IMPORTS and plan['endpoints'] == [endpoint] and
             plan['private_intervals'] == intervals and plan['classification'] == 'NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE' and
             plan['range'] == {'kind':'source','depth':3,'start':start,'count':count,'parameter':PARAMETER},
             'proposed source-plan record matches actual source: ' + label)
        all_checks.extend(intervals)
        all_joins.extend(join_records)
        audits.append({'ordinal':ordinal,'module':module,'source_sha256':sha,'bytes':len(b),
            'start':start,'count':count,'private_intervals':intervals,'typed_joins':join_records,
            'balanced_join_height':typed['valid'][2],'public_endpoint':endpoint,
            'expanded_public_type':expanded_type,'status':PENDING})
    need(cursor == 78708 and total_bytes == 196304 and len(all_checks) == 307 and len(all_joins) == 230,
         'complete exact source totals')
    need(sum(x['count'] for x in all_checks) == 78388 and
         [x['count'] for x in all_checks].count(256) == 306 and all_checks[-1] == {'start':78656,'count':52},
         '306 full private decisions and final52')
    need(read('sources/' + blocks[0]['path']) == read('provenance/first_source.lean'), 'raw first-prototype copy')
    status = json.loads(read('STATUS.json'))
    need(status['status'] == PENDING and status['P196_status'] == 'UNDECIDED' and
         not status['HeadRigid7_proved'] and not status['native9_success_assumed'] and
         not status['full_range_assembly_generated'] and not status['gate_staged'] and
         all(status[k] == 0 for k in ('checker_calls','compiler_calls','graph_queries','intake_calls','predicate_evaluations')),
         'truthful source-only status')
    return {'schema':'e8-native10-actual-d3-source-output-checks-v1',
        'status':'PASS_ACTUAL_GENERATED_SOURCE_BOUNDS_NO_PROOF_ACCEPTANCE',
        'original_generation':originals,'exact_member_count':97,'generated_payload_member_count':96,
        'original_input_bindings':input_records,'accepted_input_pairs':316,
        'prior_accepted_ranges':[[0,64],[64,320],[78708,78964]],'new_range':[320,78708],
        'totals':{'modules':77,'source_bytes':196304,'indices':78388,'private_decisions':307,
                  'private_decisions256':306,'private_decisions52':1,'balanced_joins':230},
        'all_closed_inverse_bodies_match_accepted_f9badb_template':True,
        'all_same_hI_join_types_checked_as_source_text':True,
        'all_actual_source_and_future_plan_metadata_match':True,
        'first_prototype_copied_byte_identically':True,'per_module':audits,
        'execution_boundary':{'producer_imported_or_invoked':False,'sources_emitted_or_changed':False,
            'compiler_calls':0,'checker_calls':0,'intake_calls':0,'predicate_evaluations':0,
            'graph_queries':0,'source_checkout_mutations':0,'kernel_acceptance_inferred':False},
        'unclosed_prior_audit_observation': 'No closed audit receipt or output directory was present at resume. This report does not claim that unavailable prior audit attempt succeeded.'}

if __name__ == '__main__':
    try:
        result = main()
        path = OUTPUT / 'ACTUAL_SOURCE_CHECKS.json'
        data = (json.dumps(result,indent=2,sort_keys=True)+'\n').encode()
        with path.open('xb') as f:
            f.write(data)
        print(json.dumps({'path':str(path),'sha256':digest(data),'bytes':len(data),'status':result['status']}))
    except Exception as exc:
        failure = {'status':'AUDIT_CHECK_FAILED_NO_INPUT_MUTATION','stage':stage,
                   'error_type':type(exc).__name__,'error':str(exc)}
        path = OUTPUT / 'AUDIT_FAILURE.json'
        with path.open('xb') as f:
            f.write((json.dumps(failure,indent=2)+'\n').encode())
        print(json.dumps(failure))
        sys.exit(1)
