#!/usr/bin/env python3
"""Serialize retained FREE65 literals and complete Lean implication statements.

This program does not import an extractor, evaluate a decimal transition,
classify a state, invoke Lean, or change any retained input.  The generated
closed decisions remain uninvoked source obligations.
"""
from pathlib import Path
from collections import defaultdict, Counter
import hashlib
import json
import time

BASE = Path('/workspace/scratch/494839441414')
PREP = BASE / 'frontier_free65_finite_author'
OUT = PREP / 'generated01'
NS = 'W20ScalarT240.Terminal22Selected16Free65'
STEM = 'Terminal22Selected16Free65'
PREFIX = 'P196.W20ScalarT240.'
PART_ROWS = 32
GROUP_PARTS = 8
MAX_FILES = 1300
MAX_BYTES = 256 * 1024 * 1024
INPUTS = {
    'levels': (BASE / 'frontier_free65_edge_resume_execution01/NEW_LEVELS.jsonl',
        'a47db38666d41a461047fea423f8ca8385cb7fdb', 13161135,
        'fdabed2ac39321b23dd2b8f7e020112ab6e1002c89aa1490039f5eb0b3a8ae36'),
    'shorter_stops': (BASE / 'frontier_free65_edge_execution01/EXTERNAL_PROVIDERS.jsonl',
        '4b5c8cc321011adc512dae8638ac53f046382493', 4899528,
        None),
    'result': (BASE / 'frontier_free65_edge_resume_execution01/RESULT.json',
        'f373a7c372f89f341914d3d7dde52815055ac712', 12702,
        'b1d38d531c621ecd08db13c69319d354affd06bd54787767d9919b48de776e10'),
}
REFERENCES = {
    'PrefixTreeMembership': BASE / 'frontier_terminal65_negative_certificate/reference/PrefixTreeMembership.lean.txt',
    'PrefixTreeForest': Path('/dev/shm/semantic_preimage171_earlier_closure/generated/reference/PrefixTreeForest.lean.txt'),
    'ActualGuardedTripleForests': BASE / 'frontier_free65_edge_preparation/reference/ActualGuardedTripleForests.lean.txt',
    'Terminal22TenOneEightEighteenNextColumnGuards': Path('/dev/shm/semantic_preimage171_earlier_closure/generated/reference/Terminal22TenOneEightEighteenNextColumnGuards.lean.txt'),
    'Terminal53Stronger79LateDeltaFinite': BASE / 'frontier_free65_edge_preparation/reference/Terminal53Stronger79LateDeltaFinite.lean.txt',
    'Terminal53Stronger79LateDeltaGuards': BASE / 'semantic_third79_certificate_preparation/generated_late_delta_attempt01/source/P196/W20ScalarT240/Terminal53Stronger79LateDeltaGuards.lean.txt',
    'Terminal53Stronger79CertificateConsumer': BASE / 'semantic_third79_certificate_preparation/source/P196/W20ScalarT240/Terminal53Stronger79CertificateConsumer.lean.txt',
}
EXPECTED_REFERENCES = {
    'PrefixTreeForest': '2ec31051e51a7ab287a3d417fe5e7216b0aa1b38',
    'ActualGuardedTripleForests': 'fd61c382a81f78e343d72d8904cb375bd44f09b1',
    'Terminal22TenOneEightEighteenNextColumnGuards': '593a9159a10751c1c8bb1dc3be34a1a34eeb34ef',
    'Terminal53Stronger79LateDeltaFinite': '5249c75d6a1b48e5c8d8d41e19e0ed4ca8897b15',
}

def pin(raw):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
            'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}

def check(condition, label):
    if not condition:
        raise AssertionError(label)

def read_exact(record):
    path, git_blob, size, sha = record
    raw = path.read_bytes()
    actual = pin(raw)
    check(actual['git_blob'] == git_blob and actual['bytes'] == size, 'input identity: ' + str(path))
    check(sha is None or actual['sha256'] == sha, 'input sha256: ' + str(path))
    return raw, actual

def encode(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode()

written = []
written_bytes = 0

def write(relative, raw):
    global written_bytes
    if isinstance(raw, str):
        raw = raw.encode()
    check(len(written) < MAX_FILES, 'file count cap')
    check(written_bytes + len(raw) <= MAX_BYTES, 'aggregate output cap')
    path = OUT / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as handle:
        handle.write(raw)
    row = {'path': relative, **pin(raw)}
    written.append(row)
    written_bytes += len(raw)
    return row

def list_nat(row):
    return '[' + ','.join(map(str, row)) + ']'

def list_rows(rows):
    if not rows:
        return '[]'
    return '[' + ',\n  '.join(list_nat(row) for row in rows) + ']'

def tree(rows):
    if not rows:
        return '.empty'
    mid = len(rows) // 2
    return '(.node ' + tree(rows[:mid]) + ' ' + list_nat(rows[mid]) + ' ' + tree(rows[mid+1:]) + ')'

def right_append(names):
    check(bool(names), 'nonempty append')
    answer = names[-1]
    for name in reversed(names[:-1]):
        answer = name + ' ++ (' + answer + ')'
    return answer

def combine(s, proofs, early):
    check(bool(proofs), 'nonempty proof composition')
    answer = proofs[-1]
    head = ('append_guarded_triple_sources ' + str(s) + ' _ _ _ _ _ _ _ '
            if early else 'append_sources ' + str(s) + ' _ _ _ _ ')
    for proof in reversed(proofs[:-1]):
        answer = '(' + head + proof + '\n    ' + answer + ')'
    return answer

def claim(s, rows, early):
    n = s + 1
    if early:
        return ('guardedTripleForestStepClaim ' + str(s) + ' ' + rows + '\n'
                '      (oneStops ' + str(n) + ') (twoStops ' + str(n) + ')\n'
                '      (.join (threeStops ' + str(n) + ') joined' + str(n) + ')\n'
                '      (fun _ _ => true) (oneGuard ' + str(n) + ')')
    return ('forestStepClaim ' + str(s) + ' ' + rows + ' joined' + str(n) + '\n'
            '      (Terminal53Stronger79.terminalGuard ' + str(n) + ')')

source_index = []
declarations = defaultdict(list)
public_records = []

class Module:
    def __init__(self, suffix, imports, phase=None, category=None):
        self.name = STEM + suffix
        self.imports = imports
        self.phase = phase
        self.category = category
        self.text = ''.join('import ' + PREFIX + name + '\n' for name in imports)
        self.text += ('\nnamespace ' + NS + '\n'
            'open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest\n'
            'open ActualGuardedTripleForests\n'
            'set_option autoImplicit false\n'
            'set_option Elab.async false\n'
            'set_option maxHeartbeats 16000000\n'
            'set_option maxRecDepth 100000\n\n')
        self.records = []
        self.prints = []

    def decl(self, name, signature, body, printed=False, public=False):
        if body.startswith('  by\n'):
            separator = ' := '
            body = body[2:]
        else:
            separator = ' :=\n'
        full = signature + separator + body + '\n'
        start = len(self.text.encode())
        self.text += full + '\n'
        record = {'name': NS + '.' + name, 'kind': signature.split()[0],
                  'signature': signature, 'separator': separator, 'body': body,
                  'full': full, 'full_pin': pin(full.encode()),
                  'byte_start': start, 'byte_end': start + len(full.encode()),
                  'printed': printed, 'public_consumer_api': public}
        self.records.append(record)
        if printed:
            self.prints.append(NS + '.' + name)
        if public:
            public_records.append(record)

    def finish(self):
        self.text += ''.join('#print axioms ' + name + '\n' for name in self.prints)
        self.text += '\nend ' + NS + '\n'
        check('sorry' not in self.text and 'native_decide' not in self.text, 'forbidden proof placeholder')
        relative = 'source/P196/W20ScalarT240/' + self.name + '.lean.txt'
        source = write(relative, self.text)
        for record in self.records:
            record['source_module'] = PREFIX + self.name
            record['source_path'] = relative
            record['source_pin'] = {key: source[key] for key in ('git_blob', 'bytes', 'sha256')}
            check(self.text.encode()[record['byte_start']:record['byte_end']] == record['full'].encode(),
                  'complete declaration interval')
        declarations[self.phase if self.phase is not None else 'common'].extend(self.records)
        source_index.append({**source, 'module': PREFIX + self.name, 'namespace': NS,
            'imports': [PREFIX + name for name in self.imports], 'phase': self.phase,
            'category': self.category, 'declarations': len(self.records),
            'axiom_commands': self.prints, 'source_status': 'NOT_INVOKED'})

def main():
    started = time.monotonic()
    check(not OUT.exists(), 'exclusive output already exists')
    input_raw = {}
    input_pins = {}
    for name, record in INPUTS.items():
        raw, actual = read_exact(record)
        input_raw[name] = raw
        input_pins[name] = {'path': str(record[0]), **actual}
    levels = [json.loads(line) for line in input_raw['levels'].splitlines()]
    check([r['phase'] for r in levels] == list(range(25, 66)), 'exact 41 source phases')
    rowmap = {}
    for level in levels:
        s = level['phase']
        rows = [tuple(row) for row in level['rows']]
        check(rows == sorted(set(rows)), 'ordered unique physical rows at ' + str(s))
        check(all(len(q) == level['depth'] and all(type(x) is int and 0 <= x <= 18 for x in q)
                  for q in rows), 'literal depth/digit range')
        rowmap[s] = rows
    check(sum(map(len, rowmap.values())) == 246390 and not rowmap[65], 'combined source scope')
    result = json.loads(input_raw['result'])
    check(result['status'] == 'COMPLETE_EDGE_OBLIGATIONS_WITH_EXPLICIT_PROVIDER_GAPS', 'completed extraction status')
    stops = defaultdict(set)
    stop_rows = []
    counts = Counter()
    for ordinal, line in enumerate(input_raw['shorter_stops'].splitlines()):
        row = json.loads(line)
        kind = row['provider']['kind']
        counts[kind] += 1
        if kind not in ('ONE_NEGATIVE', 'TWO_NEGATIVE', 'THIRD_NEGATIVE'):
            continue
        s = row['state']['phase']
        q = tuple(row['provider']['prefix'])
        depth = 15 - ((s-1)//4-5)
        trim = {'ONE_NEGATIVE': 2, 'TWO_NEGATIVE': 1, 'THIRD_NEGATIVE': 0}[kind]
        check(25 <= s <= 52 and len(q) == depth-trim, 'shorter phase/depth')
        check(all(type(x) is int and 0 <= x <= 18 for x in q), 'shorter digit bounds')
        stops[(kind,s)].add(q)
        stop_rows.append({'original_line_ordinal': ordinal, 'phase': s, 'kind': kind,
                          'prefix': list(q), 'state': row['state'], 'provider': row['provider']})
    check(len(stop_rows) == 8618 and sum(map(len, stops.values())) == 829, 'exact shorter stops')
    references = []
    for name, path in REFERENCES.items():
        raw = path.read_bytes()
        actual = pin(raw)
        check(name not in EXPECTED_REFERENCES or actual['git_blob'] == EXPECTED_REFERENCES[name],
              'reference identity ' + name)
        references.append((name, raw, actual))
    OUT.mkdir(parents=True)
    write('GENERATION_STARTED.json', encode({'schema': 'p196-free65-finite-generation-started-v1',
        'inputs': input_pins, 'source_generator': pin(Path(__file__).read_bytes()),
        'operation': 'saved literal serialization only', 'transition_calls': 0,
        'classification_calls': 0, 'compiler_calls': 0}))
    for name, raw, actual in references:
        write('reference/' + name + '.lean.txt', raw)
    guards = Module('Guards', ['ActualGuardedTripleForests',
        'Terminal22TenOneEightEighteenNextColumnGuards', 'Terminal53Stronger79LateDeltaFinite'], category='guard aliases')
    guards.decl('oneGuard', 'def oneGuard (s : Nat) (q : List Nat) : Bool',
        '  Terminal22TenOneEightEighteenNextColumn.extendedGuard s q', public=True)
    guards.finish()
    stopmod = Module('Stops', [STEM+'Guards'], category='explicit unresolved shorter provider literals')
    for short, kind in [('one','ONE_NEGATIVE'),('two','TWO_NEGATIVE'),('three','THIRD_NEGATIVE')]:
        body = '  match s with\n'
        for s in range(25, 66):
            rows = sorted(stops.get((kind,s), set()))
            if rows:
                body += '  | ' + str(s) + ' => .leaf ' + tree(rows) + '\n'
        body += '  | _ => .leaf .empty'
        stopmod.decl(short+'Stops', 'def '+short+'Stops (s : Nat) : Forest', body, public=True)
    stopmod.finish()
    for s, rows in rowmap.items():
        module = Module('Tree'+str(s), [STEM+'Stops'], s, 'literal balanced prefix tree')
        module.decl('freshTree'+str(s), 'def freshTree'+str(s)+' : PrefixTree', '  '+tree(rows))
        module.decl('freshAt'+str(s), 'def freshAt'+str(s)+' : List (List Nat)',
            '  members freshTree'+str(s), public=True)
        joined = ('.join (Terminal53Stronger79LateDelta.forests '+str(s)+') (.leaf freshTree'+str(s)+')'
                  if s >= 53 else '.leaf freshTree'+str(s))
        module.decl('joined'+str(s), 'def joined'+str(s)+' : Forest', '  '+joined, public=True)
        module.decl('at'+str(s), 'def at'+str(s)+' : List (List Nat)',
            '  forestMembers joined'+str(s), public=True)
        module.finish()
    partitions = []
    part_count = 0
    group_count = 0
    for s in range(25,65):
        rows = rowmap[s]
        early = s <= 52
        parts = [rows[i:i+PART_ROWS] for i in range(0,len(rows),PART_ROWS)]
        groups = [parts[i:i+GROUP_PARTS] for i in range(0,len(parts),GROUP_PARTS)]
        group_names = []
        group_proofs = []
        imports = [STEM+'Tree'+str(s)]
        for g, chunks in enumerate(groups):
            suffix = 'Group'+str(s)+'_'+str(g).zfill(3)
            module = Module(suffix, [STEM+'Tree'+str(s+1)], s, 'bounded complete finite implications')
            names = []
            proofs = []
            for within, chunk in enumerate(chunks):
                ordinal = g*GROUP_PARTS + within
                tag = str(s)+'_'+str(ordinal).zfill(4)
                name = 'partRows'+tag
                proof = 'partStep'+tag
                names.append(name)
                proofs.append(proof)
                module.decl(name, 'def '+name+' : List (List Nat)', '  '+list_rows(chunk))
                finite_name = 'guardedTripleForestStepClaim' if early else 'forestStepClaim'
                module.decl(proof, 'theorem '+proof+' :\n    '+claim(s,name,early),
                    '  by\n  unfold '+finite_name+'\n  decide +kernel')
                partitions.append({'phase':s,'part':ordinal,'module':PREFIX+STEM+suffix,
                    'source_range':[ordinal*PART_ROWS,ordinal*PART_ROWS+len(chunk)],
                    'rows':len(chunk),'literal_pin':pin((list_rows(chunk)+'\n').encode()),
                    'both_carries':True,'full_partialEdgeB':True,'full_actual_guard':True,
                    'source_gate':'true' if early else None})
                part_count += 1
            gname='groupRows'+str(s)+'_'+str(g).zfill(3)
            gproof='groupStep'+str(s)+'_'+str(g).zfill(3)
            module.decl(gname,'def '+gname+' : List (List Nat)','  '+right_append(names))
            module.decl(gproof,'theorem '+gproof+' :\n    '+claim(s,gname,early),
                '  by\n  unfold '+gname+'\n  exact '+combine(s,proofs,early),printed=True)
            module.finish()
            group_names.append(gname)
            group_proofs.append(gproof)
            imports.append(STEM+suffix)
            group_count += 1
        check([q for part in parts for q in part] == rows, 'exact phase partition')
        module=Module('Step'+str(s),imports,s,'composition of finite parts and retained old forest theorem')
        module.decl('partition'+str(s),'theorem partition'+str(s)+' : freshAt'+str(s)+' =\n    '+right_append(group_names),
            '  by\n  rfl')
        module.decl('freshStep'+str(s),'theorem freshStep'+str(s)+' :\n    '+claim(s,'freshAt'+str(s),early),
            '  by\n  rewrite [partition'+str(s)+']\n  exact '+combine(s,group_proofs,early),printed=True)
        if early:
            body='  by\n  exact freshStep'+str(s)
        else:
            body=('  by\n'
                '  have oldStep := Terminal53Stronger79LateDelta.steps '+str(s)+' (by decide) (by decide)\n'
                '  have oldExtended := extend_right '+str(s)+'\n'
                '    (forestMembers (Terminal53Stronger79LateDelta.forests '+str(s)+'))\n'
                '    (Terminal53Stronger79LateDelta.forests '+str(s+1)+') (.leaf freshTree'+str(s+1)+')\n'
                '    (Terminal53Stronger79.terminalGuard '+str(s+1)+') oldStep\n'
                '  exact append_sources '+str(s)+'\n'
                '    (forestMembers (Terminal53Stronger79LateDelta.forests '+str(s)+')) freshAt'+str(s)+'\n'
                '    joined'+str(s+1)+' (Terminal53Stronger79.terminalGuard '+str(s+1)+')\n'
                '    oldExtended freshStep'+str(s))
        module.decl('step'+str(s),'theorem step'+str(s)+' :\n    '+claim(s,'at'+str(s),early),
            body,printed=True,public=True)
        module.finish()
    final=Module('Finite',[STEM+'Step'+str(s) for s in range(25,65)],category='public finite aggregate')
    body='  match s with\n'+''.join('  | '+str(s)+' => joined'+str(s)+'\n' for s in range(25,66))+'  | _ => .leaf .empty'
    final.decl('forests','def forests (s : Nat) : Forest',body,public=True)
    final.decl('at','def at (s : Nat) : List (List Nat)','  forestMembers (forests s)',public=True)
    early_type=('theorem steps (s : Nat) (hs25 : 25≤s) (hs52 : s≤52) :\n'
        '    guardedTripleForestStepClaim s (at s) (oneStops (s+1)) (twoStops (s+1))\n'
        '      (.join (threeStops (s+1)) (forests (s+1)))\n'
        '      (fun _ _ => true) (oneGuard (s+1))')
    def cases_body(lo,hi):
        return ('  by\n  have hphase : '+ ' ∨ '.join('s='+str(s) for s in range(lo,hi+1))+' := by omega\n'
            '  rcases hphase with '+ ' | '.join('rfl' for s in range(lo,hi+1))+'\n'+
            '\n'.join('  · exact step'+str(s) for s in range(lo,hi+1)))
    final.decl('steps',early_type,cases_body(25,52),printed=True,public=True)
    final.decl('lateSteps',('theorem lateSteps (s : Nat) (hs53 : 53≤s) (hs64 : s≤64) :\n'
        '    forestStepClaim s (at s) (forests (s+1))\n'
        '      (Terminal53Stronger79.terminalGuard (s+1))'),cases_body(53,64),printed=True,public=True)
    final.decl('empty65','theorem empty65 : forestMembers (forests 65)=[]','  by\n  rfl',printed=True,public=True)
    final.finish()
    check(part_count==7722 and group_count==983 and len(source_index)==1067,'frozen finite scope')
    ownmodules={r['module'] for r in source_index}
    ordered=set()
    for row in source_index:
        check(all(name not in ownmodules or name in ordered for name in row['imports']), 'topological source order')
        ordered.add(row['module'])
    declaration_indices=[]
    for phase, records in declarations.items():
        declaration_indices.append(write('api/DECLARATIONS_'+str(phase)+'.json',encode({
            'schema':'p196-free65-complete-declarations-v1','phase':phase,'records':records})))
    api=write('PUBLIC_API.json',encode({'schema':'p196-free65-finite-public-api-v1',
        'namespace':NS,'records':public_records,'source_status':'NOT_INVOKED',
        'shorter_provider_exclusions':'EXPLICIT_EXTERNAL_OBLIGATIONS_NOT_PROVED_HERE'}))
    declaration_index=write('COMPLETE_DECLARATION_INDEX.json',encode({
        'schema':'p196-free65-complete-declaration-index-v1','files':declaration_indices,
        'declarations':sum(map(len,declarations.values()))}))
    source=write('SOURCE_INDEX.json',encode({'schema':'p196-free65-finite-source-index-v1',
        'files':source_index,'modules':len(source_index),'source_bytes':sum(r['bytes'] for r in source_index),
        'declarations':sum(r['declarations'] for r in source_index),
        'axiom_commands':sum(len(r['axiom_commands']) for r in source_index),'source_status':'NOT_INVOKED'}))
    partition_index=write('PARTITIONS.json',encode({'schema':'p196-free65-partition-bindings-v1',
        'max_rows':32,'max_parts_per_group':8,'parts':partitions,'input_levels':input_pins['levels']}))
    stop_index=write('SHORTER_STOP_BINDINGS.json',encode({'schema':'p196-free65-shorter-stop-bindings-v1',
        'input':input_pins['shorter_stops'],'occurrences':len(stop_rows),'unique':829,
        'kind_counts':dict(counts),'records':stop_rows,
        'qualification':'Literal provider membership only; no shorter exclusion theorem is claimed.'}))
    comparison=write('AUTHOR_COMPARISON.json',encode({'schema':'p196-free65-author-comparison-v1',
        'status':'SOURCE_SERIALIZATION_STATIC_CHECKS_PASS_NATIVE_NOT_INVOKED','inputs':input_pins,
        'literal_rows':246390,'both_bit_obligations':492780,'parts':part_count,'groups':group_count,
        'modules':len(source_index),'source_bytes':sum(r['bytes'] for r in source_index),
        'declarations':sum(r['declarations'] for r in source_index),
        'printed_endpoints':sum(len(r['axiom_commands']) for r in source_index),
        'shorter_occurrences':8618,'shorter_unique_literals':829,'new_actual_helpers':0,
        'old_late_steps_reused':list(range(53,65)),
        'all_phase_partitions_exact':True,'all_declaration_intervals_exact':True,
        'all_imports_topological':True,'all_digit_and_depth_bounds_pass':True,
        'full_edge_and_guard_premises':True,'saved_absence_used_as_premise':False,
        'source_generation_uses_transition_functions':False,'transition_calls':0,'classification_calls':0,
        'compiler_calls':0,'predicate_or_kernel_evaluations':0,
        'source_status':'NOT_INVOKED','elapsed_seconds':time.monotonic()-started,
        'scope_qualification':'Complete finite implication source only. Shorter stop exclusions and native checks remain separate.'}))
    files=list(written)
    write('FILE_INDEX.json',encode({'schema':'p196-free65-finite-author-file-index-v1','files':files,
        'source_index':source,'public_api':api,'declaration_index':declaration_index,
        'partitions':partition_index,'shorter_stops':stop_index,'comparison':comparison}))
    print(json.dumps({'status':'SOURCE_GENERATION_COMPLETE_NOT_INVOKED','output':str(OUT),
        'source_index':source,'public_api':api,'comparison':comparison,
        'modules':len(source_index),'parts':part_count,'groups':group_count,
        'written_files':len(written),'written_bytes':written_bytes,
        'elapsed_seconds':time.monotonic()-started}))

if __name__ == '__main__':
    main()
