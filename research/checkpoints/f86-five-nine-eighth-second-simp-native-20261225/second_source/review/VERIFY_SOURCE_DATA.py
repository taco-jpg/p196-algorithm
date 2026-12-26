"""Independent read-only source/custody checks. No Lean or model execution.

This program never imports the authored checker or calculation program. It
reads already-frozen calculation rows only; it does not calculate transitions.
"""
from pathlib import Path
import argparse
import ast
import hashlib
import json
import re
import stat

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--packet', type=Path, required=True,
                    help='A separate materialization of the exact76-file candidate, without review additions')
PACKET = parser.parse_args().packet.resolve()
ROOT = 'research/checkpoints/f86-five-nine-eighth-second-support-source-20261225'
CANDIDATE = '9e2487486806156628a06be6f4f747a5f60e1be7'
ACCEPTED = '435e84209b4311a1f77a254e258ea1d94f17fa50'
MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenFiveNineEighthSecondSupport'
NAME = 'actual196_0001000_eleven_five_nine_eighth_second_support'
PRIOR = 'P196.Actual196NongrowthAdjacency.OuterElevenFiveNineSeventhSupport'
checks = []

def check(name, condition, detail=None):
    row = {'name': name, 'passed': bool(condition)}
    if detail is not None:
        row['detail'] = detail
    checks.append(row)

def read(name):
    return (PACKET / name).read_bytes()

def js(name):
    return json.loads(read(name))

def pin(body):
    return {'bytes': len(body), 'sha256': hashlib.sha256(body).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(body)).encode() + b'\0' + body).hexdigest()}

def compact(s):
    return re.sub(r'\s+', '', s)

def strip_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text[i:i+2] == '/-':
            depth += 1; i += 2
        elif depth and text[i:i+2] == '-/':
            depth -= 1; i += 2
        elif depth:
            i += 1
        elif text[i:i+2] == '--':
            k = text.find('\n', i)
            i = len(text) if k < 0 else k
        else:
            out.append(text[i]); i += 1
    assert depth == 0
    return ''.join(out)

def imports(text):
    return [x for line in re.findall(r'^import\s+([^\n]+)', strip_comments(text), re.M) for x in line.split()]

def after_name_header(text, marker):
    start = text.index(marker) + len(marker)
    end = text.index(':=', start)
    return text[start:end].rstrip()

def telescope(header):
    depth = 0
    for i, c in enumerate(header):
        if c in '({[': depth += 1
        elif c in ')}]': depth -= 1
        elif c == ':' and depth == 0:
            return header[:i].rstrip(), header[i+1:].strip()
    raise ValueError('no top-level type colon')

def outer_binders(s):
    groups, start, depth = [], None, 0
    for i, c in enumerate(s):
        if c == '(':
            if depth == 0: start = i
            depth += 1
        elif c == ')':
            depth -= 1
            if depth == 0: groups.append(s[start+1:i])
    assert depth == 0
    return groups

def definition_body(text, name):
    start = text.index('def ' + name + ' ')
    start = text.index(':=', start) + 2
    end = text.index('\n\n', start)
    return text[start:end].strip()

def peel(s):
    s = s.strip()
    while s.startswith('('):
        depth = 0; end = None
        for i, c in enumerate(s):
            if c == '(': depth += 1
            elif c == ')':
                depth -= 1
                if depth == 0: end = i; break
        if end != len(s)-1: break
        s = s[1:-1].strip()
    return s

def logic_ast(s):
    s = peel(s)
    for op in ['→', '∨', '∧']:
        depth = 0
        for i, c in enumerate(s):
            if c == '(': depth += 1
            elif c == ')': depth -= 1
            elif c == op and depth == 0:
                return [op, logic_ast(s[:i]), logic_ast(s[i+1:])]
    return compact(s)

def literal_dnf(node):
    if isinstance(node, str):
        m = re.fullmatch(r'([a-z]+)=(\d+)', node)
        assert m, node
        return [{m.group(1): int(m.group(2))}]
    op, a, b = node
    aa, bb = literal_dnf(a), literal_dnf(b)
    if op == '∨': return aa + bb
    assert op == '∧'
    out = []
    for x in aa:
        for y in bb:
            assert all(k not in x or x[k] == v for k, v in y.items())
            out.append({**x, **y})
    return out

def expand_call(conclusion, name, parameters, body):
    start = conclusion.index(name)
    i = start + len(name)
    args = []
    for _ in parameters:
        while conclusion[i].isspace(): i += 1
        assert conclusion[i] == '(', (name, conclusion[i:i+80])
        first = i; depth = 0
        while i < len(conclusion):
            if conclusion[i] == '(': depth += 1
            elif conclusion[i] == ')':
                depth -= 1
                if depth == 0:
                    i += 1; break
            i += 1
        args.append(conclusion[first+1:i-1].strip())
    mapping = dict(zip(parameters, args))
    expanded = re.sub(r'\b(?:' + '|'.join(parameters) + r')\b', lambda m: mapping[m.group()], body)
    return conclusion[:start] + '(' + expanded + ')' + conclusion[i:]

def tree_hash(rows):
    nested = {}
    for r in rows:
        parts = r['path'].split('/')
        d = nested
        for part in parts[:-1]: d = d.setdefault(part, {})
        assert parts[-1] not in d
        d[parts[-1]] = ('100644', r['git_blob_sha1'])
    def rec(d):
        entries = []
        for name, value in d.items():
            if isinstance(value, dict): mode, sha, key = '40000', rec(value), name + '/'
            else: mode, sha = value; key = name
            entries.append((key.encode(), mode.encode() + b' ' + name.encode() + b'\0' + bytes.fromhex(sha)))
        b = b''.join(x[1] for x in sorted(entries))
        return hashlib.sha1(b'tree ' + str(len(b)).encode() + b'\0' + b).hexdigest()
    return rec(nested)

remote = json.loads((HERE/'remote/GIT_OBSERVATIONS.json').read_bytes())
readbacks = json.loads((HERE/'remote/FULL_BODY_READBACKS.json').read_bytes())
author = json.loads((HERE/'remote/AUTHOR_READBACK.json').read_bytes())
actual = {r['path']: r for r in remote['packet']['tree'] if r['type'] == 'blob'}
paths = sorted(p.relative_to(PACKET).as_posix() for p in PACKET.rglob('*') if p.is_file())
check('exact local and actual Git path set', set(paths) == set(actual))
check('actual packet contains 76 regular files', len(actual) == 76 and not remote['packet']['truncated'])
body_rows = []
for name in paths:
    p = PACKET / name
    b = p.read_bytes()
    row = {'path': name, 'mode': '100644', **pin(b)}
    body_rows.append(row)
    check('full local Git identity: ' + name, row['git_blob_sha1'] == actual[name]['sha'])
    check('full local byte length: ' + name, row['bytes'] == actual[name]['size'])
    check('regular exact mode: ' + name, not p.is_symlink() and stat.S_ISREG(p.stat().st_mode) and stat.S_IMODE(p.stat().st_mode) == 0o644 and actual[name]['mode'] == '100644')
    b.decode('utf-8')
by_path = {r['path']: r for r in body_rows}
check('complete 1718582 bytes', sum(r['bytes'] for r in body_rows) == 1718582)
check('recomputed recursive packet tree', tree_hash(body_rows) == remote['packet']['sha'] == '981b1ec257294d05973be12c1099bc56426ecdb0')
check('candidate commit exact', remote['candidate_commit']['sha'] == CANDIDATE)
check('candidate sole parent is preserved scalar result', [r['sha'] for r in remote['candidate_commit']['parents']] == ['aefed6d7f46905a34d5f7bcb14ddd19582fdbd72'])
check('candidate root tree exact', remote['candidate_commit']['tree']['sha'] == remote['root']['sha'] == 'fdb12f68246508a9cffa2f15442eb4c1174143ab')
for parent, name, child in [('root','research','research'),('research','checkpoints','checkpoints'),('checkpoints',ROOT.split('/')[-1],'packet')]:
    row = next(r for r in remote[parent]['tree'] if r['path'] == name)
    check('actual Git ancestry: ' + name, row['sha'] == remote[child]['sha'] and row['type'] == 'tree' and not remote[parent]['truncated'])
for key, n in [('compare_parent',71), ('compare_accepted',76)]:
    d = remote[key]
    check('actual delta size: ' + key, len(d['files']) == n)
    check('actual additions only: ' + key, all(r['status'] == 'added' and r['filename'].startswith(ROOT + '/') for r in d['files']))
    for r in d['files']:
        rel = r['filename'][len(ROOT)+1:]
        check('actual delta body: ' + key + ':' + rel, r['sha'] == by_path[rel]['git_blob_sha1'])
check('preserved prefreeze parent accepted', [r['sha'] for r in remote['prefreeze_commit']['parents']] == [ACCEPTED])
check('preserved scalar result follows frozen script', [r['sha'] for r in remote['result_commit']['parents']] == [remote['prefreeze_commit']['sha']])
for row in readbacks:
    check('independent complete remote readback: ' + row['local'], row['complete'] and row['matched'] and all(by_path[row['local']][k] == row[k] for k in ['bytes','sha256','git_blob_sha1']))

manifest = js('SOURCE_MANIFEST.json')
check('manifest exact 75 paths excludes only itself', {r['path'] for r in manifest['files']} == set(paths)-{'SOURCE_MANIFEST.json'} and len(manifest['files']) == 75)
for row in manifest['files']:
    check('manifest full binding: ' + row['path'], all(row[k] == by_path[row['path']][k] for k in ['bytes','sha256','git_blob_sha1','mode']))
check('author receipt full set independently matched', {r['path'] for r in author['full_readback']['rows']} == set(paths))
for r in author['full_readback']['rows']:
    check('author receipt independently checked: ' + r['path'], all(r[k] == by_path[r['path']][k] for k in ['bytes','sha256','git_blob_sha1']))

types = js('PUBLIC_TYPES.json')
src = read(types['source']['file']).decode()
audit = read(types['audit']['file']).decode()
clean = strip_comments(src)
prior_src = read('reference/accepted_sources/' + PRIOR.replace('.', '/') + '.lean.txt').decode()
current_header = after_name_header(src, 'theorem ' + NAME)
prior_header = after_name_header(prior_src, 'theorem actual196_0001000_eleven_five_nine_seventh_support')
audit_header = after_name_header(audit, 'example')
current_tel, conclusion = telescope(current_header)
prior_tel, _ = telescope(prior_header)
audit_tel, audit_conclusion = telescope(audit_header)
check('original public telescope literal unchanged', current_tel == prior_tel == audit_tel == types['public_telescope'].rstrip())
binders = outer_binders(current_tel)
names = [b.split(':',1)[0].strip() for b in binders]
check('exact 19 original binders', len(binders) == 19 and names == ['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree','hFifth','hSixth'])
check('exact 16 original premises', len([n for n in names if n not in ['t','d','L']]) == 16)
check('metadata current full type exact', current_header == types['full_type'].rstrip())
check('metadata expanded literal type exact', audit_header == types['full_literal_type'].rstrip())
check('single intended public theorem', re.findall(r'^theorem\s+(\w+)', clean, re.M) == [NAME])
check('single source import is genuinely accepted Seventh', imports(src) == [PRIOR])
check('audit imports only new target', imports(audit) == [MODULE])
check('literal audit applies entire original telescope', compact(audit.split(':=',1)[1]).startswith(compact(MODULE + '.' + NAME + '\n    ' + ' '.join(names))))
check('exact fully qualified audit axiom request', re.findall(r'^#print axioms (.+)$', audit, re.M) == [MODULE+'.'+NAME])
check('source axiom request is exact endpoint', re.findall(r'^#print axioms (.+)$', clean, re.M) == [NAME])
check('no proof escape or new axiom', not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|run_cmd|implemented_by|extern)\b|#eval', clean))
check('explicit original source options', re.findall(r'^set_option (.+)$', clean, re.M) == ['autoImplicit false','Elab.async false','maxRecDepth 100000','maxHeartbeats 8000000'])
check('new condition only in conclusion', 'columnSum d L 6 = 5' not in current_tel and 'columnSum d L 6 = 5 →' in conclusion)
check('new width is conclusion, not premise', conclusion.startswith('8 ≤ L ∧') and '(hL : 3 ≤ L)' in current_tel)
pairs_body = definition_body(src, 'SecondEighthPairs')
ports_body = definition_body(src, 'SecondEighthPorts')
expanded = expand_call(conclusion, 'SecondEighthPorts', ['p','a','b','c','v','d'], ports_body)
expanded = expand_call(expanded, 'SecondEighthPairs', ['p','x','q'], pairs_body)
check('audit exact expanded proposition AST', logic_ast(expanded) == logic_ast(audit_conclusion))
pair_rows = literal_dnf(logic_ast(pairs_body))
port_rows = literal_dnf(logic_ast(ports_body))
check('predicate expands to 61 distinct triples', len(pair_rows) == len({(r['p'],r['x'],r['q']) for r in pair_rows}) == 61)
check('five exact port alternatives', port_rows == [dict(p=3,a=0,b=0,c=0,v=10),dict(p=4,a=0,b=0,c=1,v=11),dict(p=7,a=1,b=0,c=0,v=14),dict(p=8,a=1,b=0,c=1,v=15),dict(p=9,a=1,b=1,c=0,v=6,d=0)])

reuse = js('EXACT_CANONICAL_REUSE.json')
check('canonical old proof is original accepted text', prior_src.count(reuse['old_body']) == 1)
check('canonical new proof is exact candidate text', src.count(reuse['new_body']) == 1)
forward = reuse['old_body']; positions = []
for i, r in enumerate(reuse['ordered_replacements']):
    check('canonical forward unique span '+str(i), forward.count(r['before']) == 1)
    pos = forward.index(r['before']); positions.append(pos)
    forward = forward[:pos]+r['after']+forward[pos+len(r['before']):]
check('canonical generalization exact forward', forward == reuse['new_body'])
reverse = forward
for i in reversed(range(len(positions))):
    r=reuse['ordered_replacements'][i]; pos=positions[i]
    check('canonical inverse exact span '+str(i), reverse[pos:pos+len(r['after'])] == r['after'])
    reverse = reverse[:pos]+r['before']+reverse[pos+len(r['after']):]
check('canonical generalization exact inverse', reverse == reuse['old_body'])
check('only five documented generalization spans', len(positions) == 5)
canonical_core = '  have hpal7 :' + reuse['old_body'].split('  have hpal7 :',1)[1].split('  have hi :',1)[0]
check('full canonical seven-step and row bridge unchanged', canonical_core in reuse['new_body'])

inputs = js('INPUT_BINDINGS38.json')
original = js('reference/original37/accepted_imports.json')
historical = js('reference/prior_first_source/ACCEPTED_INPUTS38.json')
check('all original37 loader imports exact', inputs['original37_records'] == original['imports'] == historical['original37_records'] and original['records'] == [])
check('all original37 providers exact', inputs['original37_providers'] == original['providers'] == historical['original37_providers'])
component = inputs['additional_accepted_component']
check('genuine additional component identical to historical source union', component == historical['additional_accepted_component'])
check('current 38 source-only enabled false', inputs['accepted_inputs'] == 38 and inputs['enabled'] is False and inputs['pending_current_restoration'] is True)
check('no claimed reexecution or new canonical key', all(inputs[k] == 0 for k in ['old_source_compilations','old_replays','canonical_key_updates']))
all_inputs = inputs['original37_records'] + [component]
check('38 unique accepted modules', len({r['module'] for r in all_inputs}) == 38)
source_graph, source_full_graph, std_edges = {}, {}, []
for r in all_inputs:
    path = 'reference/accepted_sources/' + r['module'].replace('.', '/') + '.lean.txt'
    identity = by_path[path]
    check('accepted source length/SHA: '+r['module'], all(r['source'][k] == identity[k] for k in ['bytes','sha256']))
    actual_imports = imports(read(path).decode())
    deps = [d for d in actual_imports if d.startswith('P196.')]
    external = [d for d in actual_imports if not d.startswith('P196.')]
    check('accepted source direct imports including Std: '+r['module'], actual_imports == r['imports'])
    check('accepted external imports only Std: '+r['module'], all(d == 'Std' for d in external))
    source_graph[r['module']] = deps
    source_full_graph[r['module']] = actual_imports
    std_edges += [(r['module'],d) for d in external]
check('all 38 source files and no extra accepted source', len([p for p in paths if p.startswith('reference/accepted_sources/')]) == 38)
check('complete accepted graph including Std matches source bytes', source_full_graph == inputs['accepted_graph'])
source_graph[MODULE] = [PRIOR]
source_full_graph[MODULE] = [PRIOR]
closure = js('EXACT_SOURCE_CLOSURE.json')
check('all 39 source nodes match current graph including external Std', source_full_graph == closure['graph'] == inputs['complete_graph'])
check('closed graph and no first-source dependency', all(d in source_graph for ds in source_graph.values() for d in ds) and not any('EighthFirstSupport' in n for n in source_graph))
seen, active = set(), set()
def visit(n):
    assert n not in active, ('cycle',n)
    if n in seen: return
    active.add(n)
    for dep in source_graph[n]: visit(dep)
    active.remove(n); seen.add(n)
visit(MODULE)
check('target reaches all39 and graph acyclic', seen == set(source_graph))
check('68 project and five Std edges', sum(map(len,source_graph.values())) == 68 and len(std_edges) == 5)
order = closure['topological_order']
check('declared topological order covers all39', set(order) == set(source_graph) and len(order) == 39)
check('declared order respects actual imports', all(order.index(d) < order.index(n) for n,ds in source_graph.items() for d in ds))

run=js('reference/accepted_seventh/run.json'); outcome=js('reference/accepted_seventh/OUTCOME.json')
hosting=js('reference/accepted_seventh/OBJECT_HOSTING.json'); auth=component['original_acceptance']
check('accepted original identity exact', auth['commit']==ACCEPTED and auth['run_id']==outcome['original']['run_id']==51865480080 and auth['head_sha']==run['source_commit']==outcome['original']['head_sha'])
check('original accepted endpoint and type metadata exact', outcome['endpoint']==auth['endpoint'] and outcome['original_binders']==19 and outcome['original_premises']==16)
check('original passed three-stage scope', outcome['status']=='ACCEPTED_EXACT_ONE_ENDPOINT' and run['status']=='passed' and len(run['stages'])==3 and run['native_processes_started']==3)
stage_projection=[{k:v for k,v in s.items() if k!='postcheck'} for s in run['stages']]
check('original stage summaries preserve every non-postcheck field', stage_projection==outcome['stages']==auth['stages'])
for s in run['stages']:
    pc=s['postcheck']
    check('original per-stage complete preservation: '+s['stage'], pc['status']=='passed' and pc['accepted_import_count']==37 and pc['actual_link_count']==37 and all(pc[k]['status']=='passed' and pc[k]['count']==n for k,n in [('restored_objects',37),('original35_objects',35),('original36_objects',36)]) and pc['runtime']['status']=='passed' and pc['runtime']['actual_entries']==5151 and pc['runtime']['expected_records_sha256']==pc['runtime']['actual_records_sha256'] and pc['failures']==[] and pc['mode_failures']==[])
check('original stage order and returncodes', [r['stage'] for r in run['stages']]==['compile','official_replay','imported_audit'] and all(r['status']=='passed' and r['returncode']==0 for r in run['stages']))
for r in run['stages']:
    base = r['stage']+'.log' if r['stage']!='compile' else 'compile.log'
    check('original stage exact log: '+r['stage'], pin(read('reference/accepted_seventh/'+base))['sha256']==r['log_sha256'])
check('original source/audit/object identities aligned', component['source']['sha256']==outcome['source']['sha256']==run['targets'][0]['source_sha256'] and component['object']['sha256']==outcome['object']['sha256']==run['targets'][0]['object_sha256'] and auth['audit_sha256']==outcome['audit']['sha256']==run['targets'][0]['audit_sha256'])
check('original object hosting identity aligned', component['object']['git_blob_sha1']==hosting['git_blob']==outcome['object']['hosted_git_blob'] and component['object']['bytes']==hosting['bytes']==2254064 and hosting['sha256']==component['object']['sha256'] and hosting['full_raw_readback_commit']==component['object']['commit'])
check('original trace and key null preserved', component['trace'] is None and component['canonical_replay_key'] is None and run['targets'][0]['trace_sha256'] is None and run['targets'][0]['canonical_replay_key'] is None and outcome['original_trace_sha256'] is None and outcome['original_canonical_replay_key'] is None)
check('original modes preserved and current mode not invented', component['source']['original_mode']==outcome['original_source_mode']==420 and component['object']['original_mode']==outcome['original_object_mode']==420 and component['current_context']=={'restoration_performed':False,'mode':None,'receipt':None})
check('original unknown compiler/Std remain null', component['original_unknown_fields']=={'compiler_binary_sha256':None,'full_std_inventory':None})
check('original three standard axioms, no proof escape', auth['axioms']==['propext','Classical.choice','Quot.sound'] and run['targets'][0]['endpoint_axioms']==outcome['axioms'] and list(outcome['axioms'].values())==[auth['axioms']] and b'sorryAx' not in read('reference/accepted_seventh/imported_audit.log'))
post=run['latest_postcheck']
check('original 37/35/36 guards passed', post['status']=='passed' and all(post[k]['status']=='passed' and post[k]['count']==n for k,n in [('restored_objects',37),('original35_objects',35),('original36_objects',36)]))
check('original5151 runtime guard passed', post['runtime']['status']=='passed' and post['runtime']['actual_entries']==5151 and post['runtime']['expected_records_sha256']==post['runtime']['actual_records_sha256'])
check('original no old native reexecution', run['old_source_compilations']==0 and run['old_replays']==0 and run['canonical_key_updates']==0)

apis=js('API_BINDINGS.json')
api_names=[]
for group in apis['apis']:
    b=read(group['file']); t=b.decode(); rec=next(r for r in all_inputs if r['module']==group['module'])
    check('API exact source/object provider: '+group['module'], group['source_identity']==rec['source'] and group['object_identity']==rec['object'])
    check('API exact complete source pin: '+group['module'], group['source_pin']==pin(b))
    for head in group['headers']:
        api_names.append(group['module']+'.'+head['name'])
        check('API literal header: '+api_names[-1], t.count(head['header'])==1 and head['header'] in strip_comments(t))

calculation=js('calculation/RESULT.json'); custody=js('CALCULATION_CUSTODY.json'); result=js('calculation/OUTCOME.json')
for r in custody['files']:
    check('frozen calculation body: '+r['path'], all(pin(read(r['path']))[k]==r[k] for k in ['bytes','sha256','git_blob_sha1']))
check('calculation script prefreeze and single original result', custody['runs']==1 and custody['prefreeze']['commit']==remote['prefreeze_commit']['sha'] and custody['original_result_commit']==remote['result_commit']['sha'])
check('calculation original stdout and stderr exact', result['stdout_sha256']==pin(read('calculation/RESULT.json'))['sha256'] and result['stdout_bytes']==len(read('calculation/RESULT.json')) and result['stderr_sha256']==pin(read('calculation/STDERR.log'))['sha256'])
ast.parse(read('calculation/second_port_scalar.py').decode())
ast.parse(read('authoring/VERIFY_STATIC.py').decode())
check('recorded304 assignments only read, not recomputed', len(calculation['rows'])==calculation['assignment_count']==304)
coordinates=[(r['U7'],*r['cuts_L_minus_8']) for r in calculation['rows']]
check('recorded coordinates distinct and cover stated domain', len(set(coordinates))==304 and all(0<=c[0]<=18 and all(b in [0,1] for b in c[1:]) and len(c)==5 for c in coordinates))
survivors=[r for r in calculation['rows'] if r['survives']]
check('recorded flags and survivor count', len(survivors)==calculation['survivor_count']==117 and all(r['survives']==all(r['tests'].values()) for r in calculation['rows']))
recorded_triples=sorted(set((r['Q6'],r['U7'],r['Q7']) for r in survivors))
declared_triples=sorted((r['p'],r['x'],r['q']) for r in pair_rows)
check('61 parsed predicate triples equal retained triple table', recorded_triples==declared_triples==[tuple(r) for r in calculation['triples']] and len(recorded_triples)==calculation['triple_count']==61)
for r in survivors:
    port={'p':r['Q6'],'a':r['cuts_L_minus_7_UTR'][0],'b':r['cuts_L_minus_7_UTR'][1],'c':r['cuts_L_minus_7_UTR'][2],'v':r['B6'],'d':r['Q_high7']}
    check('retained survivor literal ports: '+str((r['U7'],r['cuts_L_minus_8'])), any(all(port[k]==v for k,v in d.items()) for d in port_rows))
check('all five metadata groups use retained rows only', js('PROOF_STRUCTURE.json')['observed_scalar_summary']['groups']==calculation['grouped'])
check('no current calculated realization or native claim', not calculation['actual_word_or_orbit_existence'] and not calculation['Lean_execution'] and not calculation['old96_reexecuted'] and not calculation['old14592_reexecuted'])
scalar=src.split('private theorem scalar_second_eighth',1)[1].split('private theorem actual_growing_adjacent',1)[0]
proof=scalar.split(':= by',1)[1]
check('all twelve dependent values substituted before cases', re.findall(r'^  subst (\w+)$',proof,re.M)==['a','y','b','z','c','p','q','k','d','h','v','w'] and proof.rfind('  subst ')<proof.index('  rcases digit_cases'))
check('nineteen literal digit branches and four bit cuts', proof.split('  all_goals rcases',1)[0].count('rfl')==19 and re.findall(r'all_goals rcases bit_cases (\w+) (\w+) with rfl \| rfl',proof)==[('u','hu'),('t','ht'),('r','hr'),('e','he')])
check('all scalar leaves ordinary ground simplification', proof.rstrip().endswith('all_goals simp_all [SecondEighthPorts, SecondEighthPairs, Compatible, labelClass]') and not re.search(r'\b(omega|decide|native_decide)\b',proof))

summary={'schema':1,'status':'PASS_STATIC_SOURCE_DATA' if all(r['passed'] for r in checks) else 'BLOCKED_STATIC_SOURCE_DATA','candidate':CANDIDATE,'packet_root':ROOT,'checks':len(checks),'passed':sum(r['passed'] for r in checks),'failed':[r for r in checks if not r['passed']],'file_count':len(body_rows),'total_bytes':sum(r['bytes'] for r in body_rows),'packet_tree':tree_hash(body_rows),'scope':{'accepted_inputs':38,'new_modules':1,'endpoints':1,'prospective_native_stages':3,'public_binders':19,'public_premises':16,'project_nodes':len(source_graph),'project_edges':sum(map(len,source_graph.values())),'Std_edges':len(std_edges)},'theorem_headers':re.findall(r'^(?:private )?theorem\s+(\w+)',clean,re.M),'api_headers':api_names,'parsed_literal_triples':declared_triples,'parsed_literal_ports':port_rows,'full_type':current_header,'full_literal_type':audit_header,'source':types['source'],'audit':types['audit'],'all_current_body_bindings':body_rows,'independent_full_remote_readbacks':readbacks,'all_checks':checks,'execution':{'Lean':0,'checker':0,'candidate_helper_or_controller':0,'author_checker':0,'calculation_or_model':0,'provider_acquisition':0,'ref_mutation':0},'qualification':'Data-only local hashing, parsing and comparison of frozen records. No finite arithmetic transition was recalculated. Source/API/proof reading is separately recorded by the independent reviewer; this does not establish native elaboration, object identity, resource fit or acceptance.'}
(HERE/'STATIC_BINDINGS.json').write_text(json.dumps(summary,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({k:summary[k] for k in ['status','checks','passed','failed','file_count','total_bytes','packet_tree','scope','theorem_headers']},ensure_ascii=False,indent=2))
