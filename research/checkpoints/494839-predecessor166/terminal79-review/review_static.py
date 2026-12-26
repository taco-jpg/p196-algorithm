from pathlib import Path
import ast, hashlib, json, re

ROOT = Path('/workspace/scratch/494839441414')
SUB = ROOT / 'semantic_terminal79_preparation'
OUT = Path(__file__).resolve().parent
checks = []

def pin(b):
    if isinstance(b, str): b = b.encode()
    return {'git_blob': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}

def ck(label, condition):
    checks.append({'check': label, 'pass': bool(condition)})
    if not condition: raise AssertionError(label)

def read(name): return json.loads((SUB/name).read_text())

api = read('COMPLETE_API.json')
boundary = read('BOUNDARY.json')
bindings = read('driver/DRIVER_BINDINGS.json')
handoff = read('HANDOFF.json')
graph = read('IMPORTS_AND_QUALIFICATIONS.json')
ck('seven own complete declarations', len(api['own']) == 7)
ck('47 called complete declarations', len(api['called']) == 47)
ck('12 complete called source files', len(api['source_files']) == 12)
for f in api['source_files']:
    b = (SUB/f['path']).read_bytes()
    ck('full called source '+f['path'], pin(b) == {k:f[k] for k in ['git_blob','bytes','sha256']})
    im = re.findall(r'^import\s+(\S+)', b.decode(), re.M)
    ck('exact imports '+f['module'], im == f['imports'])
for a in api['own'] + api['called']:
    b = (SUB/a['source_file']).read_bytes()
    tag = a['module']+'.'+a['name']
    ck('declaration source '+tag, pin(b) == a['source'])
    ck('complete byte interval '+tag, b[a['start_byte']:a['end_byte']].decode() == a['full'])
    for k in ['full','type','body']:
        ck(k+' identity '+tag, pin(a[k]) == a[k+'_pin'])

for f in read('LEAN_SOURCE_INDEX.json')['files']:
    b = (SUB/f['path']).read_bytes(); text = b.decode()
    ck('new Lean exact source '+f['path'], pin(b) == {k:f[k] for k in ['git_blob','bytes','sha256']})
    ck('no placeholder or unchecked decision '+f['path'], re.search(r'\b(sorry|admit|native_decide)\b',text) is None)
    ck('no new axiom or opaque constant '+f['path'], re.search(r'^\s*(axiom|constant)\s+',text,re.M) is None)
    ck('actual namespace '+f['path'], 'namespace W20ScalarT240.Terminal65FourPrefixThrough79\n' in text)
    ck('complete conditional theorem body '+f['path'], ':= by' in text)

ck('58-node exact import scope', len(graph['build_order']) == 58 == len(graph['imports']))
ck('55 retained originals', len(graph['original_records']) == 55)
ck('two new files only', len(graph['subjects']) == 2)
ck('prior LateForward UNKNOWN preserved', graph['lateforward']['prior_status'] == 'UNKNOWN')
ck('separate native outcome not inferred', graph['lateforward_history']['original_outcome_reclassified'] is False)
pos = {name:i for i,name in enumerate(graph['build_order'])}
for name, imports in graph['imports'].items():
    for dep in imports:
        ck('topological dependency '+name+' -> '+dep, dep in graph['external'] or dep in pos and pos[dep] < pos[name])

ports = read('SPEC_PORT_ROWS.json')['leftRows']
left = next(a for a in api['called'] if a['name'] == 'leftRows')
literal = json.loads(left['body'].strip())
ck('literal Spec input identity', ports == literal == boundary['field_origin']['leftRows']['exact_rows'])
ck('one wrapper field selected', boundary['inputs'][0]['json_field'] == 'leftRows' and len(boundary['inputs']) == 1)
ck('all phases exact', boundary['scope']['source_phases'] == list(range(65,79)))
ck('all retained phases exact', boundary['scope']['retained_phases'] == list(range(65,80)))
ck('three moving sources exact', boundary['scope']['moving_sources'] == [68,72,76])
ck('depth decreases at exactly three moves', boundary['scope']['depths'] == {str(s):4-(s-65)//4 for s in range(65,80)})
ck('full universe cardinality', 19**3 == 6859 == boundary['scope']['initial_count'])
ck('physical state bound', 4*19**3+4*19**2+4*19+3 == boundary['algorithm_limits']['max_states'] == 28959)
ck('source-bit obligation bound', 2*(28959-1) == boundary['algorithm_limits']['max_transition_attempts'] == 57916)
ck('internal limit fixed', boundary['algorithm_limits']['max_elapsed_ms'] == 10000)

inv = read('driver/WHOLE_CONTROL_INVERSE.json')
for kind, oldname, newname in [('worker','driver/history/run_terminal_once.cjs','driver/run_terminal79_once.cjs'),('monitor','driver/history/monitor_once.py','driver/monitor_once.py')]:
    old = (SUB/oldname).read_text(); new = (SUB/newname).read_text()
    ck('baseline '+kind+' exact', pin(old) == inv['baseline'][kind])
    ck('current '+kind+' exact', pin(new) == inv['current'][kind])
    work = old
    for i,op in enumerate(inv[kind+'_operations']):
        ck(kind+' inverse forward occurrence '+str(i), work.count(op['before']) == op['occurrences'])
        work = work.replace(op['before'],op['after'])
    ck(kind+' complete forward inverse', work == new)
    for i,op in reversed(list(enumerate(inv[kind+'_operations']))):
        ck(kind+' inverse backward occurrence '+str(i), work.count(op['after']) == op['occurrences'])
        work = work.replace(op['after'],op['before'])
    ck(kind+' complete backward inverse', work == old)

old_ast = ast.parse((SUB/'driver/history/monitor_once.py').read_text())
new_ast = ast.parse((SUB/'driver/monitor_once.py').read_text())
helpers = ['utc','file_pin','exact','save','child_rss','terminate_owned','interrupted']
for n in helpers:
    old = next(x for x in old_ast.body if isinstance(x,ast.FunctionDef) and x.name == n)
    new = next(x for x in new_ast.body if isinstance(x,ast.FunctionDef) and x.name == n)
    ck('unchanged monitor helper '+n, ast.dump(old,include_attributes=False) == ast.dump(new,include_attributes=False))
ck('monitor one subprocess spawn', (SUB/'driver/monitor_once.py').read_text().count('subprocess.Popen(') == 1)
ck('worker one mathematical call', (SUB/'driver/run_terminal79_once.cjs').read_text().count('query(values.leftRows,limits)') == 1)
for k, name in [('source','phase65_to79.js'),('worker','driver/run_terminal79_once.cjs'),('monitor','driver/monitor_once.py'),('bindings','driver/DRIVER_BINDINGS.json'),('boundary','BOUNDARY.json')]:
    ck('handoff exact '+k, pin((SUB/name).read_bytes()) == {f:handoff[k][f] for f in ['git_blob','bytes','sha256']})
for k in ['source','worker','boundary']:
    ck('binding exact '+k, pin(Path(bindings[k+'_path']).read_bytes()) == bindings[k+'_pin'])
ck('inert preparation', bindings['ready'] is False)
ck('source review still pending', bindings['source_review'] == 'PENDING_INDEPENDENT_SOURCE_REVIEW')
ck('control review still pending', bindings['control_review'] == 'PENDING_INDEPENDENT_CONTROL_REVIEW')
ck('fixed host limits', bindings['limits'] == {'wall_seconds':60,'rss_bytes':2147483648,'node_old_space_mib':1536,'result_bytes':134217728,'sample_seconds':0.05})
ck('no execution directory yet', not Path(bindings['output_root']).exists())
ck('corrected source begins with top-level strict directive', (SUB/'phase65_to79.js').read_text().startswith('"use strict";\nfunction decideTerminal65FourPrefixesThrough79(leftRows, limits = {})'))
current = (SUB/'phase65_to79.js').read_text()
prior = (SUB/'history/pre_syntax_fix/phase65_to79.js').read_text()
ck('strict directive only source difference', current == '"use strict";\n'+prior.replace('  "use strict";\n','',1))
ck('preserved original syntax failure', (SUB/'history/pre_syntax_fix/ORIGINAL_SYNTAX_FAILURE.json').exists())

comparison = {'schema':'p196-terminal79-independent-static-comparison-v1','status':'PASS','checks':checks,'check_count':len(checks),'own':len(api['own']),'called':len(api['called']),'source_files':len(api['source_files']),'source_pin':pin((SUB/'phase65_to79.js').read_bytes()),'mathematical_query_invocations':0,'worker_invocations':0,'monitor_invocations':0,'Lean_invocations':0,'scope':'Static complete-source/API/control review; no finite result or compilation outcome is claimed.'}
(OUT/'COMPARISON.json').write_text(json.dumps(comparison,indent=2)+'\n')
print(json.dumps({'status':'PASS','checks':len(checks),'comparison':pin((OUT/'COMPARISON.json').read_bytes())}))
