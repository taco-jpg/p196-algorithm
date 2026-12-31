"""Read-only independent review of the exact next687 controller adaptation."""
from pathlib import Path
import hashlib, importlib.util, json, re, sys
sys.dont_write_bytecode = True
W = Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root124-next687-four-native-v1')
O = Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root121-independent-three-native-v2')
OUT = Path('/workspace/library-files/p196-root122-recovery/next687_controller_review.json')
checks = []
def need(ok, message):
    checks.append({'check': message, 'passed': bool(ok)})
    if not ok:
        raise AssertionError(message)
def pin_bytes(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}
def exact(b, p):
    got = pin_bytes(b)
    need(got == {k: p.get(k, p.get('blob')) for k in got}, 'exact complete bytes ' + got['git_blob'])
def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def pin(p):
    return dict(path=str(p), **pin_bytes(Path(p).read_bytes()))
def module(name):
    spec = importlib.util.spec_from_file_location(name, W/'controls'/(name+'.py'))
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
sys.path.insert(0, str(W/'controls'))
C = json.loads((W/'controls/config.json').read_bytes())
P = json.loads((W/'input/providers.json').read_bytes())
oldC = json.loads((O/'controls/config.json').read_bytes())
oldP = json.loads((O/'input/providers.json').read_bytes())
D = json.loads((W/'adaptation_diff.json').read_bytes())
M = json.loads((W/'controls/manifest.json').read_bytes())
need(pin(W/'controls/manifest.json')['git_blob'] == '227b6fc8bfcc83746a5d643fc37b33902d4f581e', 'frozen remote manifest227b6fc8')
for row in M['files']:
    exact((W/row['relative_path']).read_bytes(), row)
for filename, row in D['changes'].items():
    exact((O/'controls'/filename).read_bytes(), row['original'])
    exact((W/'controls'/filename).read_bytes(), row['selected'])
    import difflib
    actual = ''.join(difflib.unified_diff((O/'controls'/filename).read_text().splitlines(True),
                                        (W/'controls'/filename).read_text().splitlines(True),
                                        fromfile='accepted128/'+filename, tofile='next687/'+filename))
    need(actual == row['diff'], 'entire actual adaptation diff '+filename)
oldrunner=(O/'controls/run_pair.py').read_text(); runner=(W/'controls/run_pair.py').read_text()
def section(s, first, last): return s.split(first,1)[1].split(last,1)[0]
need(section(oldrunner,'    def action(name,args):','\n    save();print(') ==
     section(runner,'    def action(name,args):','\n    save();print('), 'literal four required actions, failure preservation, and registration block')
need((O/'controls/common.py').read_text().split('def check_inputs',1)[1] ==
     (W/'controls/common.py').read_text().split('def check_inputs',1)[1], 'literal shared input and completed-target checker')
need((O/'controls/reference_gate_utility.py').read_bytes() == (W/'controls/reference_gate_utility.py').read_bytes(), 'literal runtime action and axiom utility')
need(all(P['providers'][n] == row for n,row in oldP['providers'].items()), 'whole original128 rows are literal')
need(set(P['providers'])-set(oldP['providers']) == {t['module'] for t in oldC['targets']}, 'only three original24775 accepted modules added')
need(C['limits'] == oldC['limits'] == {'seconds_per_action':1200,'address_space_bytes':8589934592,'threads':1}, 'unchanged action limits')
need(C['runtime'] == oldC['runtime'] and C['allowed_axioms'] == oldC['allowed_axioms'] == ['propext','Classical.choice','Quot.sound'], 'unchanged pinned runtime and three allowed axioms')
need(D['source_and_audit_edits']==D['native_actions']==0 and D['pending_source_plans_unmodified'] is True, 'no candidate or frozen source-plan alteration')
R=Path(C['ram_stage']); L=Path(C['runtime_paths']['compiler']); K=Path(C['runtime_paths']['checker'])
provider=module('provider_authority')
provider.verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin)
scope=module('scope_authority')
scope.verify_scope(C,P,W,tuple(C['fixed_order']),
                  lambda b: re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',b.decode(),re.M),
                  lambda t: (W/t['source_path'],W/t['audit_path']),exact,need)
need(not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists(), 'review precedes first actual invocation')
report={'schema':'p196.independent-next687-controller-review.v1',
        'status':'PASS_EXACT_CONTROLLER_ADAPTATION_NATIVE_NOT_RUN',
        'reviewer':'/root','controller_author':'/root/lean_environment',
        'context_map':'0ca03394e74af9bc797a0beb66276df2dc950661',
        'manifest':pin(W/'controls/manifest.json'),'config':pin(W/'controls/config.json'),
        'adaptation_diff':pin(W/'adaptation_diff.json'),'review_code':pin(Path(__file__)),
        'passed':len(checks),'failed':0,'checks':checks,
        'assessments':[
          'The old128 authority is invoked unchanged before checking the three new original24775 receipts; no pending provider is accepted by label alone.',
          'All original four actions, timeout/memory/axiom limits, output-object preservation, and atomic acceptance registration remain byte-identical.',
          'Seven frozen pending supplier rows are joined only to the exact original accepted source/audit/object identities; three earlier-target rows activate only after all four actual gates.',
          'The four public theorem headers, four complete predicate bodies, original peer inputs, and minimal131-provider/135-node graph are bound to unchanged candidate bytes.',
          'The generic15915 audit retains its original signature #check plus full theorem and rfl predicate-body assertions; the other three retain their three full examples.',
          'The cohort still records P196 as undecided and does not claim a terminal exclusion. This controller review is not a native proof acceptance.'
        ],'native_actions':0,'source_edits':0,'object_restoration':0,'ref_mutations':0}
OUT.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'report':str(OUT),'passed':len(checks),'failed':0,'report_pin':pin(OUT),'code_pin':pin(Path(__file__))}))
