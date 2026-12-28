"""Pure endpoint API checks; no compiler, checker, proof action or native run."""
from pathlib import Path
import ast, copy, hashlib, importlib.util, json, re, types
ROOT = Path(__file__).resolve().parents[4]
BASE = ROOT / 'calculation/direct196_odd_overflow_5c8c'
P = BASE / 'verification/odd79_endpoint_adapter_prototype'
checks = []
def check(name, ok):
    checks.append({'name': name, 'passed': bool(ok)})
    assert ok, name
def pin(p):
    b=p.read_bytes()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def match(p,e): return all(v==e[k] for k,v in pin(p).items())
def rejected(name,f):
    try: f()
    except (AssertionError,ValueError,KeyError): check(name,True)
    else: check(name,False)
manifest=json.loads((P/'manifest.json').read_text())
for e in manifest['files']: check('whole file '+e['path'],match(ROOT/e['path'],e))
catalog=json.loads((P/'endpoint_export_map.json').read_text())
bindings={}
for n,e in catalog['modules'].items():
    s=ROOT/e['source'].get('shared_source_path',e['source']['path']); a=ROOT/e['audit']['path']
    check(n+' source',match(s,e['source'])); check(n+' audit',match(a,e['audit']))
    audit_text=a.read_text()
    printed=re.findall(r'^\s*#print axioms\s+(\S+)\s*$',audit_text,re.M)
    opened=set(' '.join(re.findall(r'^open (.+)$',audit_text,re.M)).split())
    resolved=[]
    for token in printed:
        options=[x for x in e['theorem_exports'] if x==token or (x.rsplit('.',1)[-1]==token and x.rsplit('.',1)[0] in opened)]
        check(n+' unique audit export '+token,len(options)==1)
        resolved.append(options[0])
    check(n+' complete audit names',resolved==e['theorem_exports'])
    bindings[n]={'endpoints':e['theorem_exports'],'source_inline_axiom_names':e['source_inline_axiom_names'],'definition_endpoints':e['definition_signatures'],'source_sha256':e['source']['sha256'],'audit_sha256':e['audit']['sha256']}
spec=importlib.util.spec_from_file_location('root_review_adapter',P/'endpoint_report_adapter.py')
adapter=importlib.util.module_from_spec(spec); spec.loader.exec_module(adapter)
for n,b in bindings.items(): adapter.validate_selected_binding(b,catalog['modules'][n]); check(n+' exact binding',True)
d=json.loads((P/'utility_run_targets_derivation.json').read_text())
up=ROOT/d['provider']['local_reference']; check('whole original utility',match(up,d['provider']))
us=up.read_text(); node=next(n for n in ast.parse(us).body if isinstance(n,ast.FunctionDef) and n.name=='audit_axioms')
scope={'re':re,'ALLOWED_AXIOMS':{'propext','Classical.choice','Quot.sound'}}
exec(compile(ast.get_source_segment(us,node),str(up)+':audit_axioms','exec'),scope)
utility=types.SimpleNamespace(audit_axioms=scope['audit_axioms'])
def logs(names,changes=None):
    changes=changes or {}
    return ''.join("'"+n+"' depends on axioms: ["+', '.join(changes.get(n,['propext']))+"]\n" for n in names)
for n,b in bindings.items():
    full,inline=b['endpoints'],b['source_inline_axiom_names']
    t={'endpoints':full,'source_inline_axiom_names':inline,'build_axioms':utility.audit_axioms(logs(inline),inline),'axioms':utility.audit_axioms(logs(full),full)}
    check(n+' valid reports',adapter.validate_axiom_reports(utility,b,t,logs(inline),logs(full),logs(full))==t['axioms'])
n='P196.Drafts.Agent7OddNooverflowFibers.OddCounts'; b=copy.deepcopy(bindings[n]); e=catalog['modules'][n]
full,inline=b['endpoints'],b['source_inline_axiom_names']; extra=next(x for x in full if x not in inline)
strict,complete=logs(inline),logs(full)
t={'endpoints':full,'source_inline_axiom_names':inline,'build_axioms':utility.audit_axioms(strict,inline),'axioms':utility.audit_axioms(complete,full)}
check('OddCounts13/30',len(inline)==13 and len(full)==30)
for label,field,value in [
    ('missing inline','source_inline_axiom_names',None),
    ('shrunken inline','source_inline_axiom_names',inline[:-1]),
    ('reordered inline','source_inline_axiom_names',inline[::-1]),
    ('missing non-inline theorem','endpoints',[x for x in full if x!=extra]),
    ('definition as theorem','endpoints',full+[b['definition_endpoints'][0]]),
    ('source replacement','source_sha256','0'*64),
    ('audit replacement','audit_sha256','0'*64)]:
    c=copy.deepcopy(b)
    if value is None: del c[field]
    else: c[field]=value
    rejected(label,lambda c=c:adapter.validate_selected_binding(c,e))
for label,s,i,f in [
    ('missing strict report',logs(inline[:-1]),complete,complete),
    ('duplicate strict report',strict+logs(inline[:1]),complete,complete),
    ('forbidden strict axiom',logs(inline,{inline[0]:['sorryAx']}),complete,complete),
    ('missing imported non-inline',strict,logs([x for x in full if x!=extra]),complete),
    ('missing full non-inline',strict,complete,logs([x for x in full if x!=extra])),
    ('strict projection mismatch',logs(inline,{inline[0]:['Quot.sound']}),complete,complete),
    ('complete mismatch outside inline',strict,complete,logs(full,{extra:['Quot.sound']}))]:
    rejected(label,lambda s=s,i=i,f=f:adapter.validate_axiom_reports(utility,b,t,s,i,f))
for field,value in [('build_axioms',{}),('axioms',{}),('endpoints',inline),('source_inline_axiom_names',inline[:-1])]:
    c=copy.deepcopy(t); c[field]=value
    rejected('saved '+field,lambda c=c:adapter.validate_axiom_reports(utility,b,c,strict,complete,complete))
def function(text,name):
    node=next(n for n in ast.parse(text).body if isinstance(n,ast.FunctionDef) and n.name==name)
    return ast.get_source_segment(text,node)+'\n'
derived=function((P/'endpoint_report_adapter.py').read_text(),'run_targets')
for edit in reversed(d['edits']):
    check('unique function edit '+edit['label'],derived.count(edit['after'])==1)
    derived=derived.replace(edit['after'],edit['before'])
check('whole original function recovered',derived==function(us,'run_targets'))
for item in json.loads((P/'integration_edits.json').read_text())['derivations']:
    kind='run' if item['baseline_path'].endswith('/run.py') else 'accept'
    text=(ROOT/item['prototype_path']).read_text(); ast.parse(text)
    for edit in reversed(item['edits']):
        check(kind+' unique edit '+edit['label'],text.count(edit['after'])==1)
        text=text.replace(edit['after'],edit['before'])
    check(kind+' complete original recovered',text==(P/('reference/'+kind+'425.py.txt')).read_text())
check('original utility unchanged',match(up,d['provider']))
check('adapter unchanged',match(P/'endpoint_report_adapter.py',manifest['files'][0]))
report={
 'schema':'p196.odd79.root-independent-adapter-review.v1',
 'status':'LOCAL_SOURCE_AND_PURE_PYTHON_CHECKS_PASS_NOT_NATIVE_ADMISSION',
 'packet_manifest':pin(P/'manifest.json'),'adapter':pin(P/'endpoint_report_adapter.py'),
 'original_utility':pin(up),'review_script':pin(Path(__file__)),
 'checks':checks,'passed':sum(x['passed'] for x in checks),'failed':sum(not x['passed'] for x in checks),
 'assessments':[
  'Strict reports use the exact pinned inline set; imported/full audits retain the complete export set.',
  'All17 OddCounts non-inline exports remain mandatory after import and full-type auditing.',
  'Definitions and anonymous instance type checks receive no theorem credit.',
  'Five literal function edits preserve the original action commands, order and official replay checks.',
  'Official replay has no axiom stdout parser.',
  'Both caller derivatives reverse exactly to their complete425 originals.',
  'Full-type audit and projection validation precede the unchanged global promotion point.',
  'Live adapter/map pins, whole target binding and future cohort accounting remain native-owner obligations.',
  'The unchanged parser ignores unrelated stdout names; this adapter does not strengthen that behavior.',
  'No Lean compiler, checker, proof action, full native fixture suite, Git ref or workflow run was executed.'
 ],
 'executed_scope':'Pure adapter APIs and exact original axiom parser with synthetic reports only',
 'review_harness_correction':'Initial audit-name comparison was updated to resolve short printed names through explicit open namespaces. No provider, audit or adapter source changed.',
 'not_claimed':['Lean verification','historical provider custody','complete odd79 controller','native admission','current425 mutation']
}
out=Path(__file__).with_name('review.json'); out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'passed':report['passed'],'failed':report['failed'],'report':str(out),'pin':pin(out)}))
