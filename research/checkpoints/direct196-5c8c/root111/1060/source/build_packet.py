#!/usr/bin/env python3
"""Pure text/identity construction. Never imports or invokes Lean/checker."""
from pathlib import Path
import hashlib,json,re,shutil

W=Path(__file__).resolve().parent
OLD=Path('/workspace/library-files/p196-root109-five-nine-five-nine-source-5c8c105226cc')
NS='Direct196Overflow.BTenSixZeroFourthReturn'
MODULE='P196.'+NS
SOURCE=W/'BTenSixZeroFourthReturn.lean'
AUDIT=W/'BTenSixZeroFourthReturn.full3.audit.lean'
PUBLIC=['previous_ten_six_zero_three_or_twelve',
        'actual_ten_six_zero_twelve_impossible','previous_ten_six_zero_three']
DEFINITION='TenSixZeroThreeEarlierAt'

def pin(p):
    b=Path(p).read_bytes()
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),
                git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def dump(name,value):
    p=W/name;p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(value,indent=2,ensure_ascii=False)+'\n')
def load(p): return json.loads(Path(p).read_text())
def decl(s,name):
    m=re.search(r'^(?:private )?(?:theorem|def) '+re.escape(name)+r'\b',s,re.M)
    assert m,name
    n=re.search(r'^(?:private )?(?:theorem|def|macro) |^end |^#print',s[m.end():],re.M)
    return s[m.start():m.end()+n.start() if n else len(s)].rstrip()+'\n'
def normalize_pin(p):
    return {'bytes':p['bytes'],'sha256':p['sha256'],'git_blob':p.get('git_blob',p.get('blob'))}
def source_path(module,row):
    candidates=[row.get('local_source'),row['source'].get('path'),
                str(OLD/('references/'+module+'.lean')),
                str(OLD/('references/additions/'+module+'.lean'))]
    for path in candidates:
        if path and Path(path).is_file():return Path(path)
    raise FileNotFoundError((module,candidates))

s=SOURCE.read_text()
pre=s[s.index('namespace '):s.index('macro ')]
audit='import '+MODULE+'\n'+pre
args={PUBLIC[0]:'t n c d bit can head',PUBLIC[1]:'t n d can head',PUBLIC[2]:'t n d can head'}
contracts=[]
for name in PUBLIC:
    body=decl(s,name)
    header=body.split(':=',1)[0].rstrip()
    audit+=header.replace('theorem '+name,'example',1)+' :=\n  '+name+' '+args[name]+'\n\n'
    contracts.append({'name':NS+'.'+name,'header':header,'complete_declaration':body})
definition=decl(s,DEFINITION)
rhs=definition.split(':=',1)[1].strip()
audit+='#check ('+DEFINITION+' : Nat → Nat → (Nat → Nat) → Prop)\n'
audit+='example (t n : Nat) (d : Nat → Nat) :\n    '+DEFINITION+' t n d = (\n'+rhs+') := rfl\n\n'
audit+='end '+NS+'\n\n'
for name in PUBLIC+[DEFINITION]: audit+='#print axioms '+NS+'.'+name+'\n'
AUDIT.write_text(audit)
dump('public_contracts.json',{'theorems':contracts,'definitions':[{
    'name':NS+'.'+DEFINITION,'header':definition.split(':=',1)[0].rstrip(),
    'expanded_body':rhs,'complete_declaration':definition}]})
dump('definition_inverse.json',{'definition':NS+'.'+DEFINITION,
    'source_rhs':rhs,'audit_rhs':audit.split(DEFINITION+' t n d = (\n',1)[1].split(') := rfl',1)[0],
    'literal_equal':rhs==audit.split(DEFINITION+' t n d = (\n',1)[1].split(') := rfl',1)[0],
    'theorem_headers_literal':all(x['header'].replace('theorem '+x['name'].split('.')[-1],'example',1) in audit for x in contracts)})

base=load(OLD/'references/old124.plan.json')
base_rows=base['providers']
if isinstance(base_rows,list): base_rows={r['module']:r for r in base_rows}
selected=load(OLD/'dependency_plan.selected.json')
previous=selected['providers']
if isinstance(previous,list): previous={r['module']:r for r in previous}
cfg=load(W/'references/CP162Original.config.json')
cfgrows={r['module']:r for r in cfg['parents']}
terminal_plan=load(W/'references/CP162Terminal.plan.json')
terminal_result=load(W/'references/CP162Terminal.result.json')
survivor_result=load(W/'references/CP162Survivor.result.json')
input_rows={}
for path,p in terminal_plan['input_files'].items():
    if '/sources/' in path and path.endswith('.lean'):
        module=path.split('/sources/',1)[1][:-5].replace('/','.')
        objpath=path.replace('/sources/','/lib/')[:-5]+'.olean'
        input_rows[module]={'source':normalize_pin(p),'object':normalize_pin(terminal_plan['input_files'][objpath])}
pool=dict(base_rows)
new_module_records={}
for module,row in input_rows.items():
    if module in pool:
        assert normalize_pin(pool[module]['source'])==row['source'],module
        assert normalize_pin(pool[module]['object'])==row['object'],module
        continue
    if module in previous:
        prior=previous[module]
        assert normalize_pin(prior['source'])==row['source'],module
        assert normalize_pin(prior['object'])==row['object'],module
        pool[module]=prior
        continue
    if module=='P196.Actual196BandP1SurvivorIncoming':
        original=survivor_result['target']
        evidence={'result':pin(W/'references/CP162Survivor.result.json'),
                  'plan':pin(W/'references/CP162Survivor.plan.json'),
                  'original_result_path':'references/CP162Survivor.result.json',
                  'original_three_stages':survivor_result['stages'],
                  'original_result':survivor_result}
        local=W/'references/CP162Survivor.source.lean.txt'
        status='EXACT_ORIGINAL_CP162_THREE_GATE_ACCEPTANCE'
    else:
        original=cfgrows[module]
        evidence={'original_reused_parent_record':original,
                  'original_configuration':pin(W/'references/CP162Original.config.json'),
                  'original_parent_reuse':cfg['parent_reuse'],
                  'terminal_original_result':pin(W/'references/CP162Terminal.result.json'),
                  'terminal_original_input_pairs':row,
                  'qualification':'Original accepted reused supplier, authenticated by exact original CP162 configuration and preserved terminal input pair. No new standalone gate claim, rebuild, replay or raw-object access.'}
        local=W/('references/'+module+'.lean')
        status='EXACT_ORIGINAL_CP162_REUSED_ACCEPTED_PARENT'
    imports=re.findall(r'^import\s+(\S+)',local.read_text(),re.M)
    assert imports==original['imports'],module
    assert pin(local)==row['source'],module
    pool[module]={'module':module,'source':row['source'],'object':row['object'],
                  'imports':imports,'local_source':str(local),'status':status,
                  'original_row':original,'evidence':evidence}
    new_module_records[module]=pool[module]

terminal='P196.Actual196BandP1TerminalHistories'
pool[terminal]={'module':terminal,'source':normalize_pin(terminal_result['target']['source']),
  'object':normalize_pin(terminal_result['object']),'imports':terminal_result['target']['imports'],
  'local_source':str(W/'references/CP162Terminal.source.lean'),
  'status':'EXACT_ORIGINAL_CP162_THREE_GATE_ACCEPTANCE',
  'original_row':terminal_result['target'],
  'evidence':{'original_result':terminal_result,'result':pin(W/'references/CP162Terminal.result.json'),
    'original_result_path':'references/CP162Terminal.result.json',
    'plan':pin(W/'references/CP162Terminal.plan.json'),
    'qualification':'Original three gates only, 1200 CPU seconds /1210 wall seconds; not upgraded to four gates.'}}
new_module_records[terminal]=pool[terminal]
imports=re.findall(r'^import\s+(\S+)',s,re.M)
graph={};order=[];external=set()
def visit(module):
    if module in graph:return
    if module in ('Lean','Std'):
        external.add(module);return
    deps=imports if module==MODULE else pool[module]['imports']
    graph[module]=deps
    for child in deps:visit(child)
    order.append(module)
visit(MODULE)
providers={m:pool[m] for m in order if m!=MODULE}
assert len(providers)==140,len(providers)
assert set(base_rows).issubset(providers)
assert all(providers[m]==base_rows[m] for m in base_rows)
target={'module':MODULE,'source':pin(SOURCE),'audit':pin(AUDIT),'imports':imports,
        'source_path':SOURCE.name,'audit_path':AUDIT.name,'status':'SOURCE_ONLY_UNCOMPILED',
        'theorem_endpoints':[NS+'.'+n for n in PUBLIC],
        'definition_endpoints':[NS+'.'+DEFINITION],
        'full_theorem_count':3,'definition_count':1}
dump('dependency_plan.json',{'schema':'p196.1060.source-plan.v1','status':'SOURCE_ONLY_UNCOMPILED',
    'providers':providers,'target':target,'graph':graph,'topological_order':order,
    'accepted_provider_count':len(providers),'pending_provider_count':0,'node_count':len(graph),
    'standard_runtime_roots':sorted(external),'old124_original_plan':pin(OLD/'references/old124.plan.json'),
    'additional_cp162_original_configuration':pin(W/'references/CP162Original.config.json'),
    'qualification':'All old124 provider rows literal. Additional accepted parent records retain their original CP162 reuse or three-gate qualification. Source/object/import pins are compared; no raw accepted object is fetched or read. New target remains uncompiled.',
    'native_actions':0,'accepted_dependency_rebuilds':0,'accepted_dependency_replays':0,
    'object_acquisitions':0,'restoration_actions':0,'original_transition_queries':0})
dump('references/CP162Additional.records.json',new_module_records)
shutil.copyfile(OLD/'references/old124.plan.json',W/'references/old124.plan.json')
dump('references/source_identity_checks.json',[{
    'module':m,'source':r['source'],'actual_source':pin(source_path(m,r)),
    'read_only_local_source':str(source_path(m,r)),
    'imports_literal':re.findall(r'^import\s+(\S+)',source_path(m,r).read_text(),re.M)==r['imports']
    } for m,r in providers.items()])
print(json.dumps({'providers':len(providers),'nodes':len(graph),'source':pin(SOURCE),'audit':pin(AUDIT),'plan':pin(W/'dependency_plan.json')}))
