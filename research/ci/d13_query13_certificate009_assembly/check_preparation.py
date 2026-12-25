#!/usr/bin/env python3
"""Read-only source, schema, namespace, resource and receipt-binding checks."""
from pathlib import Path
import ast, copy, hashlib, json, re
import yaml

P=Path(__file__).resolve().parent
B=P.parent/'certificate009_leaf136'
checks=[]
def ok(name, condition, details=None):
    checks.append({'name':name,'pass':bool(condition),**({} if details is None else {'details':details})})
    if not condition: raise AssertionError(name)
def read(name): return json.loads((P/name).read_text())
def sha(text): return hashlib.sha256(text.encode()).hexdigest()
def ident(text):
    b=text.encode();return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def funcs(text):
    return {n.name:ast.get_source_segment(text,n) for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)}
def literal(text,name):
    for n in ast.parse(text).body:
        if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in n.targets): return ast.literal_eval(n.value)
    raise KeyError(name)

runtime=read('RUNTIME_INDEX.json');c=read('source_pins_coverage.json');ctx=read('CONTEXT534.json');cp=read('COPY_PLAN.json')
base=json.loads((B/'source_pins_coverage.json').read_text());ft=read('FILE_TABLE.json');manifest=read('SOURCE_MANIFEST.json');delta=read('CONTROLLER_DELTA.json')
for r in runtime['files']: ok('exact current local identity '+r['name'],ident((P/r['name']).read_text())=={k:r[k] for k in ['blob','sha256','bytes']})
for name in ['restore_accepted534.py','gate.py','make_report.py','publish_lane.py','build_controls.py','prepare_metadata.py']:
    ast.parse((P/name).read_text(),filename=name);ok('Python AST syntax only '+name,True)
wf=yaml.load((P/'workflow.yml').read_text(),Loader=yaml.BaseLoader);ok('workflow YAML syntax only',isinstance(wf,dict))

for name,edits in delta['files'].items():
    before=(B/name).read_text();after=(P/('restore_accepted534.py' if name=='restore_accepted296.py' else name)).read_text();s=before
    for i,e in enumerate(edits):
        ok(name+' forward count '+str(i),s.count(e['old'])==e['count']);s=s.replace(e['old'],e['new'])
    ok(name+' forward exact bytes',s==after)
    for i,e in enumerate(reversed(edits)):
        ok(name+' reverse count '+str(i),s.count(e['new'])==e['count']);s=s.replace(e['new'],e['old'])
    ok(name+' reverse exact bytes',s==before)
old_gate=(B/'gate.py').read_text();gate=(P/'gate.py').read_text()
for name in delta['ten_proof_functions_exact']: ok('unchanged proof/runtime function '+name,funcs(old_gate)[name]==funcs(gate)[name])
ok('validate_plan only accepted count changed',funcs(old_gate)['validate_plan'].replace("== 296","== 534")==funcs(gate)['validate_plan'])
old_wrap=(B/'restore_accepted296.py').read_text();wrap=(P/'restore_accepted534.py').read_text()
a="        label = group['label']";b="    assert set(recovered) == ADDED"
v0=old_wrap[old_wrap.index(a):old_wrap.index(b)]
v1=wrap[wrap.index(a):wrap.index(b)]
back=v1.replace("assert master['completed_targets'] == group['modules']","assert master['completed_targets'] == ADDED_ORDER").replace("assert pins['target_order'] == group['modules']","assert pins['target_order'] == c['historical_leaf135_target_order']")
ok('entire original receipt validator exact after two explicit group-order substitutions',back==v0,{'baseline_bytes':len(v0.encode()),'baseline_sha256':sha(v0),'current_bytes':len(v1.encode()),'current_sha256':sha(v1)})
for name in ['digest','safe']: ok('unchanged wrapper primitive '+name,funcs(old_wrap)[name]==funcs(wrap)[name])
ok('new wrapper has no subprocess execution',not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and isinstance(n.func.value,ast.Name) and n.func.value.id=='subprocess' for n in ast.walk(ast.parse(wrap))))
ok('only exact296 delegate and original publication validator are imported at future runtime',wrap.count('runpy.run_path(')==2 and "old_plan = json.loads(original_caller_raw)" in wrap)
ok('original helper bytes unchanged',ident(old_wrap)=={k:cp['base296_helper'][k] for k in ['blob','sha256','bytes']})
ok('original caller bytes unchanged',ident((B/'source_pins_coverage.json').read_text())=={k:cp['base296_caller'][k] for k in ['blob','sha256','bytes']})
ok('exact original296 caller and helper contracts',c['base296_original_caller']==cp['base296_caller'] and c['base296_restoration_helper']==cp['base296_helper'] and c['base296_context']==base['accepted_context'])
ok('historical delegate source slots are the original accepted Leaf136 order',base['target_order']==cp['groups'][0]['group']['modules'])
for m in base['target_order']:
    old=base['targets'][m];row=ctx['modules'][m]
    ok('accepted delegate source identity '+m,old['source_sha256']==row['source_sha256'] and old['source_bytes']==row['source_bytes'] and old['imports']==row['imports'])

for m,row in base['modules'].items(): ok('original296 module preserved '+m,ctx['modules'][m]==row)
base_files=json.loads((B/'CONTEXT296.json').read_text())['files']
for path,pin in base_files.items(): ok('original772 accepted file preserved '+path,ctx['files'][path]==pin)
ok('534/1248 accepted union',len(ctx['modules'])==534 and len(ctx['files'])==1248)
ok('caller exact534 module map',c['modules']==ctx['modules'])
added=[]
for entry in cp['groups']:
    leaf=entry['leaf'];g=entry['group'];order=g['modules'];added.extend(order)
    expected=['P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row'+str(i) for i in range(leaf*16,leaf*16+16)]
    expected.append('P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf'+str(leaf))
    ok('original leaf order '+str(leaf),order==expected and len(g['records'])==263)
    ok('original dependency/master status '+str(leaf),g['original_dependency_count']==296 and g['original_master_status']=='passed')
    ok('original master identity '+str(leaf),g['records']['strict-object-verification.json']['sha256']==g['master_sha256'])
    for i,m in enumerate(order):
        row=ctx['modules'][m];prov=row['provenance'];pair=g['pairs'][m]
        ok('original passed source/replay/audit '+m,row['new_compilation'] is False and all(prov[k]==0 for k in ['build_exit_code','replay_exit_code','endpoint_audit_exit_code']))
        ok('original master/target provenance '+m,prov['master_sha256']==g['master_sha256'] and prov['target_sha256']==g['records']['target-'+str(i)+'.json']['sha256'] and prov['source_commit']==g['original_source_commit'] and prov['receipt_commit']==g['original_receipt_commit'])
        ok('exact original source/object pair '+m,pair['source']['sha256']==row['source_sha256'] and pair['source']['bytes']==row['source_bytes'] and pair['object_sha256']==row['object_sha256'] and pair['object_bytes']==row['object_bytes'])
        ok('exact original encoded binding '+m,pair['encoded_object']['sha256']==prov['encoded_object_sha256'] and pair['encoded_object']['blob']==prov['encoded_object_blob'] and pair['encoded_object']['bytes']==prov['encoded_object_bytes'])
        ok('accepted object size below unchanged limit '+m,0<row['object_bytes']<=32*1024**2)
ok('fourteen disjoint exact original groups',len(cp['groups'])==14 and len(added)==len(set(added))==238 and added==cp['added_order'])
ok('wrapper exact added module sequence',literal(wrap,'ADDED_ORDER')==added)
ok('all union modules exactly accounted',set(ctx['modules'])==set(base['modules'])|set(added))

module=manifest['module'];row=c['targets'][module]
ok('sole new whole assembler target',c['target_order']==[module] and set(c['targets'])=={module} and module not in ctx['modules'])
expected_files=dict(ctx['files']);expected_files[row['source']]={'sha256':row['source_sha256'],'bytes':row['source_bytes']}
ok('exact1249 input files',c['files']==expected_files and len(c['files'])==1249)
source=(P/'Certificate009.lean').read_text();audit=(P/'Certificate009.audit.txt').read_text();endpoints=audit.strip().splitlines()
ok('frozen whole source/audit identity',ident(source)==manifest['source'] and ident(audit)==manifest['audit'])
ok('sixteen full public endpoint selectors',len(endpoints)==16 and endpoints==row['endpoints']==re.findall(r'^#print axioms ([A-Za-z0-9_.]+)$',source,re.M))
ok('gate exact source and endpoint tables',literal(gate,'TARGET_SOURCE_PINS')=={module:row['source_sha256']} and literal(gate,'TARGET_ENDPOINTS')=={module:endpoints} and literal(gate,'LANE_TARGETS')=={'coverage':[module]})
ok('sixteen exact accepted leaf imports',row['imports']==re.findall(r'^import ([A-Za-z0-9_.]+)$',source,re.M)==read('ACCEPTED_CLOSURE.json')['direct_imports'])
for i,m in enumerate(row['imports']):
    leaf=134+i;name='UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf'+str(leaf)+'.row_block_'+str(leaf)
    ok('actual accepted leaf endpoint '+str(leaf),name in ctx['modules'][m]['provenance']['axioms'])
    ok('exact imported theorem constant '+str(leaf),'theorem row_block_'+str(leaf)+' : RowBlock '+str(leaf)+' :=\n  Certificate009Leaf'+str(leaf)+'.row_block_'+str(leaf) in source)
reached=set()
def visit(m):
    if not m.startswith('P196.'): return
    if m in reached: return
    ok('accepted import exists '+m,m in ctx['modules']);reached.add(m)
    for dep in ctx['modules'][m]['imports']: visit(dep)
for m in row['imports']:visit(m)
ok('465 exact accepted imports',len(reached)==465 and sorted(reached)==c['target_reachable_project_dependencies'])
ok('unchanged Lean options',all(s in source for s in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 8000000']))

pd=read('PINS_DELTA.json')
def apply(a,ops,reverse=False):
    a=copy.deepcopy(a)
    for e in reversed(ops) if reverse else ops:
        p=a
        for k in e['path'][:-1]:p=p[k]
        k=e['path'][-1]
        if reverse:
            if e['op']=='add':ok('inverse JSON addition '+str(e['path']),p.pop(k)==e['after'])
            elif e['op']=='remove':ok('inverse JSON removal '+str(e['path']),k not in p);p[k]=e['before']
            else:ok('inverse JSON replacement '+str(e['path']),p[k]==e['after']);p[k]=e['before']
        else:
            if e['op']=='remove':ok('forward JSON removal '+str(e['path']),p.pop(k)==e['before'])
            elif e['op']=='add':ok('forward JSON addition '+str(e['path']),k not in p);p[k]=e['after']
            else:ok('forward JSON replacement '+str(e['path']),p[k]==e['before']);p[k]=e['after']
    return a
ok('caller exact forward structural',apply(base,pd['operations'])==c)
ok('caller exact inverse structural',apply(c,pd['operations'],True)==base)
for path,pin in base['public_files'].items():ok('old public pin preserved '+path,c['public_files'][path]==pin)
table={r['path']:r for r in ft['files']}
for path,pin in c['public_files'].items():ok('current public pin bound to material '+path,path in table and all(table[path][k]==pin[k] for k in ['sha256','bytes']) and table[path]['mode']=='100644')
ok('unchanged public input/object bound',"OBJECT_LIMIT = 32 * 1024**2" in wrap)
ok('canonical caller status matches unchanged main literal',c['status']=='PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT' and "assert c['status'] == '"+c['status']+"'" in funcs(gate)['main'])
ok('root-only one-attempt native guard preserved',"GITHUB_RUN_ATTEMPT'] == '1'" in gate and "'EXECUTION_GUARD.json').open('x')" in gate)
roots=read('ORIGINAL_OUTPUT_ROOTS.json')
ok('isolated current output against every preserved group root',roots['current_output'] not in roots['historical_roots'] and len(roots['historical_roots'])==43)
for n in ['gate.py','make_report.py','publish_lane.py']:ok('current output literal '+n,"d13-query13-certificate009-assembly-" in (P/n).read_text())
ok('workflow exact branch and current output',wf['on']['push']['branches']==[c['branch']] and 'd13-query13-certificate009-assembly-' in (P/'workflow.yml').read_text())
ok('workflow one caller digest',wf['jobs']['verify']['strategy']['matrix']['include']==[{'lane':'coverage','pins':ident((P/'source_pins_coverage.json').read_text())['sha256']}])
ok('fixed workflow timeouts',wf['jobs']['verify']['timeout-minutes']=='165' and any(s.get('timeout-minutes')=='155' for s in wf['jobs']['verify']['steps']))
ok('fixed8GiB shell limit','ulimit -v 8388608' in (P/'workflow.yml').read_text())
ok('fixed1200/1210/8GiB process limits',funcs(gate)['run']==funcs(old_gate)['run'])
wd=read('WORKFLOW_DELTA.json');s=(B/'workflow.yml').read_text()
for i,e in enumerate(wd['edits']):ok('workflow forward count '+str(i),s.count(e['old'])==e['count']);s=s.replace(e['old'],e['new'])
ok('workflow byte-exact forward',s==(P/'workflow.yml').read_text())
for i,e in enumerate(reversed(wd['edits'])):ok('workflow reverse count '+str(i),s.count(e['new'])==e['count']);s=s.replace(e['new'],e['old'])
ok('workflow byte-exact reverse',s==(B/'workflow.yml').read_text())
publication=base['publication_helper']
ok('unchanged original publication helper and cap32 version',c['publication_helper']==publication and publication['sha256']=='dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3')

out={'schema':'p196-whole009-preparation-static-checks-v1','status':'PASS','counts':runtime['counts'],
     'checks':checks,'passed':len(checks),'failed':0,'source':manifest['source'],'audit':manifest['audit'],'caller':ident((P/'source_pins_coverage.json').read_text()),
     'parse_only':{'python_files':6,'yaml_files':1,'imported_runtime_helpers':0},
     'original_validator':{'bytes':len(v0.encode()),'sha256':sha(v0),'current_bytes':len(v1.encode()),'current_sha256':sha(v1),'changes':'two exact original-group order lookups only'},
     'scope':'Static metadata/source/control inspection only. No production helper, compiler, replay, old-object decoder, graph query, or source formatter invoked.',
     'compiler_calls':0,'helper_calls':0,'old_object_decodes':0,'query_calls':0,'native_acceptance_claimed':False}
(P/'STATIC.json').write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':'PASS','checks':len(checks),'static':ident((P/'STATIC.json').read_text()),'counts':runtime['counts'],'original_validator':out['original_validator']}))
