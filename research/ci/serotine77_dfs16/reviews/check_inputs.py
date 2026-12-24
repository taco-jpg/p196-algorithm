from pathlib import Path
import ast, hashlib, json, re, zipfile
r=Path('/tmp/p196_r77_dfs16/gate_draft')
out=r.parent/'independent_control_review'
out.mkdir(exist_ok=True)
p=json.loads((r/'input_plan.json').read_text())
m='P196.K1WindowRetention.DFS'
t=p['targets'][m]
checks=[]
def check(n,c):
    if not c: raise AssertionError(n)
    checks.append(n)
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def pin(path):
    b=path.read_bytes()
    return {'bytes':len(b),'sha256':sha(b)}
check('sole exact target',p['target_order']==[m] and list(p['targets'])==[m])
check('six accepted imports',len(p['accepted_modules'])==p['accepted_module_count']==6)
check('six accepted closure plus target',p['closure_node_count']==7)
check('no pending imports',not p['pending_dependencies'])
check('target remains unaccepted',t['status']=='UNCOMPILED' and t['object_sha256'] is None and t['object_bytes'] is None and t['acceptance_receipt'] is None)
check('source exact original pin',t['source_sha256']=='282ec74ed9a1e1bd4efe424c9cfe66f3de107a788f4cf6265b87f5f1591c4e5e')
check('audit exact corrected pin',t['audit_sha256']=='f3ee218ad7dfa0005797b83526a78c9e05ef2c984e1cf29f46a7a859db16051a')
check('six accepted no native executions',p['accepted_dependency_compilations']==p['accepted_dependency_replays']==0 and all(not v['dependency_compilation'] and not v['dependency_replay'] for v in p['accepted_modules'].values()))
for name,b in p['source_audit_metadata_files'].items():
    data=(r/name).read_bytes()
    check(name+' bytes/hash',len(data)==b['bytes'] and sha(data)==b['sha256'])
    check(name+' Git blob',blob(data)==b['git_blob'])
source=(r/t['source_file']).read_text()
audit=(r/t['audit_file']).read_text()
norm=lambda s:re.sub(r'\s+','',s)
blocks=re.findall(r'^example\b(.*?)\s*:=\s*(.*?)\n#print axioms ([A-Za-z0-9_.]+)',audit,re.S|re.M)
check('sixteen complete audit examples',len(blocks)==16)
check('exact axiom endpoint list',[ep for _,_,ep in blocks]==t['endpoints'] and len(set(t['endpoints']))==16)
contracts=[]
for header,rhs,ep in blocks:
    name=ep.rsplit('.',1)[-1]
    match=re.search(r'^theorem\s+'+re.escape(name)+r'\b(.*?)\s*:=',source,re.S|re.M)
    check(ep+' declaration exists',match is not None)
    check(ep+' exact full type',norm(header)==norm(match.group(1)))
    check(ep+' same qualified constant',rhs.strip().startswith('@'+ep+' '))
    contracts.append({'endpoint':ep,'full_signature_whitespace_equal':True})
check('no custom axiom/sorry/admit/native_decide',not re.search(r'\b(?:axiom|sorry|admit|native_decide)\b',source+audit))
transport=json.loads((r/'provenance/six_accepted_import_transports.json').read_text())
parts=p['transport']['parts']
check('exact original 33 parts',len(parts)==33)
for actual,old in zip(parts,transport['parts']):
    check(actual['file']+' existing part identity',actual['git_blob']==old['git_blob'] and actual['sha256']==old['sha256'] and actual['bytes']==old['bytes'] and actual['file']=='inputs/nat12/'+old['path'])
bindings=json.loads((r/'existing_blob_bindings.json').read_text())
tree=json.loads((r/'existing_blob_tree_entries.json').read_text())
check('exact part bindings',bindings=={v['file']:v for v in parts})
check('exact tree references',tree==[{'path':'research/ci/serotine77_dfs16/'+v['file'],'mode':'100644','type':'blob','sha':v['git_blob']} for v in parts])
required=(r/'required_blobs.txt').read_text().splitlines()
check('exact required blob set',len(required)==33 and set(required)=={v['git_blob'] for v in parts})
z=zipfile.ZipFile('/tmp/p196_r77_word40_review/original-artifact/dependencies/nat12.zip')
graph={m:t['imports']}
import_rows=[]
oldbindings=json.loads((r/'provenance/original-dependency-bindings.json').read_text())
oldmods={v['module']:v for v in oldbindings['modules']}
for name,v in p['accepted_modules'].items():
    sb=z.read(v['source_archive_member'])
    ob=z.read(v['object_archive_member'])
    check(name+' accepted source pair',sha(sb)==v['source_sha256'] and len(sb)==v['source_bytes'] and blob(sb)==v['source_git_blob'])
    check(name+' accepted object pair',sha(ob)==v['object_sha256'] and len(ob)==v['object_bytes'])
    check(name+' exact original acceptance record',v['original_acceptance']==oldmods[name])
    imports=re.findall(r'^import\s+([^\n]+)',sb.decode(),re.M)
    check(name+' actual import graph',imports==v['imports'])
    graph[name]=imports
    import_rows.append({'module':name,'source_sha256':sha(sb),'object_sha256':sha(ob)})
check('target actual imports',re.findall(r'^import\s+([^\n]+)',source,re.M)==t['imports'])
seen=set()
stack=set()
def visit(n):
    if not n.startswith('P196.'): return
    check(n+' import available',n in graph)
    if n in seen: return
    check(n+' no import cycle',n not in stack)
    stack.add(n)
    for dep in graph[n]: visit(dep)
    stack.remove(n)
    seen.add(n)
visit(m)
check('exact reachable project closure',seen==set(p['project_closure'])==set(graph))
nq=p['norm_qualification']
check('Norm non-strict retained',nq['warning_as_error'] is False and nq['original_compile_receipt']['warning_as_error'] is False)
check('Norm original qualification byte-equivalent',nq==transport['norm_qualification'])
helper=(r/'bounded.py').read_bytes()
check('successful 4GiB helper exact',sha(helper)=='aa23bc3c4157176593f53dfdc12fc1acf385dfac4d15f19aa982dcfac3ee587a')
ast.parse(helper)
check('helper source parses',True)
sb=json.loads((r/'source/SOURCE_BINDING.json').read_text())
historical={'artifact':'source/SOURCE_BINDING.json','historical_Step_sha256':sb['frozen_nat_sources']['Step'],'actual_accepted_Step_sha256':p['accepted_modules']['P196.K1WindowRetention.Step']['source_sha256'],'interpretation':'Historical owner metadata is preserved; runtime authority must be the accepted pair pin in input_plan. No historical file should be relabeled as current acceptance.'}
report={'schema':'p196-dfs16-independent-input-review-v1','status':'PASS_INPUTS_AND_TYPES_PENDING_CONTROLS_REVIEW','checks_count':len(checks),'checks':checks,'pins':{n:pin(r/n) for n in ['input_plan.json','bounded.py','existing_blob_bindings.json','existing_blob_tree_entries.json','required_blobs.txt',t['source_file'],t['audit_file'],t['contracts_file']]},'target':m,'endpoint_count':16,'contracts':contracts,'accepted_modules':import_rows,'closure':sorted(seen),'norm_qualification':nq,'historical_metadata_qualification':historical,'controller_review_pending':True,'manifest_review_pending':True,'workflow_final_pin_pending':True,'native_calls':0,'remote_mutations':0,'source_or_control_edits':0,'unresolved_input_type_findings':[]}
f=out/'input_review.json'
f.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'path':str(f),'bytes':f.stat().st_size,'sha256':sha(f.read_bytes()),'checks':len(checks)}))
