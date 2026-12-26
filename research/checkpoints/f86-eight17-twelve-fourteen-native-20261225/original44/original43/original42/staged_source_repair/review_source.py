#!/usr/bin/env python3
"""Data-only independent Eight17 structural-repair review. No archived code execution."""
from pathlib import Path
import hashlib, json, re, stat

HERE=Path(__file__).resolve().parent
PACKET=Path('/home/agent/cap_eight17_stack_repair_0001/packet')
ROOT='research/checkpoints/f86-eight17-staged-row-repair-20261225'
CANDIDATE='b26f798179fb355ddfbc6f1272bc1fbe0fc4b4f9'
PARENT='2d56d68c1b9d91f91f51bacc04904a3c2743a5be'
MODULE='P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSeventeen'
NAME='actual196_0001000_ten_eight_four_nine_seventeen'
ENDPOINT=MODULE+'.'+NAME
checks=[]
def ck(name, value, detail=None):
    row={'check':name,'pass':bool(value)}
    if detail is not None: row['detail']=detail
    checks.append(row)
    if not value: raise AssertionError(name)
def ident(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def emit(name,obj):
    b=(json.dumps(obj,ensure_ascii=False,indent=2)+'\n').encode()
    (HERE/name).write_bytes(b)
    return {'file':name,**ident(b)}
def clean(s):
    out=[];i=0;depth=0
    while i<len(s):
        if s.startswith('/-',i): depth+=1;i+=2;continue
        if depth and s.startswith('-/',i):depth-=1;i+=2;continue
        if depth:i+=1;continue
        if s.startswith('--',i):
            j=s.find('\n',i);i=len(s) if j<0 else j;continue
        out.append(s[i]);i+=1
    ck('balanced Lean comments',depth==0)
    return ''.join(out)
def git_tree(rows):
    root={}
    for r in rows:
        d=root
        parts=r['path'].split('/')
        for p in parts[:-1]:d=d.setdefault(p,{})
        d[parts[-1]]=(r['mode'],r['git_blob_sha1'])
    def build(d):
        es=[]
        for n,v in d.items():
            mode,sha=('40000',build(v)) if isinstance(v,dict) else v
            es.append((n+('/' if mode=='40000' else ''),mode,n,sha))
        body=b''.join(m.encode()+b' '+n.encode()+b'\0'+bytes.fromhex(s) for _,m,n,s in sorted(es))
        return hashlib.sha1(b'tree '+str(len(body)).encode()+b'\0'+body).hexdigest()
    return build(root)

authority=json.loads((HERE/'GIT_AUTHORITY.json').read_bytes())
gate_tree=json.loads((HERE/'ORIGINAL_GATE_TREE.json').read_bytes())
tree={x['path']:x for x in authority['packet']['tree'] if x['type']=='blob'}
rows=[];bodies={}
for p in sorted(PACKET.rglob('*')):
    if p.is_file():
        rel=p.relative_to(PACKET).as_posix();b=p.read_bytes();bodies[rel]=b
        row={'path':rel,'mode':format(stat.S_IFREG|stat.S_IMODE(p.stat().st_mode),'o'),**ident(b)}
        rows.append(row)
        ck('complete actual Git body '+rel,rel in tree and tree[rel]['sha']==row['git_blob_sha1'] and tree[rel]['size']==len(b))
        ck('regular 100644 mode '+rel,row['mode']==tree[rel]['mode']=='100644')
        ck('complete remote candidate readback '+rel,any(x['path']==rel and x['sha256']==row['sha256'] and x['full_readback_pass'] for x in authority['full_readbacks']))
        if rel.endswith('.json'):json.loads(b)
ck('all 22 candidate files covered',len(rows)==len(tree)==22)
ck('candidate packet Git tree reproduced',git_tree(rows)==authority['packet']['sha'])
ck('candidate commit and sole genuine failure parent',authority['candidate']['sha']==CANDIDATE and [x['sha'] for x in authority['candidate']['parents']]==[PARENT])
ck('candidate root tree',authority['candidate']['tree']['sha']==authority['root']['sha']=='a4527844942e66ec1b1f4d532b7df129d96d98c9')
for now,old,allowed in [('root','parent_root','research'),('research','parent_research','checkpoints')]:
    a={x['path']:(x['mode'],x['sha']) for x in authority[now]['tree'] if x['path']!=allowed}
    b={x['path']:(x['mode'],x['sha']) for x in authority[old]['tree'] if x['path']!=allowed}
    ck('only declared subtree changed in '+now,a==b)
oldcp={x['path']:(x['mode'],x['sha']) for x in authority['parent_checkpoints']['tree']}
newcp={x['path']:(x['mode'],x['sha']) for x in authority['checkpoints']['tree']}
ck('source packet is sole added checkpoint',set(newcp)-set(oldcp)=={ROOT.split('/')[-1]} and all(newcp[k]==v for k,v in oldcp.items()))
manifest=json.loads(bodies['SOURCE_MANIFEST.json'])
ck('source manifest excludes only itself',set(x['path'] for x in manifest['rows'])==set(bodies)-{'SOURCE_MANIFEST.json'})
for r in manifest['rows']:
    ck('manifest complete identity '+r['path'],all(r[k]==next(x for x in rows if x['path']==r['path'])[k] for k in ['mode','bytes','sha256','git_blob_sha1']))
gt={x['path']:x for x in gate_tree['tree'] if x['type']=='blob'}
origins=json.loads(bodies['ORIGIN_READBACKS.json'])
for r in origins['rows']:
    q=r['source_path'].removeprefix('research/checkpoints/f86-eight17-native-20261225/')
    ck('original parent evidence preserved '+r['packet_path'],q in gt and gt[q]['sha']==ident(bodies[r['packet_path']])['git_blob_sha1'] and gt[q]['size']==len(bodies[r['packet_path']]))

src=bodies['draft/OuterElevenTenEightFourNineSeventeen.lean.txt']
old=bodies['original/OuterElevenTenEightFourNineSeventeen.lean.txt']
audit=bodies['draft/FullTypeAudit.lean.txt']
s=src.decode();o=old.decode();a=audit.decode()
delta=json.loads(bodies['EXACT_SOURCE_DELTA.json']);ck('exactly one declared proof replacement',len(delta['groups'])==1)
g=delta['groups'][0];before=g['before'].encode();after=g['after'].encode()
ck('unique original 151-byte span',old.count(before)==1 and len(before)==151)
ck('unique new 1655-byte span',src.count(after)==1 and len(after)==1655)
ck('actual UTF8 source offset',old.index(before)==g['old_utf8_offset']==21843)
ck('whole-source exact forward',old.replace(before,after,1)==src)
ck('whole-source exact inverse',src.replace(after,before,1)==old)
ck('source identities',ident(old)==delta['old_source'] and ident(src)==delta['new_source'])
ck('proof-body identities',ident(before)==g['before_binding'] and ident(after)==g['after_binding'])
ck('unchanged full original audit',audit==bodies['original/FullTypeAudit.lean.txt'])
ck('source new30382/audit1775',len(src)==30382 and len(audit)==1775)
cs=clean(s);co=clean(o)
for word in ['sorry','admit','axiom','native_decide','unsafe','implemented_by']:
    ck('no forbidden proof mechanism '+word,re.search(r'\b'+word+r'\b',cs) is None)
ck('imports exact',re.findall(r'^import .+$',s,re.M)==re.findall(r'^import .+$',o,re.M)==['import P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation'])
ck('source options exact',re.findall(r'^set_option .+$',s,re.M)==re.findall(r'^set_option .+$',o,re.M))
headers=lambda x:re.findall(r'^(?:private )?theorem\s+.*?(?=:=)',x,re.M|re.S)
oh=headers(o);nh=headers(s)
ck('all20 theorem headers exact',oh==nh and len(oh)==20)
defs=lambda x:re.findall(r'^private def\s+.*?(?=\n(?:private |/--|theorem ))',x,re.M|re.S)
ck('all6 definitions exact',defs(o)==defs(s) and len(defs(s))==6)
pub='theorem '+NAME
suffix=s[s.index(pub):];old_suffix=o[o.index(pub):]
ck('entire public 4514-byte suffix exact',suffix==old_suffix and len(suffix.encode())==4514)
literal=suffix.split(pub,1)[1].split(' := by',1)[0]
audit_literal=a.split('example',1)[1].split(' := by',1)[0]
ep=json.loads(bodies['ENDPOINTS.json'])['endpoints'][0]
ck('source audit and ENDPOINTS full literal type exact',literal==audit_literal==ep['literal_type']==ep['audit_literal_type'])
ck('exact original full literal digest',hashlib.sha256(literal.encode()).hexdigest()==ep['literal_type_sha256']==ep['audit_literal_type_sha256'])
names=re.findall(r'^    \(([A-Za-z][A-Za-z0-9_]*)\s*:',literal,re.M)
# The first line contains four binders, while every later line has one.
names=['t','ht','d','L']+names[1:]
ck('all17 original binders and14 premises',names==['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree'])
ck('full audit exact SAME argument application',('    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree') in a)
ck('single full qualified audit endpoint',a.count('example')==1 and ('#print axioms '+ENDPOINT) in a and ('#check '+ENDPOINT) in a)

cert=json.loads(bodies['FIXED_ROW_CERTIFICATES.json'])
fixed=[]
def ng(p,cut):
    lows=[0]
    for v in p[:-1]:lows.append((v+lows[-1])//10)
    high=[0]*11;high[10]=cut
    for i in range(9,-1,-1):high[i]=(p[i]+high[i+1])//10
    return [(p[i]+lows[i])%10+(p[i]+high[i+1])%10 for i in range(10)]
for row in cert['rows']:
    name=row['proof_name'];got=ng(row['input'],row['reflected_cut'])
    ck('fixed one-edge arithmetic '+name,got==row['output'])
    match=re.search(r'have '+name+r' :.*?=\s*\(⟨([^⟩]+)⟩ : Ten\) := rfl',after.decode(),re.S)
    ck('literal rfl certificate output '+name,match is not None and [int(x.strip()) for x in match.group(1).split(',')]==got)
    fixed.append({**row,'independent_output':got})
ck('seven certificates only',len(fixed)==7 and [x['proof_name'] for x in fixed]==['hT','hR0','hR1','hQ00','hQ01','hQ10','hQ11'])
ck('qModel exact three-step definition','ngTen (ngTen (ngTen (seedTen 4 9 z) a) b) c' in s)
composition='(congrArg (fun p : Ten => ngTen (ngTen p bb) cc) hT).trans\n      ((congrArg (fun p : Ten => ngTen p cc) hRstep).trans hQstep)'
ck('two congruences and exact transitivity chain',composition in after.decode())
ck('bit exhaustiveness retains original bounds',after.startswith(before.split(b'  rcases')[0]))
for b,c,hname in [(0,0,'hQ00'),(0,1,'hQ01'),(1,0,'hQ10'),(1,1,'hQ11')]:
    row=next(x for x in fixed if x['proof_name']==hname)
    ck('final literal goal '+str((b,c)),row['output'][6]==10 and 1<=row['output'][9]<=4)
    ck('exact composed branch '+str((b,c)),f'hCompose {b} {c} _ _ hR{b} {hname}\n      rw [hrow]\n      decide' in after.decode())
ck('Q9=3 explicitly retained',next(x for x in fixed if x['proof_name']=='hQ10')['output'][9]==3)
ck('no local or global new assumptions','axiom' not in clean(after.decode()) and 'classical' not in after.decode())

prior=json.loads(bodies['reference/PRIOR_INDEPENDENT_SOURCE_REVIEW.json'])
ck('genuine prior review source audit full type exact',prior['status']=='PASS_UNCOMPILED' and prior['source']['sha256']==ident(old)['sha256'] and prior['audit']['sha256']==ident(audit)['sha256'] and prior['literal_full_type']==literal)
inputs=json.loads(bodies['authority/ACCEPTED_INPUTS42.json']);graph=json.loads(bodies['authority/EXACT_SOURCE_CLOSURE.json'])
ck('all42 original manifest bytes unchanged',bodies['authority/ACCEPTED_INPUTS42.json']==Path('/home/agent/root_eight17_activation/accepted_imports.json').read_bytes())
ck('exact42 unique accepted modules',len(inputs['imports'])==42 and len({x['module'] for x in inputs['imports']})==42)
gg={x['module']:x['imports'] for x in inputs['imports']};gg[MODULE]=[s.splitlines()[0][7:]]
ck('actual43 graph matches declared graph',gg==graph['graph'] and len(gg)==43)
ck('79project5Std edges',sum(d in gg for ds in gg.values() for d in ds)==79 and sum(d=='Std' for ds in gg.values() for d in ds)==5)
order=[];active=set();done=set()
def visit(n):
    ck('acyclic dependency visit '+n,n not in active)
    if n in done:return
    active.add(n)
    for d in gg[n]:
        ck('dependency closes '+n+' -> '+d,d in gg or d=='Std')
        if d in gg:visit(d)
    active.remove(n);done.add(n);order.append(n)
visit(MODULE)
ck('all43 nodes reachable from sole target',set(order)==set(gg))
historical_order=graph['topological_order']
ck('inherited topological label discrepancy is exact',set(historical_order)-set(gg)=={'P196.Actual196NongrowthAdjacency.OuterElevenTenEighthNinthCompatibility'} and set(gg)-set(historical_order)=={MODULE})
for i,row in enumerate(inputs['imports']):
    ck('preserved input original42 record '+str(i),row==json.loads(Path('/home/agent/root_eight17_activation/accepted_imports.json').read_bytes())['imports'][i])
run=json.loads(bodies['failure/run.json']);stage=run['stages'][0]
ck('actual original failedcompile only',run['status']=='failed' and run['native_processes_started']==1 and len(run['stages'])==1 and run['targets']==[] and stage['returncode']==-6)
ck('original stackoverflow raw log bound',ident(bodies['failure/compile.log'])['sha256']==stage['log_sha256']=='1d585ca2457f796085080a27322dcd6d72331a0c7c93241d4a9ac6067ede21bd' and len(bodies['failure/compile.log'])==36 and b'Stack overflow detected. Aborting.' in bodies['failure/compile.log'])
ck('original42 preservation passed',stage['postcheck']['status']=='passed' and stage['postcheck']['restored_objects']['status']=='passed' and stage['postcheck']['accepted_import_count']==42)
ck('original5151 runtime postcheck passed',stage['postcheck']['runtime']['status']=='passed' and stage['postcheck']['runtime']['actual_entries']==5151)

bindings={'schema':1,'status':'PASS_INDEPENDENT_STATIC_SOURCE_BINDINGS','candidate':CANDIDATE,'candidate_tree':authority['root']['sha'],'packet_tree':authority['packet']['sha'],'files':rows,'full_remote_readbacks':authority['full_readbacks'],'source_delta':delta,'public_literal_type':literal,'theorem_headers':nh,'fixed_one_step_certificates':fixed,'independent_topological_order':order,'historical_topological_order':historical_order,'original42_records':inputs['imports'],'checks':checks,'check_count':len(checks),'all_pass':all(x['pass'] for x in checks),'reviewer_checker':ident(Path(__file__).read_bytes()),'no_Lean_checker_controller_provider_or_ref_execution':True}
bid=emit('INDEPENDENT_BINDINGS.json',bindings)
review={'schema':1,'status':'PASS_UNCOMPILED','reviewer':'root/uniform_gluing','review_kind':'Independent exact one-private-proof structural repair review, complete source/type preservation and immutable original evidence binding.',
 'candidate':{'repository':'taco-jpg/p196-algorithm','commit':CANDIDATE,'tree':authority['root']['sha'],'sole_parent':PARENT,'root':ROOT,'packet_tree':authority['packet']['sha']},
 'source':{'file':'draft/OuterElevenTenEightFourNineSeventeen.lean.txt',**ident(src)},'audit':{'file':'draft/FullTypeAudit.lean.txt',**ident(audit)},'endpoint':ENDPOINT,
 'exact_source_scope':{'accepted_inputs':42,'pending_imports':0,'new_modules':1,'endpoints':1},'original_public_binders':17,'original_telescope_premises':14,'literal_full_type':literal,
 'conclusion':'No concrete mathematical, API, type or literal-reduction defect was found in the staged proof. Full-module compilation, resource fit, official replay and imported audit remain unobserved for this repaired source.',
 'independent_findings':[
 'The only source change is the 151-byte private seventeen_one_model body replaced by 1655 bytes. The exact inverse recovers all28878 original source bytes; all20 headers, six definitions, imports, options, same-history transports,4514-byte public suffix and1775-byte audit remain identical.',
 'Seven explicit one-transition row equalities are independently checked from the source low/high recurrence. Each closed equality is stated with rfl, without a new proof assumption or imported certificate.',
 'The local hCompose applies congrArg to hT under two further ngTen applications, congrArg to hRstep under the final application, then transitivity with hQstep. Its left side is definitionally the original qModel17 1bb cc.',
 'The existing hb and hc bounds give exactly four boundary-bit cases. Each branch rewrites the full model to a literal Ten record before ordinary decide; the remaining conjunction is only10=10 and closed Nat inequalities.',
 'The four Q9 values are1,2,3,4 while Q6=10. Q9=3 remains permitted; no actual-prefix realization or contradiction is asserted.',
 'The complete unchanged public proof uses one accepted EightContinuation application to obtain the SAME canonical grandpredecessor and predecessor, derives width room from their symmetry, then uses the SAME actual U,T,R cuts. No witness, age or width premise was added.',
 'All42 original accepted source/object/provider/authority records, historical mode unknowns, null trace/replay keys and original runtime provenance remain byte-exact. No accepted proof was rerun.',
 'The original compile aborted with returncode-6 after11.697065072000015 seconds. Its36-byte log does not identify a theorem. This structural repair is not a demonstrated localization or performance improvement.',
 'The inherited graph/target_graph are correct; the copied historical topological_order retains the predecessor EightNinthCompatibility label. This review independently reconstructs the exact43-node/79-project/5-Std order. The historical body is preserved; a truthful current projection must be separately bound in retry controls.'
 ],
 'accepted_input_review':{'graph_nodes':43,'project_edges':79,'standard_edges':5,'sole_direct_import':s.splitlines()[0][7:],'current42_manifest':{'file':'authority/ACCEPTED_INPUTS42.json',**ident(bodies['authority/ACCEPTED_INPUTS42.json'])},'all42_original_records_unchanged':True,'no_pending_dependency':True,'historical_topological_order_is_current':False,'correct_current_order':order,'historical_graph_body_preserved':True},
 'original_failure':{'commit':PARENT,'run':51869784267,'job':160363944556,'attempt':1,'bootstrap':'5ae80b43f2885007bfafbd15722bfb9da6222f18','returncode':-6,'seconds':stage['seconds'],'faulting_declaration':None,'faulting_declaration_status':'UNKNOWN','log':{'file':'failure/compile.log',**ident(bodies['failure/compile.log'])},'no_new_object_replay_or_audit':True},
 'authorship_and_independence':{'original_mathematical_source_author':'root/uniform_gluing','current_staged_repair_author':'root/cap_continuation','current_reviewer':'root/uniform_gluing','disclosure':'This reviewer authored the earlier mathematical source and related controls, but did not author or edit this staged proof replacement. The unchanged mathematical baseline is reused through Cap genuine prior independent f0080654 review; the current repair and every current byte/type binding were reviewed independently. Root owns subsequent independent controls review and activation.','prior_independent_source_review':{'commit':'f00806547265a472da7a4e6b3b25af3879234c23',**ident(bodies['reference/PRIOR_INDEPENDENT_SOURCE_REVIEW.json'])}},
 'static_verification':{'checks':len(checks),'all_pass':True,'candidate_files':len(rows),'candidate_bytes':sum(x['bytes'] for x in rows),'complete_candidate_remote_readbacks':len(authority['full_readbacks']),'source_compilation_performed':False,'fixed_one_step_arithmetic_checks':7,'model_census_performed':False,'companion':bid},
 'limitations':{'full_new_module_native_acceptance':False,'performance_or_resource_fit_observed':False,'stack_overflow_localized':False,'exclusion_of_Q9_3':False,'actual_word_realizability_claim':False,'controller_invocations':0,'native_or_checker_invocations':0,'provider_or_artifact_acquisitions':0,'ref_actions':0}}
rid=emit('INDEPENDENT_SOURCE_REVIEW.json',review)
emit('LOCAL_REVIEW_RESULT.json',{'status':'PASS_UNCOMPILED','checks':len(checks),'review':rid,'bindings':bid,'checker':{'file':'review_source.py',**ident(Path(__file__).read_bytes())}})
print(json.dumps({'status':'PASS_UNCOMPILED','checks':len(checks),'review':rid,'bindings':bid}))
