from pathlib import Path
import ast, hashlib, json, re, shutil

ROOT=Path('/workspace/scratch/494839441414')
OUT=ROOT/'frontier_fourth_chosen_lift_review'
OUT.mkdir(parents=True,exist_ok=True)

def pin(raw):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}

def save(path,value):
    raw=(json.dumps(value,ensure_ascii=False,indent=2)+'\n').encode()
    path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(raw);return pin(raw)

checks=[]
def check(label,condition,detail=None):
    checks.append({'id':label,'pass':bool(condition),'detail':detail});assert condition,label

author=ROOT/'root_fourth_chosen_lift'
current=(author/'lift_saved_paths.py').read_text()
prior=(author/'history/before_finalization_boundary/lift_saved_paths.py').read_text()
inverse=json.loads((author/'FINALIZATION_INVERSE.json').read_text())
check('current-full-source-pin',pin(current.encode())==inverse['after'])
check('prior-full-source-pin',pin(prior.encode())==inverse['before'])
check('current-git',pin(current.encode())['git_blob']=='4a31c7ee969e1f1d35c7723843e2d3d65cad38ba')
check('prior-git',pin(prior.encode())['git_blob']=='627f8f999a90705353cf464c008737ffb5ec6067')
old,new=inverse['operation']['before'],inverse['operation']['after']
check('whole-forward-inverse',prior.count(old)==1 and prior.replace(old,new)==current)
check('whole-backward-inverse',current.count(new)==1 and current.replace(new,old)==prior)
tree=ast.parse(current);old_tree=ast.parse(prior)
check('module-parses',isinstance(tree,ast.Module))

def blocks(text,t):
    return {n.name:{'full':ast.get_source_segment(text,n),'line_start':n.lineno,'line_end':n.end_lineno,
                    'arguments':ast.dump(n.args,include_attributes=False)}
            for n in ast.walk(t) if isinstance(n,ast.FunctionDef)}

functions=blocks(current,tree);old_functions=blocks(prior,old_tree)
check('complete-function-set',set(functions)=={'pin','main','budget','norm','cut','advance','low','high','new_edge','admissible','inlet_witness'})
for name,record in functions.items():
    record['full_pin']=pin(record['full'].encode())
    check('complete-function-'+name,current.count(record['full'])==1)
    if name!='main':check('unchanged-helper-'+name,record['full']==old_functions[name]['full'])
imports=[ast.unparse(n) for n in tree.body if isinstance(n,(ast.Import,ast.ImportFrom))]
check('only-standard-local-imports',imports==['from pathlib import Path','import hashlib, json, time, os'])
check('no-runtime-dynamic-execution',not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id in {'eval','exec','compile','__import__'} for n in ast.walk(tree)))
check('sole-main-call',sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='main' for n in ast.walk(tree))==1)
check('guarded-main-entry',"if __name__=='__main__':main()" in current)
consts={}
for node in tree.body:
    if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and node.targets[0].id in {'INPUTS','LIMITS'}:
        consts[node.targets[0].id]=ast.literal_eval(node.value)
check('exact-limits',consts['LIMITS']=={'seconds':20,'states':240000,'transitions':500000,'result_bytes':67108864})
check('exact-four-input-names',list(consts['INPUTS'])==['flat','left','incoming','saved'])
check('output-not-created',(author/'execution01').exists() is False)

inputs={};input_pins={}
for name,(relative,size,digest) in consts['INPUTS'].items():
    raw=(ROOT/relative).read_bytes();p=pin(raw)
    check('input-size-'+name,p['bytes']==size)
    check('input-sha-'+name,p['sha256']==digest)
    input_pins[name]={'path':relative,**p};inputs[name]=json.loads(raw)
check('flat-exact-pin',input_pins['flat']['git_blob']=='d28845cb5f2c91f06c0fdbfc08d9fdc8d7f2c5ee')
check('third-exact-pin',input_pins['incoming']['git_blob']=='178c001ffe5daaee40e45d1480488d3a064fe692')
check('saved-exact-pin',input_pins['saved']['git_blob']=='24ce79393904532b9acbe6b5f62235ce04f7e9a9')
left=inputs['left'];saved=inputs['saved'];incoming=inputs['incoming']
check('exact-left-domain',len(left)==8 and all(len(r)==20 and all(type(x) is int and 0<=x<=18 for x in r) for r in left))
stages={r['phase']:r['states'] for r in inputs['flat']['source_stages']}
contexts={r['id']:r for r in incoming['incoming_contexts']}
preimages={r['preimage']:r for r in incoming['incoming_preimages']}
check('unique-context-ids',len(contexts)==len(incoming['incoming_contexts']))
check('unique-preimage-ids',len(preimages)==len(incoming['incoming_preimages']))
check('saved-is-complete',saved['complete'] is True)
check('saved-decision-count',len(saved['future_decisions'])==549)
selected=[d for d in saved['future_decisions'] if d['feasible'] is True]
check('exact-selected-count',len(selected)==189)
check('exact-surviving-family-count',len(saved['surviving_parameters'])==73)

selected_joins=[]
for pos,d in enumerate(selected):
    a=preimages[d['preimage']];w=d['witness'];ctx=contexts[a['context']];ci=w['incoming_context_index']
    prefix='decision-'+str(pos)+'-'
    check(prefix+'same-context',w['incoming_context']==a['context'])
    check(prefix+'candidate-retained',ci in a['candidate_indices'])
    check(prefix+'same-parameter',a['parameter']==d['parameter'])
    check(prefix+'same-old-index',a['old_index']==d['old_index'])
    check(prefix+'same-incoming-carry',a['c21']==d['c21']==ctx['c21'])
    check(prefix+'same-incoming-low',a['low21']==ctx['low21'])
    check(prefix+'complete-selected-occurrence',all(w[k]==v for k,v in ctx['triples'][ci].items()))
    early=w['path22_to65'];late=w['path65_to79']
    check(prefix+'early-phases',[r['phase'] for r in early]==list(range(22,66)))
    check(prefix+'late-phases',[r['phase'] for r in late]==list(range(65,80)))
    path=[]
    for row in early[:-1]:
        index,x,y,z=row['state'];p=stages[row['phase']][index]+[x,y,z]
        path.append({'phase':row['phase'],'prefix':p,'old_inward':row['eta']})
    i,x,y,z=early[-1]['state']
    check(prefix+'phase65-exact-join',stages[65][i]+[x,y,z]==late[0]['prefix']==w['terminal65_prefix'])
    path.extend({'phase':r['phase'],'prefix':r['prefix'],'old_inward':r['inward']} for r in late)
    check(prefix+'whole-path-phases',[r['phase'] for r in path]==list(range(22,80)))
    check(prefix+'initial-depth',len(path[0]['prefix'])==15)
    check(prefix+'terminal-prefix',path[-1]['prefix']==[8])
    check(prefix+'all-recorded-inward-bits',all(type(p['old_inward']) is int and p['old_inward'] in (0,1) for p in path[:-1]) and path[-1]['old_inward'] is None)
    check(prefix+'complete-prefix-bounds',all(all(type(x) is int and 0<=x<=18 for x in p['prefix']) for p in path))
    check(prefix+'exact-depth-crop',all(len(path[j+1]['prefix'])==len(path[j]['prefix'])-(1 if (22+j)%4==0 else 0) for j in range(57)))
    check(prefix+'same-first-triple',path[0]['prefix']==stages[22][a['old_index']]+[w['x22'],w['y22'],w['z22']])
    extras=[w['extra21_12'],w['extra21_13'],w['extra21_14']];source21=a['row21']+extras
    check(prefix+'source21-depth',len(source21)==15)
    check(prefix+'known-ports-binary',a['low21'] in (0,1) and w['eta21_15'] in (0,1))
    low14=((extras[1]+(extras[0]+a['low21'])//10)//10)
    low15=(extras[2]+low14)//10
    check(prefix+'previous-column-port-equations',w['eta21_15']==(w['z22']+low14)%2 and low15 in (0,1))
    projected=[]
    for row in path[:3]:
        q=row['prefix'];eta=row['old_inward']
        projected.append((q[-3]+(q[-2]+(q[-1]+eta)//10)//10)//10)
    check(prefix+'same-original-forced-carries',projected==d['carries'])
    selected_joins.append({'preimage':d['preimage'],'future':d['future'],'parameter':d['parameter'],
        'incoming_context':a['context'],'incoming_context_index':ci,'source21':source21,
        'stored_original_forced_carries':d['carries'],'projected_carries':projected,
        'ports':{'low14':low14,'low15':low15,'high15':w['eta21_15']},'path':path})

fragments={
 'exclusive-output':"OUT.mkdir(exist_ok=False)",
 'source-lock':"'source':pin(Path(__file__).read_bytes())",
 'bound-input-hash':"assert len(b)==size and hashlib.sha256(b).hexdigest()==digest",
 'fixed-occurrence':"all(w[k]==v for k,v in ctx['triples'][ci].items())",
 'all-initial-values':"initial=[x for x in range(19) if admissible(l15,h15,x)]",
 'old-inward-link':"if (x+eta)//10!=p['old_inward']:",
 'both-new-carry-values':"for eta in (0,1):",
 'full-new-prefix':"target=new_edge(t,p['prefix']+[x],eta)",
 'same-shorter-output':"assert target[:-1]==path[j+1]['prefix']",
 'complete-target-union':"following.setdefault(y,(x,eta))",
 'all-next-values':"fronts.append(sorted(following))",
 'only-seam-filter':"terminals=[x for x in fronts[-1] if x in (11,16)]",
 'actual-inlet-witness':"assert new_edge(21,source21+[u],eta)==path[0]['prefix']+[x]",
 'whole-low-port-check':"assert l15==norm(source21,low(21,cut(21)))[1]",
 'old-third-port-check':"assert h15==(w['z22']+l14)%2 and l15==(extras[2]+l14)//10",
 'all-57-steps':"for j in range(57):",
 'backtracking-57':"for j in range(57,0,-1):",
 'backtracking-source-phase':"'phase':21+j",
 'interrupted-no-negative':"'status':'INTERRUPTED_NO_UNFINISHED_NEGATIVE_CLAIMS'",
 'finalization-no-adoption':"'status':'FINALIZATION_FAILED_UNADOPTED_CANDIDATE'",
 'output-byte-limit':"assert len(b)<=LIMITS['result_bytes']",
 'candidate-exclusive-write':"(OUT/'CANDIDATE_RESULT.json').open('xb')",
 'file-flush-fsync':"f.write(b);f.flush();os.fsync(f.fileno())",
 'post-write-budget':"os.fsync(f.fileno())\n  budget()",
 'atomic-promotion':"os.replace(OUT/'CANDIDATE_RESULT.json',OUT/'RESULT_DATA.json')",
 'explicit-root-scope':"Failed chosen trajectories remain unresolved at original decision/root level.",
 'explicit-width16':"Width>=16 necessary-condition application.",
 'no-old-query-claim':"'old_queries_replayed':0",
 'no-root-exclusion-claim':"'original_root_exclusions_claimed':0"}
for label,fragment in fragments.items():check('source-'+label,fragment in current,fragment)
check('structural-max-state-cap',189*58*19<=consts['LIMITS']['states'],{'maximum':189*58*19})
check('structural-max-transition-cap',189*57*19*2<=consts['LIMITS']['transitions'],{'maximum':189*57*19*2})

manual=[
 {'topic':'physical formulas','verdict':'PASS','evidence':'norm is the original base10 left-to-right normalization. high reverses the omitted source order. The odd/even expression equals clock0/clock1 in Spec; the delayed high digit and consumed moving head match partialRaw/partialEdgeB.'},
 {'topic':'complete lift edge','verdict':'PASS','evidence':'Both eta bits are tested. An edge is rejected only when (x+eta)/10 differs from the fixed old inward. For a retained branch, the full new source/target bounds, high exit, and moving consumed head are checked; a mismatch aborts without a negative claim.'},
 {'topic':'incoming image','verdict':'PASS','evidence':'The exact saved source21 extras determine l15 and h15. The image visits every allowed output0..18, with one canonical common coefficient/carry witness for each. The full phase21 longer edge is checked. No incoming triples are regenerated.'},
 {'topic':'state sufficiency','verdict':'PASS','evidence':'For a fixed saved trajectory and phase, only the extra coefficient remains variable. The following set retains every target value from both carries. One parent per target suffices for a positive witness because later transitions depend only on that target and the fixed next saved row/inward.'},
 {'topic':'actual forced history','verdict':'PASS','evidence':'The old depth15 inward bits differ from the original depth12 c22/c23/c24. Their three-column carry projections were checked against the stored forced bits for all189 selected occurrences; no independent carry was substituted.'},
 {'topic':'terminal scope','verdict':'PASS','evidence':'Phase79 old prefix is[8]. The added coordinate is filtered only to11/16, using the reviewed same-row Terminal79Second necessity. No outgoing79 edge or complete-cap construction is claimed.'},
 {'topic':'failure safety','verdict':'PASS','evidence':'Only fully completed chosen trajectories enter results. Interrupted active work has no negative result. Final size/write/deadline errors retain completed work plus an unadopted candidate; the prior finalization gap is preserved in the exact inverse.'},
 {'topic':'resource qualification','verdict':'PASS_WITH_EXPLICIT_SCOPE','evidence':'The20s limit is an observed cooperative deadline, checked per phase and after final fsync before promotion. This source contains no independent OS watchdog or RSS cap, and none is claimed. State/transition counts also have smaller structural maxima.'},
 {'topic':'immutable input reliance','verdict':'PASS','evidence':'The four complete input byte strings are authenticated by exact size/SHA before parsing. Existing source/data peers retain their original qualifications. Their trajectory equations are not replayed by this review.'}]

api_links={
 'primitive_spec':pin((ROOT/'frontier_terminal65_source_review/reference/Spec.lean.txt').read_bytes()),
 'partial_checker':pin((ROOT/'frontier_terminal65_source_review/reference/ExceptionalPrefix.lean.txt').read_bytes()),
 'incoming_image':pin((ROOT/'frontier_clock_zero_incoming_column/source/ClockZeroIncomingColumnImage.lean.txt').read_bytes()),
 'incoming_actual':pin((ROOT/'frontier_clock_zero_incoming_column/source/ClockZeroIncomingColumnActual.lean.txt').read_bytes()),
 'persistent_bridge':pin((ROOT/'root_fourth_chosen_lift/source/PersistentOneLift.lean.txt').read_bytes()),
 'persistent_bridge_peer':'9704252766cf491b75a4d05c7aabcd126213826a',
 'incoming_image_peer':'64e18897f60cb62048ddef3c0c9d952b5c5054c5',
 'saved_input_peer':'73b7c560e0b4bba33af25edd3dcba2871cd323cb'}

copies=[
 ('root_fourth_chosen_lift/lift_saved_paths.py','subject/lift_saved_paths.py'),
 ('root_fourth_chosen_lift/history/before_finalization_boundary/lift_saved_paths.py','history/before_finalization_boundary/lift_saved_paths.py'),
 ('root_fourth_chosen_lift/FINALIZATION_INVERSE.json','history/FINALIZATION_INVERSE.json'),
 ('frontier_clock_zero_incoming_column/source/ClockZeroIncomingColumnImage.lean.txt','reference/ClockZeroIncomingColumnImage.lean.txt'),
 ('frontier_clock_zero_incoming_column/source/ClockZeroIncomingColumnActual.lean.txt','reference/ClockZeroIncomingColumnActual.lean.txt'),
 ('frontier_clock_zero_incoming_column/COMPLETE_API.json','reference/INCOMING_COMPLETE_API.json'),
 ('frontier_persistent_one_lift_review/COMPLETE_API.json','reference/LIFT_COMPLETE_API.json'),
 ('frontier_persistent_one_lift_review/REVIEW.json','prior/PERSISTENT_BRIDGE_REVIEW.json'),
 ('semantic_stronger79_data_review/REVIEW.json','prior/SAVED79_DATA_REVIEW.json')]
for relative,target in copies:
    src=ROOT/relative
    if not src.exists() and relative.endswith('/COMPLETE_API.json'):
        raise AssertionError('missing exact API path '+relative)
    dst=OUT/target;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dst)
join_pin=save(OUT/'SAVED_OCCURRENCE_COMPARISON.json',{'schema':'p196-chosen-fourth-lift-saved-occurrence-comparison-v1',
 'inputs':input_pins,'selected':selected_joins,'count':len(selected_joins),'transition_evaluations':0,'query_calls':0})
body_pin=save(OUT/'COMPLETE_FUNCTIONS.json',{'schema':'p196-chosen-fourth-lift-complete-function-review-v1',
 'subject':pin(current.encode()),'functions':functions,'old_functions':old_functions,'api_links':api_links,
 'checks':checks,'check_count':len(checks),'manual':manual,'all_pass':all(c['pass'] for c in checks)})
report={'schema':'p196-chosen-fourth-lift-independent-source-control-review-v1',
 'status':'PASS_SOURCE_MATH_CONTROL_ONLY_QUERY_NOT_INVOKED','subject':pin(current.encode()),
 'inverse':pin((author/'FINALIZATION_INVERSE.json').read_bytes()),'complete_functions':body_pin,
 'saved_occurrence_comparison':join_pin,'inputs':input_pins,'api_links':api_links,
 'check_count':len(checks),'complete_functions_count':len(functions),'unchanged_helpers':10,
 'selected_decisions':189,'current_roots':73,'scope':'Chosen saved paths only; width≥16 application. No original-root exclusion follows from a failed chosen lift.',
 'resolved_findings':['Finalization now preserves failed candidates/completed work.','An observed post-fsync deadline check precedes RESULT promotion.'],
 'limits':consts['LIMITS'],'manual':manual,'query_invocations':0,'model_invocations':0,'Lean_invocations':0,
 'output_directory_created':False}
report_pin=save(OUT/'REVIEW.json',report)
entries=[]
for path in sorted(OUT.rglob('*')):
    if path.is_file() and path.name not in ['INDEX.json','HANDOFF.json','PUBLICATION.json','UPLOAD_BUNDLE.json']:
        entries.append({'path':str(path.relative_to(OUT)),**pin(path.read_bytes())})
index_pin=save(OUT/'INDEX.json',{'schema':'p196-chosen-fourth-lift-review-index-v1','files':entries,'review':report_pin,
 'subject_status':'NOT_INVOKED','review_execution':'STATIC_PYTHON_METADATA_ONLY'})
handoff_pin=save(OUT/'HANDOFF.json',{'schema':'p196-chosen-fourth-lift-review-handoff-v1','status':report['status'],
 'review':report_pin,'index':index_pin,'complete_functions':body_pin,'saved_occurrence_comparison':join_pin,
 'subject':report['subject'],'files':len(entries),'check_count':len(checks),'query_invocations':0,
 'qualification':report['scope']})
print(json.dumps({'review':report_pin,'index':index_pin,'handoff':handoff_pin,'functions':body_pin,
 'joins':join_pin,'check_count':len(checks),'files':len(entries)}))
