#!/usr/bin/env python3
"""Reproducible pure source/API/identity audit; no proof engine or object read."""
from pathlib import Path
import hashlib,json,re
W=Path(__file__).resolve().parent
from build_packet import pin,load,decl,normalize_pin,source_path,NS,MODULE,PUBLIC,DEFINITION

checks=[]
def check(name,ok,evidence=None):
    checks.append({'name':name,'pass':bool(ok),'evidence':evidence})
    if not ok: raise AssertionError(name)
def dump(path,obj): (W/path).write_text(json.dumps(obj,indent=2,ensure_ascii=False)+'\n')
def imports(s): return re.findall(r'^import\s+(\S+)',s,re.M)
def declarations(s): return re.findall(r'^(private )?(theorem|def) (\w+)\b',s,re.M)
def exact_decl(s,name):
    m=re.search(r'^(?:private )?(?:theorem|def|abbrev) '+re.escape(name)+r'\b',s,re.M)
    check('declaration exists '+name,m is not None)
    n=re.search(r'^(?:private )?(?:theorem|def|abbrev|inductive|macro|namespace|end) |^#print',s[m.end():],re.M)
    return s[m.start():m.end()+n.start() if n else len(s)].rstrip()+'\n'

plan=load(W/'dependency_plan.json');base=load(W/'references/old124.plan.json')
providers=plan['providers'];target=plan['target'];s=(W/target['source_path']).read_text();a=(W/target['audit_path']).read_text()
check('target source pin',pin(W/target['source_path'])==target['source'])
check('target audit pin',pin(W/target['audit_path'])==target['audit'])
check('three public theorems one definition',[(k,n) for p,k,n in declarations(s) if not p]==[('def',DEFINITION)]+[('theorem',n) for n in PUBLIC])
check('public entry guard scope',all('room' not in decl(s,n).split(':=',1)[0] and 'clock' not in decl(s,n).split(':=',1)[0] for n in PUBLIC))
check('fixed sole candidate imports',imports(s)==['Lean','P196.Direct196Overflow.BTenEighteenZeroNineReturn','P196.Actual196BandP1TerminalHistories'])
check('full audit sole import',imports(a)==[MODULE])
check('source status explicit','SOURCE_ONLY_UNCOMPILED' in s and plan['status']=='SOURCE_ONLY_UNCOMPILED')
check('no native execution claimed',all(plan[k]==0 for k in ['native_actions','accepted_dependency_rebuilds','accepted_dependency_replays','object_acquisitions','restoration_actions','original_transition_queries']))
check('no admissions',not re.search(r'\b(?:sorry|admit|axiom|unsafe)\b',re.sub(r'/\-![\s\S]*?\-/|--[^\n]*','',s)))
check('no unavailable by_contra','by_contra' not in s)
check('no native_decide/external oracle','native_decide' not in s and '#eval' not in s)
check('options literal',all(x in s and x in a for x in ['set_option autoImplicit false','set_option Elab.async false','set_option maxHeartbeats 1000000']))
contracts=load(W/'public_contracts.json')
for c in contracts['theorems']:
    name=c['name'].split('.')[-1]
    check('whole public body '+name,c['complete_declaration']==decl(s,name))
    check('full audit type '+name,c['header'].replace('theorem '+name,'example',1) in a)
    check('source axiom print '+name,'#print axioms '+c['name'] in s)
    check('audit axiom print '+name,'#print axioms '+c['name'] in a)
inv=load(W/'definition_inverse.json')
check('entire predicate rfl inverse',inv['literal_equal'] and inv['source_rhs']==inv['audit_rhs'])
check('definition complete source body',contracts['definitions'][0]['complete_declaration']==decl(s,DEFINITION))
check('typed predicate signature','#check ('+DEFINITION+' : Nat → Nat → (Nat → Nat) → Prop)' in a)
check('predicate prints','\n#print axioms '+NS+'.'+DEFINITION in s and '\n#print axioms '+NS+'.'+DEFINITION in a)
check('old124 whole original rows',all(providers[m]==r for m,r in base['providers'].items()) and len(base['providers'])==124)
texts={}
for m,r in providers.items():
    path=source_path(m,r); actual=pin(path)
    check('actual source identity '+m,actual==normalize_pin(r['source']),{'path':str(path),'actual':actual})
    texts[m]=path.read_text()
    check('actual imports '+m,imports(texts[m])==r['imports'],r['imports'])
    check('exact source/object record shape '+m,all(normalize_pin(r[k])[x] is not None for k in ['source','object'] for x in ['bytes','sha256','git_blob']))
graph={};order=[];standard=set()
def visit(m):
    if m in graph:return
    if m in ['Lean','Std']:standard.add(m);return
    graph[m]=imports(s) if m==MODULE else imports(texts[m])
    for dep in graph[m]:visit(dep)
    order.append(m)
visit(MODULE)
check('minimal graph from whole actual sources',graph==plan['graph'] and order==plan['topological_order'])
check('exact140 providers141 nodes',len(providers)==140 and len(graph)==141 and set(graph)-{MODULE}==set(providers))
check('two standard roots',sorted(standard)==['Lean','Std']==plan['standard_runtime_roots'])

ten='P196.Direct196Overflow.BTenEighteenZeroNineReturn'
terminal='P196.Actual196BandP1TerminalHistories'
used={}
aliases={'accepted1060Ten':(ten,'Direct196Overflow.BTenEighteenZeroNineReturn'),
         'accepted1060Terminal':(terminal,'Actual196BandP1TerminalHistories')}
for macro,(module,space) in aliases.items():
    check('official private module '+macro,'let supplier := `'+module in s)
    check('official private namespace '+macro,'let space := `'+space in s)
    names=sorted(set(re.findall(re.escape(macro)+r'\[([a-zA-Z_0-9]+)\]',s)))
    for name in names:
        body=exact_decl(texts[module],name)
        check('actual accepted private alias '+name,body.startswith('private '))
        check('no helper proof copy '+name,body not in s)
        used[module+'.'+name]={'module':module,'name':name,'private':True,
            'source':normalize_pin(providers[module]['source']),'complete_declaration':body,'new_credit':0}
check('eight direct accepted helper aliases',len(used)==8)
public={
 'P196.Actual196FourteenSourceNineReturnSlice01':['prefix_four','image_four','overflow_uncons','growing_four_frame'],
 'P196.Actual196FourteenSourceNineReturnSlice02':['actual_width_five_three'],
 'P196.Actual196FourteenSourceNineReturnSlice05':['growing_prefix_frame'],
 'P196.Actual196FourteenSourceEighteenZeroReturnStructure':['actual_nongrowing_four_relation'],
 'P196.Actual196BSecondNongrowingRootOneGrowingRestriction':['growing_source_balance','growing_output_bounds'],
 terminal:['actual_two_eleven_four_nongrowing_predecessor','actual_one_five_fourteen_large_impossible'],
 'P196.Foundations.LychrelDigitSums':['Admissible','canonical_admissible','carry_bounded']}
for module,names in public.items():
    for name in names:
        body=exact_decl(texts[module],name)
        check('public existing API '+name,not body.startswith('private '))
        used[module+'.'+name]={'module':module,'name':name,'private':False,
            'source':normalize_pin(providers[module]['source']),'complete_declaration':body,'new_credit':0}
dump('used_api_declarations.json',used)

cfg=load(W/'references/CP162Original.config.json')
cfgrows={r['module']:r for r in cfg['parents']}
for label,mod in [('Terminal',terminal),('Survivor','P196.Actual196BandP1SurvivorIncoming')]:
    result=load(W/('references/CP162'+label+'.result.json'))
    original_plan=load(W/('references/CP162'+label+'.plan.json'))
    row=providers[mod]
    check(label+' actual original status',result['status']=='PASSED' and result['same_object_unchanged'] and result['input_files_unchanged'])
    check(label+' original result source',normalize_pin(result['target']['source'])==normalize_pin(row['source']))
    check(label+' original result object metadata',normalize_pin(result['object'])==normalize_pin(row['object']))
    check(label+' original config pin',normalize_pin(result['configuration'])==pin(W/'references/CP162Original.config.json'))
    check(label+' original plan pin',normalize_pin(result['plan'])==pin(W/('references/CP162'+label+'.plan.json')))
    check(label+' original exact three actions',[x['name'] for x in result['stages']]==['strict-build','official-replay','imported-audit'])
    check(label+' no fourth gate promotion',result['proof_invocations']==3)
    for stage in result['stages']:
        prefix='references/CP162'+label+'.'+stage['name']
        check(label+' exact receipt '+stage['name'],load(W/(prefix+'.json'))==stage)
        check(label+' exact log '+stage['name'],pin(W/(prefix+'.log'))==normalize_pin(stage['log_pin']))
        check(label+' original action success '+stage['name'],stage['exit_code']==0 and not stage['wall_timeout'] and stage['status']=='passed')
        check(label+' original limit retained '+stage['name'],stage['limits']=={'address_space_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1210,'threads':1})
    check(label+' all printed axioms standard',all(set(v).issubset({'propext','Classical.choice','Quot.sound'}) for group in ['build_axioms','imported_axioms'] for v in result[group].values()))
    check(label+' imported endpoints same',result['build_axioms']==result['imported_axioms'])
    check(label+' original preserved metadata',not result['terminal_identity_errors'] and result['provider_compilations']==0 and result['provider_replays']==0)

terminal_inputs=load(W/'references/CP162Terminal.plan.json')['input_files']
for m,r in providers.items():
    if m in base['providers']:continue
    if m in cfgrows:
        original=cfgrows[m]
        check('additional original CP162 source tuple '+m,normalize_pin(original['source'])==normalize_pin(r['source']))
        check('additional original CP162 object tuple '+m,normalize_pin(original['object'])==normalize_pin(r['object']))
        check('additional original CP162 imports '+m,original['imports']==r['imports'])
    if m!=terminal:
        suffix=m.replace('.','/')
        src=next(p for name,p in terminal_inputs.items() if name.endswith('/sources/'+suffix+'.lean'))
        obj=next(p for name,p in terminal_inputs.items() if name.endswith('/lib/'+suffix+'.olean'))
        check('terminal existing source input '+m,normalize_pin(src)==normalize_pin(r['source']))
        check('terminal existing object input metadata '+m,normalize_pin(obj)==normalize_pin(r['object']))

main=decl(s,PUBLIC[0]);pred=contracts['definitions'][0]['expanded_body']
check('initial two SAME row selections only',main.count('actual_nongrowing_four_relation ')==2)
check('third SAME row uses old complete public supplier once',main.count('Actual196BandP1TerminalHistories.actual_two_eleven_four_nongrowing_predecessor')==1)
check('old large-fourteen exclusion directly once',main.count('Actual196BandP1TerminalHistories.actual_one_five_fourteen_large_impossible')==1)
check('no head-only reselected previous_columns','previous_columns' not in s)
check('raw neutral branches both retained','wordPrefix q 4=[1,5,9,15+c]' in s and 'wordPrefix q 4=[1,5,14,14+c]' in s)
check('guard-free public false exact head12','(head : wordPrefix (columnSum d n) 4=[10,6,0,12]) : False' in decl(s,PUBLIC[1]))
check('live c0 predicate retained','wordPrefix (columnSum u U) 4=[1,5,9,15]' in pred)
check('current width and clock derived','9≤n ∧ 6≤t ∧' in pred and 'three_prior_clock t clockU' in main)
for d,w,age,to,dest,lo,hi in [('r','R',1,'n','d n',[0,0,0,0],[0,0,0,1]),
                              ('s','S',2,'R','r R',[0,1,1,1],[1,1,1,0]),
                              ('u','U',3,'S','s S',[0,0,0,1],[0,1,1,0])]:
    q=f'(columnSum {d} {w})'
    check('own actual row '+d,f'Canonical (orbit 196 (t-{age})) {d} {w}' in pred)
    check('own admissibility '+d,f'Admissible {w} {q}' in pred)
    check('own next width '+d,f'nextWidth {q} {w}={to}' in pred)
    check('complete finite map '+d,f'(∀ i,i<{to} → nextColumns {q} {w} i=columnSum {dest} i)' in pred)
    check('nongrowth source mode '+d,f'carry {q} {w}=0' in pred)
    for i,(l,h) in enumerate(zip(lo,hi),1):
        check(f'physical low {d}{i}',f'carry {q} {i}={l}' in pred)
        check(f'physical far {d}{i}',f'carry {q} ({w}-{i})={h}' in pred)
        check(f'complete cut {d}{i}',f'actualState {w} {q} {i}=⟨0,{l},{h},-1,true⟩' in pred)
check('complete NoOverflow relations',pred.count('NoOverflow ')==3)
check('Nat clock normalization explicit',main.count('simpa only [Nat.sub_sub,Nat.reduceAdd]')==2)
check('width7 same-current parity','ad.2.2.2.2 3' in main)
check('width8 same-r physical-port collision','show R-4=4 by omega,rlo4' in main)
scalar=load(W/'scalar_evidence.json')
check('local evidence explicitly diagnostic',scalar['status']=='DIAGNOSTIC_ONLY_NOT_A_PROOF_OR_ACTUAL_OCCURRENCE')
check('recorded scalar checks11/0',scalar['check_count']==11 and scalar['failed']==0 and all(x['pass'] for x in scalar['checks']))
check('no orbit/query/certificate recomputation',all(scalar[k]==0 for k in ['orbit_evaluations','original_transition_query_api_calls','FwdW3_recomputations','Lean_or_checker_calls']))
check('not equating local consistency with actual occurrence','No canonical reflection or actual orbit occurrence is inferred.' in scalar['retention'])
dedup=[]
for m,text in texts.items():
    for line in text.splitlines():
        if re.search(r'(?:ten_six_zero|five_three_zero|one_five_nine_sixteen|two_eleven_nine_ten|two_eleven_nine_twelve)',line):
            dedup.append({'module':m,'line':line})
dump('references/bounded_provider_name_search.json',{'source_count':len(texts),'patterns':['ten_six_zero','five_three_zero','one_five_nine_sixteen','two_eleven_nine_ten','two_eleven_nine_twelve'],'hits':dedup,'scope':'Only the140 actually selected source bodies; no exhaustive repository absence claim.'})
dump('author_checks.json',{'status':'PASS_SOURCE_ONLY_AUTHOR_CHECKS_PENDING_INDEPENDENT_PEER_AND_NATIVE','check_count':len(checks),'passed':sum(c['pass'] for c in checks),'failed':sum(not c['pass'] for c in checks),'checks':checks,'native_calls':0,'accepted_proof_replays':0,'object_reads':0,'new_theorems_kernel_verified':False})
print(json.dumps({'checks':len(checks),'failed':sum(not c['pass'] for c in checks),'api_declarations':len(used),'status':'SOURCE_ONLY'}))
