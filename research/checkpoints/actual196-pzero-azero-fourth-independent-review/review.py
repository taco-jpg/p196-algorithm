from pathlib import Path
import hashlib, itertools, json, re

ROOT = Path(__file__).resolve().parent
d = json.loads((ROOT / 'REVIEW_INPUTS.json').read_text())
r = json.loads((ROOT / 'RECOVERED_SUPPLIERS.json').read_text())
s, a, api, dep = d['source'], d['audit'], d['api'], d['dependencies']
checks = []
def ck(name, condition):
    checks.append({'check': name, 'pass': bool(condition)})
    assert condition, name
def pin(data):
    b = data.encode() if isinstance(data, str) else data
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()}
def matches(data, spec):
    p = pin(data)
    return all(p[k] == spec[k] for k in p)

ck('complete candidate source identity', matches(s, api['source']))
ck('complete imported audit identity', matches(a, api['audit']))
ck('one complete public endpoint', len(api['endpoints']) == 1)
ep = api['endpoints'][0]
name, short, raw = ep['fully_qualified_name'], ep['name'], ep['raw_type']
ck('entire public type literal', 'theorem '+short+raw+' := by' in s)
ck('entire imported example type literal', 'example'+raw+' := by' in a)
ck('raw public type identity', matches(raw, ep['raw_type_pin']))
ck('all ten original callers in order', ep['argument_order'] ==
   ['t','L','J7','z','r','b','c','n7','e7','history'])
ck('direct imported theorem call retains all callers',
   'exact '+name+' '+' '.join(ep['argument_order']) in a)
ck('source axiom command exact', re.findall(r'^#print axioms (.+)$',s,re.M)==[name])
ck('audit axiom command exact', re.findall(r'^#print axioms (.+)$',a,re.M)==[name])
ck('no proof holes or introduced axioms', not re.search(r'\b(sorry|admit|native_decide|axiom)\b',s))
ck('required projection namespace in both contexts',
   'open SevenColumnProjection\n' in s and 'open SevenColumnProjection\n' in a)
ck('same original history preserved as first conjunct', raw.count('PZeroActualSource t L J7 z r 0 b c n7 e7')==2)
ck('all three nongrowing rows retained', raw.count('SameNongrowingFourStep')==3)
ck('original growing history retained', raw.count('OneTenHighGrowingPrevious')==1)
ck('physical carry correlation retained',
   'carry (columnSum h H) 4 = carry (columnSum h H) (H-3)' in raw)
ck('no M223 or M225 dependency', 'TenEighteenNineElevenTwelve' not in s and 'TwoThirteenFiveSevenThirdBounds' not in s)

rows = dep['accepted_provider_closure']
by = {v['module']:v for v in rows}
ck('125 distinct accepted provider bindings', len(by)==len(rows)==125)
ck('complete declared import closure', all(n in by or n in ['Lean','Std','Init'] for v in rows for n in v['imports']))
ck('direct imports exactly bound', [x for x in re.findall(r'^import (.+)$',s,re.M) if x!='Lean']==dep['direct_imports'])
texts = {}
for gate, body in zip(r['gates'],r['sources']):
    row = by[gate['module']]
    ck('primary PASS '+gate['module'], gate['status']=='PASSED')
    ck('primary source binding '+gate['module'], matches(body,row['source']) and matches(body,dict(gate['source_pin'],git_blob=gate['source_pin']['blob'])))
    ck('primary original object binding '+gate['module'], all(row['object'][k]==gate['object_pin']['blob' if k=='git_blob' else k] for k in ['bytes','sha256','git_blob']))
    ck('all three original stages passed '+gate['module'], len(gate['stages'])==3 and all(x['status']=='passed' and x['exit_code']==0 and not x['wall_timeout'] for x in gate['stages']))
    ck('same object and original parents unchanged '+gate['module'],gate['same_object_after_replay_and_audit'] and gate['parent_objects_unchanged'])
    ck('permitted original axioms '+gate['module'], all(set(v)<={'propext','Classical.choice','Quot.sound'} for group in ['build_axioms','imported_axioms'] for v in gate[group].values()))
    texts[gate['module']] = body
for item in dep['complete_imported_interfaces']+dep['complete_predicate_definitions']:
    module=item['defining_module']
    if module not in texts:
        texts[module]=Path(item['source_pin']['path']).read_text()
    ck('defining source identity '+item['name'], matches(texts[module],item['source_pin']))
    body=item.get('raw_type',item.get('body'))
    ck('entire defining interface '+item['name'], texts[module].count(body)==1)
ck('official private identity constructor retained',
   'Lean.mkPrivateNameCore supplier (supplier ++ n.getId)' in s and
   '`P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond' in s)
ck('five full predicate bodies exact', api['complete_predicates']=={v['name']:v['body'] for v in dep['complete_predicate_definitions']})

first_cells=second_cells=growing_cells=0
for z,b,c,t in itertools.product(range(2),repeat=4):
    X=10*b+(1+3*z+2*t+9*c)//2
    assert X<=17 and X!=9
    for Y,n in itertools.product(range(19),range(2)):
        if z==(Y+n)//10 and X==(Y+1)%10+(Y+n)%10:
            first_cells+=1
            assert X>0 and Y==10*z+(X-1)//2 and z+t+b+c>=1
            for V,m in itertools.product(range(19),range(2)):
                if (V+m)//10==1 and Y==(V+1)%10+(V+m)%10:
                    second_cells+=1
                    assert V==9+(Y+1)//2 and 9+2*b<=V<=16+2*b
for b,u,h,n in itertools.product(range(2),repeat=4):
    if b>u:continue
    for V,w in itertools.product(range(9+2*b,17+2*b),range(19)):
        if h==(w+n)//10 and V==(w+u)%10+(8+b+9*u+h)%10:
            growing_cells+=1
            assert w==V-8-b+9*h and (w+u)//10==h and (V!=18 or h==1)
ck('finite new scalar review retains every permitted cell',first_cells>0 and second_cells>0 and growing_cells>0)

out={'schema':'p196-root95-m226-full-independent-source-review-v1',
 'status':'SOURCE_API_PASS_NATIVE_PENDING','reviewer':'root95','source_author':'Serotine659',
 'module':api['module'],'reviewed_commit':'62a242bb0dfab6cc4089dacccbe48ec4e08b717a',
 'source':pin(s),'audit':pin(a),'endpoints':[name],
 'raw_public_types':{name:raw},'argument_order':{name:ep['argument_order']},
 'source_axiom_commands':[name],'audit_axiom_commands':[name],
 'complete_predicate_bodies':api['complete_predicates'],'dependency_bindings':dep,
 'full_source_read':True,'full_audit_read':True,'full_raw_imported_example_exact':True,
 'source_changed_by_reviewer':False,'audit_changed':False,'native_acceptance':False,
 'checks':checks,'checks_passed':len(checks),'checks_failed':0,
 'finite_scalar_observations':{'status':'COMPUTATIONAL_REVIEW_ONLY','first_cells':first_cells,'second_cells':second_cells,'growing_cells':growing_cells},
 'findings':['The original t-7 row and all SAME three nongrowing joins are retained. Nested Nat clocks are literal, without assuming positive times.',
 'The two exact fourth coefficients follow from their original NoOverflow cells; the neutral-nine wrap at V=9 is retained.',
 'The oldest growing fourth uses the SAME actual upper carry at H-3 and forces the identical low carry at4. Both high-carry alternatives and all permitted u remain.',
 'The accepted four-row construction and generic inverse are direct suppliers. No accepted proof is rebuilt, and no complete p0 exclusion or closed descent is asserted.'],
 'operations':{'new_native_invocations':0,'accepted_provider_builds':0,'accepted_provider_replays':0},'p196_status':'UNRESOLVED'}
(ROOT/'COMBINED_REVIEW.json').write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'passed':len(checks),'failed':0,'scalar_cells':[first_cells,second_cells,growing_cells],'source':pin(s),'audit':pin(a)}))
