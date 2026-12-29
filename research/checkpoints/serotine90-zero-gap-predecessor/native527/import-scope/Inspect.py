import json,re,pathlib
R=pathlib.Path('/workspace/scratch/0650993c5835')
p=json.loads((R/'.root-epsilon-native/G7Local527Plan.json').read_text())
c=json.loads(pathlib.Path(p['context_receipt']).read_text())
g={x['module']:x['imports'] for x in c['providers']}
for x in p['accepted_new_modules']:
    r=json.loads(pathlib.Path(x['receipt_path']).read_text())
    g[x['module']]=re.findall(r'^import\s+(\S+)',pathlib.Path(r['source']['path']).read_text(),re.M)
for plan_name in ['G7Local527Plan.json','G16Join526Plan.json','G15Excluded524Plan.json']:
    q=R/'.root-epsilon-native'/plan_name
    if not q.exists():
        print(json.dumps({'plan':plan_name,'missing':True}));continue
    m=json.loads(q.read_text())
    source=pathlib.Path(m['source']['path'])
    if source is None:
        print(json.dumps({'plan':plan_name,'keys':list(m)}));continue
    im=re.findall(r'^import\s+(\S+)',source.read_text(),re.M)
    seen=set();pending=[x for x in im if x!='Lean']
    while pending:
        x=pending.pop()
        if x in seen:continue
        seen.add(x);pending.extend(g.get(x,[]))
    print(json.dumps({'target':m['module'],'imports':im,'closure_count':len(seen),'Lean_still_reached':'Lean' in seen,'providers_importing_full_Lean':[x for x in seen if 'Lean' in g.get(x,[])],'unknown_leafs':sorted(seen-set(g))}))
