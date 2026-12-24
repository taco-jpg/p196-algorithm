import json,hashlib
from pathlib import Path
p=Path('/workspace/scratch/4363bdac4ce9/route_fifth_increment/inputs/cdcl-model.json')
b=p.read_bytes()
pin='f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58'
assert hashlib.sha256(b).hexdigest()==pin
m=json.loads(b)
out={'status':'READ_ONLY_EXISTING_RELATION_INCIDENCE','model_sha256':pin,
     'constraint_count':len(m['cons']),'original_count':16800,'necessary_pair_count':240,
     'solver_calls':0,'propagation_calls':0,'finite_transition_enumerations':0,'laps':[]}
for t in [49,129,209]:
    ids=m['X'][t][:3]
    idsset=set(ids)
    hits=[]
    joint=[]
    for ci,(ri,args,phase,label) in enumerate(m['cons']):
        shared=sorted(idsset.intersection(args))
        if shared:
            hits.append({'index':ci,'relation':m['rels'][ri]['name'],'label':label,
                         'original':ci<16800,'ids':shared,'arguments':args})
            if len(shared)>1:joint.append(hits[-1])
    blockers=[i for i,pref in enumerate(m['blockers']) if any(v in idsset for v,x in pref)]
    def vals(v):
        d=m['dom'][v]
        return d if isinstance(d,list) else [x for x in range(19) if d&(1<<x)]
    out['laps'].append({'phase':t,'ids':ids,'domains':[vals(v) for v in ids],
        'touching_constraints':hits,'constraints_touching_multiple_prefix_ids':joint,
        'blockers_touching_any_prefix_id':blockers})
out['outer_third53']=[{'phase':t,'id':m['X'][t][2],'domain':m['dom'][m['X'][t][2]]}
                     for t in [53,133,213]]
out['scope']='Direct table/blocker incidence only. Absence of a direct joint table does not establish satisfiability or exclude an implication of the full constraint network. No learned-clause database was inspected.'
print(json.dumps(out,sort_keys=True))
