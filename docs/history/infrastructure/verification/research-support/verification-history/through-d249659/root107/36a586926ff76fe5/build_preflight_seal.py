"""Adapt only singleton accounting in pure readiness/seal scripts."""
from pathlib import Path
import ast,json
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root106-three-three-five-native-v1')
def put(p,s):
 if p.exists():assert p.read_text()==s,p
 else:p.write_text(s)
s=(W/'reference/preflight.original.py').read_text();edits=[]
def e(b,a,count=1):
 global s
 assert s.count(b)==count,(b,s.count(b));edits.append(dict(before=b,after=a,count=count));s=s.replace(b,a)
e('Read-only exact124 readiness','Read-only exact125 readiness')
e('six_two_one_preflight_common','three_three_five_preflight_common')
e('run_six_two_one.py','run_three_three_five.py',2)
e("fromfile='original98/common.py',tofile='selected124/common.py'","fromfile='original621/common.py',tofile='selected335/common.py'")
e("check(c.P['providers']==author['providers'] and len(c.P['providers'])==124,'all124 selected author rows literal')","check({n:c.P['providers'][n] for n in author['accepted_providers']}==author['accepted_providers'] and len(c.P['providers'])==125,'all124 frozen rows literal plus actual621')")
e("==(125,1,4,0,0,4),'exact singleton full4/no-predicate/four endpoints'","==(126,1,5,0,0,5),'exact singleton full5/no-predicate/five endpoints'")
e("t['full_theorem_assertions']==p['full_theorem_assertions']==4","t['full_theorem_assertions']==p['full_theorem_assertions']==5")
e("stage['provider_count']==124","stage['provider_count']==125")
e("'exact124 pair copy executed no proof actions'","'exact125 pair copy executed no proof actions'")
e("schema='p196.621.exact124-preflight.v1'","schema='p196.335.exact125-preflight.v1'")
e('providers=124,graph_count=125,targets=1,full_theorems=4','providers=125,graph_count=126,targets=1,full_theorems=5')
e('axiom_endpoints=4,new_planned_actions=4','axiom_endpoints=5,new_planned_actions=4')
needle="    check(delta['config_sha256']==c.sha(W/'controls/config.json'),'selected config pin exact')"
addition="""    te=json.loads((W/'reference/common_template_edits.json').read_bytes())
    original_template=(W/'reference/common.template.original.py').read_text()
    inverse_template=template
    for row in reversed(te['edits']):
        check(inverse_template.count(row['after'])==1,'unique authority-template edit')
        inverse_template=inverse_template.replace(row['after'],row['before'],1)
    check(inverse_template==original_template and te['inverse_exact'] is True,'whole authority-template inverse')
    c.exact(original_template.encode(),te['original']);c.exact(template.encode(),te['selected'])
    check(c.C['additional_scoped_parent_count']==1 and delta['additional_actual_parent_count']==1,'only actual621 added')
"""+needle
e(needle,addition)
ast.parse(s);put(W/'preflight.py',s)
put(W/'reference/preflight_edits.json',json.dumps(edits,indent=2)+'\n')
s=(W/'reference/seal_controls.original.py').read_text();edits=[]
e('Seal prepared124/125 controls','Seal prepared125/126 controls')
e("schema='p196.621.exact124-frozen-controls.v1'","schema='p196.335.exact125-frozen-controls.v1'")
e('provider_count=124,target_count=1,graph_count=125,full_theorem_assertions=4','provider_count=125,target_count=1,graph_count=126,full_theorem_assertions=5')
e('axiom_endpoint_count=4,new_planned_proof_actions=4','axiom_endpoint_count=5,new_planned_proof_actions=4')
e("schema='p196.621.exact124-control-packet.v1'","schema='p196.335.exact125-control-packet.v1'")
e('run_six_two_one.py','run_three_three_five.py',3)
ast.parse(s);put(W/'seal_controls.py',s)
put(W/'reference/seal_edits.json',json.dumps(edits,indent=2)+'\n')
print(json.dumps(dict(status='PURE_PREFLIGHT_AND_SEAL_SCRIPTS_PREPARED',parent_status='AWAIT_ACTUAL621',native_actions=0)))
