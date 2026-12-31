"""Prepare D9 source/control adapters only; no compiler or checker is invoked."""
from pathlib import Path
import hashlib,json
S=Path(__file__).resolve().parent
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b
 else:p.write_bytes(b)
def edits(body,changes):
 old=body
 for e in changes:
  assert body.count(e['before'])==1,(e['label'],body.count(e['before']))
  body=body.replace(e['before'],e['after'],1)
 inverse=body
 for e in reversed(changes):
  assert inverse.count(e['after'])==1,e['label']
  inverse=inverse.replace(e['after'],e['before'],1)
 assert inverse==old
 return body
original=(S/'reference/common.template.py').read_text()
changes=[]
def add(label,before,after):changes.append(dict(label=label,before=before,after=after))
add('description','Fixed boundary authority: exact127 accepted providers, two targets, full7/three predicates.','Fixed D9 authority: exact138 accepted providers, two targets, full4/two predicates.')
add('new target names',"NAMES=('P196.Direct196Overflow.BSixFourteenFifteenBoundary','P196.Direct196Overflow.BThirteenNineElevenBoundary')","NAMES=('P196.Direct196Overflow.BSixFourteenFifteenFourthSelected','P196.Direct196Overflow.BThirteenNineElevenFourthSelected')")
add('three actual parent names',"RETAINED=('P196.Direct196Overflow.BSixFourteenFifteenReturn','P196.Direct196Overflow.BThirteenNineElevenReturn')","RETAINED=('P196.Direct196Overflow.BSixFourteenFifteenFourth','P196.Direct196Overflow.BSixFourteenFifteenBoundary','P196.Direct196Overflow.BThirteenNineElevenBoundary')")
add('active provider count',"len(P['providers'])==127 and tuple(t['module'] for t in C['targets'])==NAMES,'fixed2/127 scope changed'","len(P['providers'])==138 and tuple(t['module'] for t in C['targets'])==NAMES,'fixed2/138 scope changed'")
add('full type counts',"==(7,3,3,10),'full7/three-predicate accounting changed'","==(4,2,2,6),'full4/two-predicate accounting changed'")
add('control authorship',"C['control_author']=='/root/lean_environment/retained169_scope_check'","C['control_author']=='/root/issue_frontier'")
add('dict target schema',"tuple(t['module'] for t in author['targets'])==NAMES","tuple(author['targets'])==NAMES")
add('frozen provider count',"len(author['accepted_providers'])==125,'literal125 frozen provider records changed'","len(author['accepted_providers'])==135,'literal135 frozen provider records changed'")
add('additive parent count',"'only two additive actual parents'","'only three additive actual parents'")
add('dict context order',"author['contexts'][1]['topological_order']","author['contexts'][NAMES[1]]['topological_order']")
add('provider topological count',"len(expected_order)==127","len(expected_order)==138")
add('dict target lookup',"a=author['targets'][index]","a=author['targets'][t['module']]")
add('per target counts',"full,predicates=((5,2) if index==0 else (2,1))","full,predicates=(2,1)")
add('source target theorem count key',"a['public_theorems']","a['full_theorem_assertions']")
add('source target predicate count key',"a['predicates']","a['definition_signatures']")
add('graph count',"len(graph)==129","len(graph)==140")
add('dict context iteration',"for index,context in enumerate(author['contexts']):","for index,name in enumerate(NAMES):\n        context=author['contexts'][name]")
add('component graph schema',"context['root']==NAMES[index] and reachable==ordered==set(order) and len(order)==context['p196_nodes']==(101 if index==0 else 129),'exact101/129 component source closure changed'","name==NAMES[index] and reachable==ordered==set(order) and len(order)==context['p196_node_count']==(134 if index==0 else 140),'exact134/140 component source closure changed'")
add('combined graph label',"'combined127/129 closure or standard roots changed'","'combined138/140 closure or standard roots changed'")
add('selected graph plan count',"plan['provider_count']==127 and plan['node_count']==129","plan['provider_count']==138 and plan['node_count']==140")
selected=edits(original,changes)
assert selected[selected.index('\ndef check_inputs'):]==original[original.index('\ndef check_inputs'):]
put(S/'controls/common.template.py',selected.encode())
runner=(S/'reference/run_boundary.py').read_text()
rchanges=[dict(label='description',before='Root-only boundary pair: full7/three predicates over exact127 providers; unchanged four gates.',after='Root-only D9 pair: full4/two predicates over exact138 providers; unchanged four gates.'),
 dict(label='receipt schema',before="schema='p196.six-fourteen-thirteen-nine-boundary-portable-native.v1'",after="schema='p196.six-fourteen-thirteen-nine-fourth-selected-native.v1'"),
 dict(label='provider accounting',before='inherited_provider_count=125,retained_native_provider_count=2,active_provider_count=127+index',after='inherited_provider_count=135,retained_native_provider_count=3,active_provider_count=138+index'),
 dict(label='completion audit scope',before='full_theorem_assertions=7,definition_signatures=3,definition_body_assertions=3,axiom_endpoint_count=10,successful_proof_actions=8',after='full_theorem_assertions=4,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=6,successful_proof_actions=8')]
rselected=edits(runner,rchanges)
block=lambda x:x[x.index('    try:\n     text=action'):x.index('    except BaseException')].encode()
assert block(rselected)==block(runner)
put(S/'controls/run_fourth_selected.py',rselected.encode())
put(S/'controls/reference_gate_utility.py',(S/'reference/reference_gate_utility.py').read_bytes())
put(S/'adapter_derivation.json',(json.dumps(dict(schema='p196.root105.d9-adapter-derivation.v1',status='SOURCE_ONLY_PREPARATION_NO_NATIVE',common_changes=changes,runner_changes=rchanges,original_common=dig(original.encode()),selected_common=dig(selected.encode()),original_runner=dig(runner.encode()),selected_runner=dig(rselected.encode()),complete_four_gate_block=dig(block(runner)),four_gate_block_literal=True,check_inputs_suffix_literal=True,native_actions=0,provider_rebuilds=0,provider_replays=0),indent=2)+'\n').encode())
print(json.dumps(dict(common_edits=len(changes),runner_edits=len(rchanges),four_gate_block=dig(block(runner)),native_actions=0)))
