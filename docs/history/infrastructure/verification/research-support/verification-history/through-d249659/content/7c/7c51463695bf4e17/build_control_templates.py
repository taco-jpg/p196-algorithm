"""Derive335 control templates from frozen621 controls; no native action."""
from pathlib import Path
import ast,hashlib,json
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root106-three-three-five-native-v1')
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,('existing differs',p)
 else:p.write_bytes(b)
def edit(s,b,a,records):
 assert s.count(b)==1,('unique edit',b,s.count(b))
 records.append(dict(before=b,after=a));return s.replace(b,a,1)
old=(W/'reference/common.template.original.py').read_text();s=old;changes=[]
pairs=[
 ('Fixed621 authority: exact124 accepted providers and one full4/no-predicate target.','Fixed335 authority: exact125 qualified providers and one full5/no-predicate target.'),
 ("NAMES=('P196.Direct196Overflow.BSixTwoOneObstruction',)","NAMES=('P196.Direct196Overflow.BThreeThreeFiveObstruction',)"),
 ("RETAINED=('P196.Direct196Overflow.BThreeFourNineReturn','P196.Direct196Overflow.BTenEighteenZeroNineReturn')","RETAINED=('P196.Direct196Overflow.BSixTwoOneObstruction',)"),
 ("len(P['providers'])==124 and tuple(t['module'] for t in C['targets'])==NAMES,'fixed1/124 scope changed'","len(P['providers'])==125 and tuple(t['module'] for t in C['targets'])==NAMES,'fixed1/125 scope changed'"),
 ("==(4,0,0,4),'full4/no-predicate accounting changed'","==(5,0,0,5),'full5/no-predicate accounting changed'"),
 ("C['control_author']=='/root/lean_environment'","C['control_author']=='/root/issue_frontier'"),
 ("C['source_peer_authors']==['/root/lean_environment']","C['source_peer_authors']==['/root/issue_frontier']"),
 ("need(P['providers']==author['providers'] and NAMES==(author['target']['module'],),'literal author provider records or singleton changed')", "need({n:P['providers'][n] for n in author['accepted_providers']}==author['accepted_providers'] and len(author['accepted_providers'])==124 and NAMES==(author['target']['module'],),'literal old124 author rows or singleton changed')"),
 ("len(theorem)==t['full_theorem_assertions']==4 and len(defs)==t['definition_signatures']==t['definition_body_assertions']==0,'full4/no-predicate accounting changed'","len(theorem)==t['full_theorem_assertions']==5 and len(defs)==t['definition_signatures']==t['definition_body_assertions']==0,'full5/no-predicate accounting changed'"),
 ("len(re.findall(r'^example\\b',aud.decode(),re.M))==4 and len(re.findall(r':=\\s*rfl\\b',aud.decode()))==0,'complete four theorem examples/no-predicate audit inventory changed'","len(re.findall(r'^example\\b',aud.decode(),re.M))==5 and len(re.findall(r':=\\s*rfl\\b',aud.decode()))==0,'complete five theorem examples/no-predicate audit inventory changed'"),
 ("len(graph)==125 and roots=={'Lean','Std'},'minimal124/125 source graph changed'","len(graph)==126 and roots=={'Lean','Std'},'minimal125/126 source graph changed'"),
 ("plan['provider_count']==124 and plan['node_count']==125,'source graph plan changed'","plan['provider_count']==125 and plan['node_count']==126,'source graph plan changed'")]
for b,a in pairs:s=edit(s,b,a,changes)
assert s[s.index('\ndef check_inputs'):]==old[old.index('\ndef check_inputs'):]
inverse=s
for e in reversed(changes):assert inverse.count(e['after'])==1;inverse=inverse.replace(e['after'],e['before'],1)
assert inverse==old
put(W/'controls/common.template.py',s.encode())
put(W/'reference/common_template_edits.json',(json.dumps(dict(edits=changes,original=dig(old.encode()),selected=dig(s.encode()),inverse_exact=True,check_inputs_literal=True),indent=2)+'\n').encode())
oldrunner=(W/'reference/runner.original.py').read_text();runner=oldrunner;rchanges=[]
pairs=[
 ('Root-only621 continuation: one full4/no-predicate target, exact124 providers, unchanged four gates.','Root-only335 continuation: one full5/no-predicate target, exact125 providers, unchanged four gates.'),
 ("schema='p196.six-two-one-portable-native.v1'","schema='p196.three-three-five-portable-native.v1'"),
 ('inherited_provider_count=122,retained_native_provider_count=2,active_provider_count=124+index','inherited_provider_count=124,retained_native_provider_count=1,active_provider_count=125+index'),
 ("retained_provider_reference_root=C['provider_authority']['original_root'],","retained_provider_reference_root=str(W),inherited_retained_acceptances=C['inherited_retained_acceptances'],inherited_retained_reference_root=C['inherited_retained_reference_root'],"),
 ('full_theorem_assertions=4,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=4,successful_proof_actions=4','full_theorem_assertions=5,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=5,successful_proof_actions=4')]
for b,a in pairs:runner=edit(runner,b,a,rchanges)
def gate(x):return x[x.index('    try:\n     text=action'):x.index('    except BaseException')]
assert gate(runner)==gate(oldrunner)
inverse=runner
for e in reversed(rchanges):assert inverse.count(e['after'])==1;inverse=inverse.replace(e['after'],e['before'],1)
assert inverse==oldrunner
put(W/'controls/run_three_three_five.py',runner.encode())
put(W/'reference/runner_edits.json',(json.dumps(dict(edits=rchanges,original=dig(oldrunner.encode()),selected=dig(runner.encode()),inverse_exact=True,complete_four_gate_block=dig(gate(oldrunner).encode()),four_gate_block_literal=True),indent=2)+'\n').encode())
for p in (W/'controls').glob('*.py'):ast.parse(p.read_text())
print(json.dumps(dict(status='TEMPLATES_ONLY_PARENT_PENDING',common_edits=len(changes),runner_edits=len(rchanges),literal_four_gates=True,literal_check_inputs=True,native_actions=0)))
