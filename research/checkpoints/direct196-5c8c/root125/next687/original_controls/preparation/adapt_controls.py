#!/usr/bin/env python3
"""Scope/identity adaptation preserving literal native action and input-check bodies."""
from pathlib import Path
import difflib,hashlib,json,re
B=Path(__file__).resolve().parent;BASE=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc')
O=BASE/'root121-independent-three-native-v2';W=BASE/'root124-next687-four-native-v1'
C=json.loads((W/'controls/config.json').read_bytes());R=Path(C['ram_stage'])
def pin(p):
 b=p.read_bytes();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def put(rel,s):
 p=W/rel;p.parent.mkdir(parents=True,exist_ok=True);b=s.encode() if isinstance(s,str) else s
 if p.exists():assert p.read_bytes()==b,('existing unsealed body differs',rel)
 else:p.write_bytes(b)
def dump(rel,x):put(rel,json.dumps(x,indent=2,ensure_ascii=False)+'\n')
assert not (W/'controls/manifest.json').exists() and not (W/'stage/attempts').exists()
for n in ['provider_authority.py','scope_authority.py','source_peer.py']:put('controls/'+n,(B/n).read_bytes())
old=(O/'controls/common.py').read_text();s=old
s=s.replace('Two independently reviewed normalization retries over the exact124 accepted providers.','Four reviewed687 histories over the exact131 accepted supplier union.')
s=re.sub(r'^NAMES=.*$',lambda m:'NAMES='+repr(tuple(t['module'] for t in C['targets'])),s,flags=re.M)
s=re.sub(r'^RETAINED=.*$',lambda m:'RETAINED='+repr(tuple(C['retained_acceptances'])),s,flags=re.M)
s=s.replace('e1256789389e36c4eb00971e24afbfac528e1cbbca5a552dbf61479eb27cfa52',pin(W/'controls/config.json')['sha256'])
s=s.replace("len(P['providers'])==128","len(P['providers'])==131").replace('fixed two/124 scope changed','fixed four/131 scope changed')
assert s[s.index('def check_inputs('):]==old[old.index('def check_inputs('):];put('controls/common.py',s)
old=(O/'controls/run_pair.py').read_text();s=old
s=s.replace('Root-authorized two-target normalization retries: full5/zero predicates, exact124 accepted providers, unchanged four gates.','Four reviewed687 targets, exact131 accepted suppliers, four full theorems and four predicates, unchanged four gates.')
s=s.replace('p196.two-normalization-retries-native.v1','p196.next687.serial-four-native.v1').replace('retained_native_provider_count=3,active_provider_count=128+index','retained_native_provider_count=6,active_provider_count=131+index').replace('for index in range(3):','for index in range(4):')
s=s.replace('full_theorem_assertions=7,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=8,successful_proof_actions=12','full_theorem_assertions=4,definition_signatures=4,definition_body_assertions=4,axiom_endpoint_count=8,successful_proof_actions=16')
block=lambda x:x[x.index("     text=action('strict-build'"):x.index('    except BaseException')]
assert block(s)==block(old);put('controls/run_pair.py',s)
s=(O/'controls/ram_guard.py').read_text().replace('/dev/shm/p196-root121-independent-three-5c8c105226cc-v2',str(R)).replace('three-target RAM','four-target RAM');put('controls/ram_guard.py',s)
s=(O/'prepare_ram.py').read_text().replace("p=P['providers'][n][kind];q=H/rel(n,kind)","p=P['providers'][n][kind];extras=C['local_recovery']['accepted_extra_'+('source' if kind=='source' else 'object')+'_paths'];q=Path(extras[n]) if n in extras else H/rel(n,kind)")
s=s.replace("==128 and len(list((R/'sources').rglob('*.lean')))==131","==131 and len(list((R/'sources').rglob('*.lean')))==135").replace('EXACT128_PAIRS_PLUS_THREE_UNCOMPILED_SOURCES','EXACT131_PAIRS_PLUS_FOUR_UNCOMPILED_SOURCES').replace('existing_provider_count=128,new_target_count=3,source_count=131,object_count=128','existing_provider_count=131,new_target_count=4,source_count=135,object_count=131').replace('p196.two-independent.exact-ram-restoration.v1','p196.next687.exact-ram-restoration.v1');put('prepare_ram.py',s)
s=(O/'preflight.py').read_text().replace('EXACT128_PAIRS_PLUS_THREE_UNCOMPILED_SOURCES','EXACT131_PAIRS_PLUS_FOUR_UNCOMPILED_SOURCES').replace("restoration['source_count']==131 and restoration['object_count']==128","restoration['source_count']==135 and restoration['object_count']==131").replace('for index in range(3):','for index in range(4):')
s=s.replace("for t in m.C['targets'])==7 and sum(t['definition_signatures'] for t in m.C['targets'])==1","for t in m.C['targets'])==4 and sum(t['definition_signatures'] for t in m.C['targets'])==4").replace('full5/zero predicates/five endpoint totals','full4/four predicates/eight endpoint totals').replace('p196.two-independent.hosted-readiness.v1','p196.next687.local-readiness.v1');put('preflight.py',s)
s=(O/'seal_controls.py').read_text().replace('existing_accepted_providers=128,new_targets=3,graph_nodes=131,full_theorem_assertions=7,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=8,new_required_actions=12','existing_accepted_providers=131,new_targets=4,graph_nodes=135,full_theorem_assertions=4,definition_signatures=4,definition_body_assertions=4,axiom_endpoint_count=8,new_required_actions=16').replace('p196.two-normalization-retries.frozen-controls.v1','p196.next687.frozen-controls.v1').replace('p196.two-normalization-retries.control-path-map.v1','p196.next687.control-path-map.v1');put('seal_controls.py',s)
changes={}
for n in ['run_pair.py','common.py','provider_authority.py','scope_authority.py','source_peer.py','ram_guard.py']:
 old=(O/'controls'/n).read_text();new=(W/'controls'/n).read_text();changes[n]=dict(original=pin(O/'controls'/n),selected=pin(W/'controls'/n),diff=''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='accepted128/'+n,tofile='next687/'+n)))
dump('adaptation_diff.json',dict(schema='p196.next687.control-adaptation.v1',source_and_audit_edits=0,literal_four_gate_and_registration_block=True,literal_shared_check_inputs=True,base128_rows_literal=True,three_original_acceptances_added=True,pending_source_plans_unmodified=True,changes=changes,native_actions=0))
put('README.md','# Four reviewed687 histories\n\nFixed order: generic15915, selected687, high687, saturated68715. Each requires the unchanged strict build, same-object official replay, imported axiom audit and complete full-type/predicate-body audit before registration or later import.\n\nThe128 original provider rows stay literal. Three original24775 acceptances join through complete source/audit/object identities, raw action JSON/logs, registry, completion and frozen controls. Original source plans keep every pending label. Earlier new targets become suppliers only after their own four actual passes.\n\nAll four results conclude history predicates. Saturated68715 retains SAME[15,11,5,9]; no terminal exclusion is claimed. Original8810 remains HOST_LOSS_UNKNOWN; hosted activation stays held.\n\nRuntime, four action/registration bodies, shared input checks,1200s/8GiB/one-thread caps and permitted axioms are unchanged. CPU6 prepares only; Env owns serialCPU7 invocation. Existing131 suppliers are copied and hashed, never compiled or replayed.\n')
dump('build_result.json',dict(status='CONCRETE_FRESH_CONTROLS_MATERIALIZED_NO_NATIVE',workspace=str(W),provider_count=131,target_count=4,node_count=135,closure=C['closure'],config=pin(W/'controls/config.json'),runner=pin(W/'controls/run_pair.py'),native_actions=0))
print(json.dumps(dict(status='CONCRETE_FRESH_CONTROLS_MATERIALIZED_NO_NATIVE',workspace=str(W),config=pin(W/'controls/config.json'),runner=pin(W/'controls/run_pair.py'))))
