#!/usr/bin/env python3
"""Derive scope adapters; the established four-action block stays literal."""
from pathlib import Path
import ast,difflib,hashlib,json,re
W=Path(__file__).resolve().parent;H=W.parent/'root108-twelve-four-two-native-v1';C=json.loads((W/'controls/config.json').read_bytes())
original=(H/'controls/common.py').read_text();prefix=original[:original.index('def authority():')];tail=original[original.index('def check_inputs('):]
names=tuple(t['module'] for t in C['targets']);retained=tuple(C['retained_acceptances'])
prefix=prefix.replace('Fixed1242 authority: exact125 accepted providers and one full1/no-predicate target.','Six ordered reviewed targets over exact127 accepted providers.')
prefix=re.sub(r'^NAMES=.*$', 'NAMES='+repr(names),prefix,flags=re.M);prefix=re.sub(r'^RETAINED=.*$', 'RETAINED='+repr(retained),prefix,flags=re.M)
configsha=hashlib.sha256((W/'controls/config.json').read_bytes()).hexdigest()
authority='''def authority():
    need(sha(W/'controls/config.json')==CONFIG_SHA,'fixed config changed')
    from ram_guard import verify_ram_stage
    verify_ram_stage(C,W,R,need)
    for p in C['authority_inputs']:exact((W/p['relative_path']).read_bytes(),p)
    need(len(P['providers'])==127 and tuple(t['module'] for t in C['targets'])==NAMES,'fixed six/127 scope changed')
    need(C['limits']==P['limits']==dict(seconds_per_action=1200,address_space_bytes=8589934592,threads=1),'gate limits changed')
    need(C['runtime']==P['runtime'] and C['allowed_axioms']==P['allowed_axioms']==['propext','Classical.choice','Quot.sound'],'runtime/axiom policy changed')
    need(sha(U)==C['utility']['sha256']=='3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9','literal gate utility changed')
    need(tuple(C['retained_acceptances'])==RETAINED and C['accepted_proof_replays']==0,'accepted parent selection changed')
    from provider_authority import verify_provider_authority
    verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin)
    from scope_authority import verify_scope
    verify_scope(C,P,W,NAMES,imports,target_paths,exact,need)

'''.replace('CONFIG_SHA',repr(configsha))
common=prefix+authority+tail
runner0=(H/'controls/run_twelve_four_two.py').read_text();runner=runner0
changes={
'Root-only1242 continuation: one full1/no-predicate target, exact125 providers, unchanged four gates.':'Root-only six-target continuation: full13/four predicates, exact127 accepted providers, unchanged four gates.',
'p196.twelve-four-two-ram-native.v1':'p196.six-continuations-ram-native.v1',
'retained_native_provider_count=3,active_provider_count=125+index':'retained_native_provider_count=5,active_provider_count=127+index',
'for index in range(1):':'for index in range(6):',
'full_theorem_assertions=1,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=1,successful_proof_actions=4':'full_theorem_assertions=13,definition_signatures=4,definition_body_assertions=4,axiom_endpoint_count=17,successful_proof_actions=24'}
for a,b in changes.items():assert runner.count(a)==1,a;runner=runner.replace(a,b,1)
block=lambda s:s[s.index("     text=action('strict-build'"):s.index('    except BaseException')]
assert block(runner)==block(runner0)
assert common[common.index('def check_inputs('):]==original[original.index('def check_inputs('):]
for name,body in [('controls/common.py',common),('controls/run_six_continuations.py',runner),('reference/common.original.py',original),('reference/runner.original.py',runner0)]:
 p=W/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(body);ast.parse(body)
diff=''.join(difflib.unified_diff(original.splitlines(True),common.splitlines(True),fromfile='1242/common.py',tofile='six/common.py'))+'\n'+''.join(difflib.unified_diff(runner0.splitlines(True),runner.splitlines(True),fromfile='1242/runner.py',tofile='six/runner.py'))
(W/'control_adaptation.diff').write_text(diff)
report=dict(schema='p196.six-continuations.control-adaptation.v1',four_action_block_literal=True,shared_check_inputs_literal=True,runner_exact_replacements=changes,source_audit_bytes_changed=False,accepted_proof_replays=0,new_targets=len(names),existing_providers=127,graph_nodes=133,new_required_actions=24,source_peer_schema_adapter='Only a copied first-four C exposes all endpoints under the immutable helper field theorem_endpoints; main theorem/predicate accounting is unchanged.',inherited125_reference_only='1242 target acceptance is not imported or inferred.')
(W/'control_adaptation.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':'CONTROLS_GENERATED_NO_NATIVE','common_bytes':len(common.encode()),'runner_bytes':len(runner.encode()),'four_action_block_literal':True,'shared_check_inputs_literal':True}))
