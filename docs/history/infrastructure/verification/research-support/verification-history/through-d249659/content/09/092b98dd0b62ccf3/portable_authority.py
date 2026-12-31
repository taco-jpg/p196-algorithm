"""Read-only exact129 authority: literal127 helper plus actual44 composite and1302 four-gate receipts."""
import copy,importlib.util,json
from pathlib import Path
BASE_DONOR='P196.Direct196Overflow.BSixteenSixteenReturn'
PARENTS=('P196.Direct196Overflow.BFourFourZeroTwoReturn','P196.Direct196Overflow.BThirteenZeroTwoExclusion')
ACTIONS=('strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit')
def ident(x):return (x['bytes'],x['sha256'],x.get('git_blob',x.get('blob')))
def verify_portable_authority(C,P,P120,PORT,OLD,W,R,L,K,exact,need,sha,pin):
    W=Path(W);R=Path(R)
    inherited=json.loads((W/'input/base127_providers.json').read_bytes())
    oldC=json.loads((W/'input/base127_config.json').read_bytes())
    need(len(inherited['providers'])==127 and set(P['providers'])==set(inherited['providers'])|set(PARENTS),'exact127 plus two accepted parents differ')
    need(all(P['providers'][n]==p for n,p in inherited['providers'].items()),'inherited complete127 tuples changed')
    need(C['runtime']==oldC['runtime']==inherited['runtime'] and C['limits']==oldC['limits']==inherited['limits'] and C['allowed_axioms']==oldC['allowed_axioms']==inherited['allowed_axioms'],'unchanged runtime/resource/axiom policy differs')
    helper=W/'controls/portable127_authority.py'
    need(pin(helper)['git_blob']=='292d75050f09ed19b57eb7dbd2d1e1222ac4897f','literal inherited127 helper differs')
    ns={'__name__':'_p196_44_selected_inherited127','__file__':str(helper)}
    exec(compile(helper.read_bytes(),str(helper),'exec'),ns)
    ns['verify_portable_authority'](oldC,inherited,P120,PORT,OLD,W,R,L,K,exact,need,sha,pin)
    need(set(C['retained_acceptances'])=={BASE_DONOR}|set(PARENTS),'retained accepted parents differ')
    need(C['retained_acceptances'][BASE_DONOR]==oldC['retained_acceptances'][BASE_DONOR],'accepted1616 retention changed')
    need(set(C['accepted_parent_bindings'])==set(PARENTS),'complete two-parent binding differs')
    utility=W/'controls/reference_gate_utility.py'
    need(pin(utility)['git_blob']=='deed45c8ca9bcf6ae7815250c20e8e7b1945c673','literal gate utility differs')
    spec=importlib.util.spec_from_file_location('_p196_44_selected_receipt_audit',utility)
    u=importlib.util.module_from_spec(spec);spec.loader.exec_module(u)
    for n in PARENTS:
        b=C['accepted_parent_bindings'][n];root=W/b['root']
        for row in b['files']:exact((W/row['relative_path']).read_bytes(),row)
        outcome=json.loads((root/'outcome.json').read_bytes());registry=json.loads((root/'registry.json').read_bytes());completion=json.loads((root/'completion.json').read_bytes())
        exact((root/'outcome.json').read_bytes(),b['outcome']);exact((root/'registry.json').read_bytes(),b['registry']);exact((root/'completion.json').read_bytes(),b['completion'])
        need(C['retained_acceptances'][n]==b['outcome'] and set(registry)=={n},'selected original registry or outcome binding differs')
        rec=registry[n];p=P['providers'][n];authority=p['authority']
        need(outcome['status']==completion['status']=='SCOPED_RESEARCH_ACCEPTANCE' and outcome['module']==n and outcome['all_actions']==4 and completion['targets']==[n] and completion['successful_proof_actions']==4,'actual completed four-gate acceptance differs')
        need(authority['outcome']==b['outcome'] and authority['registry']==b['registry'] and authority['completion']==b['completion'],'provider record authority changed')
        need(p['source']==rec['source']==outcome['source'] and p['object']==rec['object']==outcome['object'],'original source/object tuple changed')
        for key in ('source','audit'):
            exact((root/(key+'.lean')).read_bytes(),outcome[key])
        for key,suffix,ext in [('source','sources','.lean'),('object','lib','.olean')]:
            exact((R/suffix/(n.replace('.','/')+ext)).read_bytes(),p[key])
        need(rec['audit']==outcome['audit'] and rec['axioms']==outcome['axioms'],'actual audit/axioms changed')
        need(outcome['runtime']==C['runtime'] and outcome['control_manifest']==completion['control_manifest'],'accepted runtime or manifest join differs')
        exact((root/'config.json').read_bytes(),outcome['contract']);exact((root/'manifest.json').read_bytes(),outcome['control_manifest'])
        need(ident(completion['accepted_registry'])==ident(b['registry']),'completion registry hash differs')
        count=(2,1,3) if n==PARENTS[0] else (3,0,3)
        need((outcome['full_theorem_assertions'],outcome['definition_signatures'],outcome['axiom_endpoint_count'])==count and (rec['full_theorem_assertions'],rec['definition_signatures'],rec['axiom_endpoint_count'])==count,'accepted complete API scope changed')
        need(set(outcome['axioms'])==set(outcome['endpoints']) and all(set(v)<=set(C['allowed_axioms']) for v in outcome['axioms'].values()),'accepted axiom endpoint map differs')
        actions=outcome['actions']
        need(len(actions)==4 and tuple(a['name'] for a in actions)==ACTIONS,'actual accepted action sequence differs')
        for i,a in enumerate(actions):
            prefix=str(i+1)+'-'+a['name'];record=root/'actions'/(prefix+'.json');log=root/'actions'/(prefix+'.log')
            need(json.loads(record.read_bytes())==a and sha(log)==a['log_sha256'],'original action/log bytes differ')
            need(a['status']=='passed' and a['exit_code']==0 and a['wall_timeout'] is False and a['cpu_limit_seconds']==a['wall_limit_seconds']==1200 and a['address_space_limit_bytes']==8589934592 and a['LEAN_NUM_THREADS']=='1','accepted gate outcome or limits changed')
            if i in (0,2,3):need(u.audit_axioms(log.read_text(),outcome['endpoints'])==outcome['axioms'],'actual original axiom log differs')
        need(actions[1]['command'][-1]==n and actions[0]['LEAN_PATH']==actions[1]['LEAN_PATH']==actions[2]['LEAN_PATH'],'original same-object replay context differs')
        need(completion['accepted_dependency_compilations']==completion['accepted_dependency_replays']==0 and completion['p196_status']==outcome['p196_status']=='UNDECIDED','historical acceptance promoted or provider replay introduced')
        if n==PARENTS[0]:
            need(outcome['schema']=='p196.44.audit-only-native.v2' and outcome['new_actions_executed']==1 and outcome['reused_successful_action_count']==3 and outcome['actions']==outcome['reused_successful_actions']+outcome['new_actions'],'actual composite three-plus-one qualification differs')
            failed=json.loads((root/'original_failed_attempt/outcome.json').read_bytes())
            exact((root/'original_failed_attempt/outcome.json').read_bytes(),outcome['original_failed_outcome'])
            need(failed['status']=='FAILED_PRESERVED' and failed['actions'][:3]==outcome['reused_successful_actions'] and failed['actions'][3]==outcome['original_failed_audit_action'] and failed['actions'][3]['status']=='failed','original failure or original three successes changed')
            need(ident(failed['source'])==ident(outcome['source']) and ident(failed['object'])==ident(outcome['object']) and failed['audit']!=outcome['audit'],'identical original source/object or separate audit repair lost')
            need(outcome['original_failure_unchanged'] is True and outcome['original_successful_gate_reruns']==0 and completion['new_proof_actions']==1 and completion['reused_original_successful_actions']==3 and rec['acceptance_basis']=='THREE_ORIGINAL_PASSES_PLUS_ONE_REPAIRED_AUDIT','composite acceptance was falsely rewritten as four new actions')
        else:
            need(outcome['schema']=='p196.thirteen-zero-two-portable-native.v2' and outcome['accepted_dependency_compilation'] is False and outcome['accepted_dependency_replay'] is False,'actual1302 selected retry qualification differs')
            old=(root/'source_original.lean').read_bytes();new=(root/'source.lean').read_bytes()
            before=b'  rw [sourceA,sourceB,A1,B12]\n';after=before+b'  rfl\n'
            need(old.count(before)==1 and new==old.replace(before,after,1) and new.replace(after,before,1)==old,'selected1302 exact private repair inverse differs from peer donor')
            repair=json.loads((root/'source_repair/repair.json').read_bytes())
            exact(old,repair['original_source']);exact(new,repair['selected_source']);exact((root/'audit.lean').read_bytes(),repair['unchanged_audit'])
