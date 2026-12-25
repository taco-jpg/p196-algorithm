#!/usr/bin/env python3
"""New original196 reverse-collector controls; no old encoding or proof replay."""
from pathlib import Path
import argparse
import collections
import hashlib
import importlib.util
import json
import os
import resource
import sys
import time

HERE=Path(__file__).resolve().parent
MODULE='P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCollectorReverse'
NS='Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.CollectorReverse.'
ENDPOINTS=[NS+x for x in ('group_reverse_clause_iff','route_reverse_clause_iff',
                         'canonical_reverse_rows','concrete_profile_reverse_witness')]
FORMAL_SHA='1b820d4a810bfbe939b41f72a18b2f6efc5713ce88b243731efc14070a0fd06c'
FIXTURE_SHA='4381fb66541ff8ef0dbc083c811195b29855e521395461edef1f51b7da7f87a6'
OLD_RESULT_SHA='756d1424cd702907c983ec66b670498c33d006efeab2cef6f08ae0b046dd29bd'
PROFILE_ACCEPTANCE_SHA='b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee'


def require(value,message):
    if not value:raise ValueError(message)


def digest(path):
    with path.open('rb') as handle:return hashlib.file_digest(handle,'sha256').hexdigest()


def write_json(path,value):
    with path.open('x') as handle:
        json.dump(value,handle,indent=2,sort_keys=True)
        handle.write('\n');handle.flush();os.fsync(handle.fileno())


def exact_input(row):
    relative=Path(row['path'])
    require(not relative.is_absolute() and '..' not in relative.parts,'Unsafe bound source path')
    path=HERE/relative
    require(path.is_file() and not path.is_symlink() and
            path.stat().st_size==row['bytes'] and digest(path)==row['sha256'],
            'Frozen input differs: '+row['path'])


def load_module(name,path):
    require(name not in sys.modules,'Control process already loaded '+name)
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec);sys.modules[name]=module
    spec.loader.exec_module(module)
    return module


def check_acceptance(path,expected):
    require(digest(path)==expected['sha256'],'Original new proof receipt differs')
    report=json.loads(path.read_text())
    require(report['status']=='PASS' and report['module_count']==1 and
            report['fresh_kernel_replays']==1 and report['fresh_endpoint_audits']==4 and
            report['incomplete_modules']==0 and report['accepted_dependency_compiles']==0 and
            report['accepted_dependency_replays']==0 and
            report['source_recompiles_during_official_gate']==0,
            'Actual complete new1/4 gate is required')
    require(len(report['modules'])==1,'New proof module scope differs')
    module=report['modules'][0]
    require(module['module']==MODULE and module['source_sha256']==FORMAL_SHA and
            module['object_sha256']==expected['object_sha256'] and
            module['endpoints']==ENDPOINTS and module['first_official_replay'] is True,
            'Accepted new source/object/endpoints differ')
    require(report['concrete_dimacs_map_claimed'] is False and
            report['full_native_cnf_equivalence_claimed'] is False,'Formal boundary differs')
    return {'sha256':expected['sha256'],'module':MODULE,'source_sha256':FORMAL_SHA,
            'object_sha256':expected['object_sha256'],'endpoints':ENDPOINTS}


def prepare_fixture(old,n,states,table):
    learner,_=old.fixture(n,states,table)
    learner._inactive_profile_constraints_applied=True
    learner._inactive_collector_constraints_applied=True
    if n==21:
        learner.ids.obj2id={key:2*value+7 for key,value in learner.ids.obj2id.items()}
    elif n==23:
        top=learner.ids.top
        learner.ids.obj2id={key:top+1-value for key,value in learner.ids.obj2id.items()}
    learner.ids.top=max(learner.ids.obj2id.values())
    learner.cnf=[(learner.ids.obj2id[('control_prior',0)],
                  -learner.ids.obj2id[('control_prior',1)])]
    return learner


def expected_clauses(pool,states,table):
    """Independent declarative oracle over existing collector keys."""
    by_target={}
    for target_input,application in table['routes']:
        by_target.setdefault((states[target_input[0]],target_input[1]),[]).append(application)
    result=[]
    for key,value in pool.items():
        if key[0]=='SuGroup':
            _,a,b,sources=key
            result.append((-value,*sorted(pool[('Rc',a,b,states[i])] for i in sources)))
        elif key[0]=='SuY':
            _,a,b,target,letter=key
            result.append((-value,*sorted(pool[('SuZ',a,b,tuple(sources),out)]
                          for sources,out in by_target[target,letter])))
    return collections.Counter(result)


def satisfied(clause,truth):
    return any((literal in truth) if literal>0 else (-literal not in truth)
               for literal in clause)


def positive_case(old,adapter,n,states,table,record,vendor,table_path):
    learner=prepare_fixture(old,n,states,table)
    before=old.pool_fingerprint(learner.ids);top=learner.ids.top;prefix=list(learner.cnf)
    profile=sys.modules['inactive_profile_adapter'].expected_profile_record(n)
    result=adapter.add_reverse_profile_collectors(learner,vendor,table_path,profile,record)
    added=learner.cnf[len(prefix):]
    require(learner.cnf[:len(prefix)]==prefix and learner.ids.top==top and
            old.pool_fingerprint(learner.ids)==before and learner.ids.allocation_attempts==0,
            'New extension changed prior clauses or native IDs')
    require(all(row[0]<0 and all(x>0 for x in row[1:]) and
                len(row)==len(set(row)) for row in added),'Malformed new reverse clause')
    actual=collections.Counter((row[0],*sorted(row[1:])) for row in added)
    require(actual==expected_clauses(learner.ids.obj2id,states,table),
            'Actual clauses differ from independent existing-key oracle')
    require(result['clauses']==70*n*n and result['literals']==405*n*n and
            result['maximum_clause_length']==12 and result['new_variables']==0,
            'Actual reverse-clause dimensions differ')
    inverse={value:key for key,value in learner.ids.obj2id.items()}
    canonical_cases=[]
    for cutoff in sorted(set((20,n-1,n))):
        if cutoff<20:continue
        truth=set()
        for key,value in learner.ids.obj2id.items():
            if key[0] in ('Rc','SuZ') and key[1]<cutoff and key[2]<cutoff:
                if sum(str(key).encode())%7 in (0,1):truth.add(value)
        for clause in added:
            if any(value in truth for value in clause[1:]):truth.add(-clause[0])
        require(all(satisfied(row,truth) for row in added),
                'Canonical supported collector valuation rejected')
        canonical_cases.append({'cutoff':cutoff,'new_clauses_checked':len(added)})
    representatives=[row for row in added if inverse[-row[0]][1:3]==(0,0)]
    require(len(representatives)==70,'Expected all70 distinct collector templates')
    truth_assignments=0
    for row in representatives:
        if n==20:
            width=len(row)-1
            for mask in range(1<<width):
                truth={row[j+1] for j in range(width) if mask&(1<<j)}
                if truth:truth.add(-row[0])
                require(satisfied(row,truth),'Canonical finite OR assignment rejected')
                truth_assignments+=1
        require(not satisfied(row,{-row[0]}),'Spurious true collector not rejected')
    unchanged=len(learner.cnf)
    try:
        adapter.add_reverse_profile_collectors(learner,vendor,table_path,profile,record)
    except ValueError:pass
    else:raise ValueError('Repeat emission not refused')
    require(len(learner.cnf)==unchanged and learner.ids.allocation_attempts==0,
            'Repeat refusal changed clauses or IDs')
    return {'states':n,'record':result,'prior_prefix_and_ID_map_unchanged':True,
            'oracle_clause_multiset':'PASS','canonical_cases':canonical_cases,
            'collector_templates':70,'finite_OR_assignments':truth_assignments,
            'spurious_collectors_rejected':70,'repeat_refused_before_emission':True}


def rejection_cases(old,adapter,states,table,record,vendor,table_path):
    cases=['missing_profile_flag','missing_collector_flag','bad_profile_record',
           'bad_collector_record','duplicate_ID','boolean_ID','zero_ID',
           'missing_Rc','missing_SuGroup','missing_SuZ','missing_SuY',
           'extra_singleton_group','extra_singleton_route','bad_coordinate']
    cases += [kind+'_'+field for kind in ('boolean','float') for field in
              ('group_source','z_source','z_output','y_input','rc_state','y_state')]
    results=[]
    for case in cases:
        learner=prepare_fixture(old,20,states,table);pool=learner.ids.obj2id
        profile=sys.modules['inactive_profile_adapter'].expected_profile_record(20)
        collector=json.loads(json.dumps(record))
        def first(tag,predicate=lambda key:True):
            return next(key for key in pool if key[0]==tag and predicate(key))
        def replace_key(key,new):
            value=pool.pop(key)
            require(new not in pool,'Negative fixture collided with another key')
            pool[new]=value
        if case=='missing_profile_flag':learner._inactive_profile_constraints_applied=False
        elif case=='missing_collector_flag':learner._inactive_collector_constraints_applied=False
        elif case=='bad_profile_record':profile['closure_clauses']+=1
        elif case=='bad_collector_record':collector['states']=21
        elif case=='duplicate_ID':pool[first('SuGroup')]=pool[first('Rc')]
        elif case=='boolean_ID':pool[first('SuGroup')]=True
        elif case=='zero_ID':pool[first('SuGroup')]=0
        elif case.startswith('missing_'):pool.pop(first(case[len('missing_'):]))
        elif case=='extra_singleton_group':
            sources=next(tuple(s) for s in table['source_groups'] if len(s)==1)
            learner.ids.top+=1;pool[('SuGroup',0,0,sources)]=learner.ids.top
        elif case=='extra_singleton_route':
            counts=collections.Counter(tuple(t) for t,_ in table['routes'])
            target,letter=next(key for key,count in counts.items() if count==1)
            learner.ids.top+=1;pool[('SuY',0,0,states[target],letter)]=learner.ids.top
        elif case=='bad_coordinate':
            key=first('SuY');replace_key(key,(key[0],20,*key[2:]))
        else:
            kind,field=case.split('_',1);convert=bool if kind=='boolean' else float
            if field in ('group_source','z_source'):
                tag='SuGroup' if field=='group_source' else 'SuZ'
                key=first(tag,lambda k:any(x in (0,1) for x in k[3]))
                sources=list(key[3]);at=next(j for j,x in enumerate(sources) if x in (0,1))
                sources[at]=convert(sources[at]);replace_key(key,(*key[:3],tuple(sources),*key[4:]))
            elif field in ('z_output','y_input'):
                key=first('SuZ' if field=='z_output' else 'SuY',lambda k:k[4] in (0,1))
                replace_key(key,(*key[:4],convert(key[4])))
            else:
                key=first('Rc' if field=='rc_state' else 'SuY',
                          lambda k:len(k[3])==4 and 0 in k[3])
                state=list(key[3]);at=state.index(0);state[at]=convert(state[at])
                replace_key(key,(*key[:3],tuple(state),*key[4:]))
        before=old.pool_fingerprint(learner.ids);prefix=list(learner.cnf);top=learner.ids.top
        try:
            adapter.add_reverse_profile_collectors(learner,vendor,table_path,profile,collector)
        except (ValueError,TypeError):pass
        else:raise ValueError('Malformed preflight accepted: '+case)
        require(learner.cnf==prefix and learner.ids.top==top and
                old.pool_fingerprint(learner.ids)==before and learner.ids.allocation_attempts==0,
                'Preflight refusal mutated old state: '+case)
        results.append({'case':case,'refused_before_emission':True})
    return results


def main():
    require(__debug__ and sys.flags.optimize==0,'Assertions must remain enabled')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--reverse-acceptance',type=Path,required=True)
    parser.add_argument('--control-review',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    plan_path=HERE/'control_plan.json';plan=json.loads(plan_path.read_text())
    require(plan['script_sha256']==digest(Path(__file__)) and plan['states']==[20,21,23,36],
            'Frozen control source or scope differs')
    for row in plan['files']:exact_input(row)
    review=json.loads(args.control_review.read_text())
    require(review['status']=='PASS_REVERSE_PROFILE_COLLECTOR_CONTROL_SOURCE' and
            review['script_sha256']==plan['script_sha256'] and
            review['plan_sha256']==digest(plan_path) and
            review['adapter_sha256']==plan['adapter_sha256'],
            'Exact independent new-control source review is required')
    acceptance=check_acceptance(args.reverse_acceptance,plan['accepted_reverse'])
    require(digest(HERE/'inputs/profile_acceptance.json')==PROFILE_ACCEPTANCE_SHA,
            'Accepted original1/9 witness receipt differs')
    require(digest(HERE/'inputs/saved_fixture.py')==FIXTURE_SHA and
            digest(HERE/'inputs/old_control_result.json')==OLD_RESULT_SHA,
            'Saved fixture source or completed predecessor result differs')
    require(not args.output.exists(),'Preserve each control attempt; never repeat')
    args.output.mkdir(parents=True);started=time.monotonic()
    write_json(args.output/'started.json',{'status':'RUNNING_NEW_REVERSE_CONTROLS',
        'script_sha256':plan['script_sha256'],'plan_sha256':digest(plan_path),
        'acceptance':acceptance,'old_controls_repeated':0,'solver_calls':0,'Lean_calls':0})
    resource.setrlimit(resource.RLIMIT_AS,(2*1024**3,)*2)
    resource.setrlimit(resource.RLIMIT_CPU,(300,300));sys.dont_write_bytecode=True
    result={'status':'RUNNING','schema':'p196-reverse-profile-collector-controls-v1',
        'acceptance':acceptance,'sizes':[],'preflight_refusals':[],
        'old_encoding_blocks_executed':0,'old_controls_repeated':0,'old_census_calls':0,
        'solver_calls':0,'Lean_calls':0,'checker_calls':0,'native_queries':0,
        'candidate_claim':False,'full_CNF_completeness_claimed':False}
    try:
        source=HERE/'inputs/python';vendor=HERE/'inputs/vendor'
        for name in ('reachable_cutoff_adapter','inactive_tail_adapter','incoming_profile_adapter',
                     'inactive_profile_adapter','inactive_collector_adapter','reverse_profile_collector_adapter'):
            load_module(name,source/(name+'.py'))
        folded=load_module('folded',vendor/'folded.py')
        old=load_module('saved_reverse_control_fixture',HERE/'inputs/saved_fixture.py')
        table_path=HERE/'inputs/quotient_table.json';table=json.loads(table_path.read_text())
        states=[s for s in folded.states(10) if s!=folded.INVALID]
        def forbidden(*args,**kwargs):raise AssertionError('Old census/control invoked')
        folded.step=forbidden;folded.finish=forbidden
        old.main=forbidden;old.positive_case=forbidden;old.rejection_cases=forbidden
        records={row['states']:row['collector_record'] for row in
                 json.loads((HERE/'inputs/old_control_result.json').read_text())['sizes']}
        adapter=sys.modules['reverse_profile_collector_adapter']
        for n in plan['states']:
            result['sizes'].append(positive_case(old,adapter,n,states,table,records[n],vendor,table_path))
        result['preflight_refusals']=rejection_cases(old,adapter,states,table,records[20],vendor,table_path)
        for row in plan['files']:exact_input(row)
        result.update(status='PASS_NEW_REVERSE_PROFILE_COLLECTOR_CONTROLS',
            elapsed_seconds=time.monotonic()-started,input_files_unchanged=True,
            script_sha256=plan['script_sha256'],adapter_sha256=plan['adapter_sha256'],
            plan_sha256=digest(plan_path),control_review_sha256=digest(args.control_review))
        write_json(args.output/'result.json',result)
        print(json.dumps({'status':result['status'],'sizes':len(result['sizes']),
            'preflight_refusals':len(result['preflight_refusals']),
            'result_sha256':digest(args.output/'result.json')}))
    except BaseException as error:
        result.update(status='FAILED_OR_INCOMPLETE_NEW_REVERSE_CONTROLS',
                      error_class=type(error).__name__,error=str(error),
                      elapsed_seconds=time.monotonic()-started)
        write_json(args.output/'failure.json',result)
        raise


if __name__=='__main__':main()
