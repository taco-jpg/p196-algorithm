#!/usr/bin/env python3
"""New P196 inactive-profile controls; synthetic fixtures are not candidates.

Execution requires actual ProfileWitness 1/9 acceptance and an independent
control-source review. No old encoding block, census, proof, query, solver,
candidate extractor or completed artifact reader is invoked.
"""
from pathlib import Path
import argparse
import collections
import hashlib
import importlib.util
import json
import os
import resource
import shutil
import sys
import time

HERE=Path(__file__).resolve().parent
MODULE='P196.FoldedDFAMonitor.AnchoredReachableOrder.InactiveTailProfileWitness'
NS='Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.'
ENDPOINTS=[NS+x for x in ('restrict_rep_alias','restrict_group','restrict_route',
    'restricted_group_singleton','restricted_route_singleton','guarded_collectors',
    'profile_rows_reset_tail','guards_of_support','concrete_profile_witness')]
FORMAL_SHA='2394a06ca6568fdf7722b3d50f4015a9b66d30c010cce0f4bec75fb8b8e42d31'
OBJECT_SHA='11c86b07ce4e2c95083789f9ee7c3137e627a93bc75a52712bea33ed79df1ed4'
NARROW_SHA='b5f2aaec8b9c406f403ab863b169e6f5bf7c69c7227d932c0b0f6a7acf77e74a'
COLLECTOR_SHA='4cb7a1c22a3e1acda364b92447dd6dd2e58f7828e1a0804005f365d802b4c948'
SOURCE_REVIEW_SHA='312405ded1a18a139a8ff3dbaf415294fbccba0dc5e5a3034eb6b5fe2df505ba'
CUTOFF_TAG='P196AnchoredReachableCutoffV1'
PAIR_TAGS={'Rc','SuGroup','SuZ','SuY'}
SINGLE_TAGS={'canonical_safety_raw','FcFinal'}
COLLECTOR_TAGS={'SuGroup','SuZ','SuY','FcFinal'}

def require(ok,message):
    if not ok:raise ValueError(message)

def digest(path):
    with path.open('rb') as handle:return hashlib.file_digest(handle,'sha256').hexdigest()

def write_json(path,value):
    with path.open('x') as handle:
        json.dump(value,handle,indent=2,sort_keys=True)
        handle.write('\n');handle.flush();os.fsync(handle.fileno())

def exact_file(root,row):
    rel=Path(row['path'])
    require(not rel.is_absolute() and '..' not in rel.parts,'Unsafe bound input path')
    path=root/rel
    require(path.is_file() and not path.is_symlink() and type(row['bytes']) is int and
            path.stat().st_size==row['bytes'] and digest(path)==row['sha256'],
            'Bound input differs: '+str(rel))
    return path

def check_acceptance(path,expected_sha):
    require(len(expected_sha)==64 and digest(path)==expected_sha,'Actual 1/9 report differs')
    report=json.loads(path.read_text())
    require(report['status']=='PASS' and type(report['module_count']) is int and
            report['module_count']==1 and report['fresh_kernel_replays']==1 and
            report['fresh_endpoint_audits']==9 and report['incomplete_modules']==0 and
            report['accepted_dependency_compiles']==report['accepted_dependency_replays']==0 and
            report['source_recompiles_during_official_gate']==0,
            'Actual complete ProfileWitness 1/9 acceptance is required')
    require(len(report['modules'])==1,'ProfileWitness module scope differs')
    row=report['modules'][0]
    require(row['module']==MODULE and row['source_sha256']==FORMAL_SHA and
            row['object_sha256']==OBJECT_SHA and row['endpoints']==ENDPOINTS and
            row['first_official_replay'] is True,'Accepted source/object/endpoints differ')
    require(report['concrete_dimacs_map_claimed'] is False and
            report['full_native_cnf_equivalence_claimed'] is False,'Formal boundary differs')
    return {'path':str(path),'sha256':expected_sha,'module':MODULE,
            'source_sha256':FORMAL_SHA,'object_sha256':OBJECT_SHA,'endpoints':ENDPOINTS}

def load_module(name,path):
    require(name not in sys.modules,'Control process already imported '+name)
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec);sys.modules[name]=module
    try:spec.loader.exec_module(module)
    except BaseException:
        sys.modules.pop(name,None);raise
    return module

class FrozenPool:
    def __init__(self,mapping):
        self.obj2id=dict(mapping);self.top=max(self.obj2id.values(),default=0)
        self.allocation_attempts=0
    def id(self,*args,**kwargs):
        self.allocation_attempts+=1
        raise AssertionError('A new guard attempted native-ID allocation')

class RecordingLearner:
    def __init__(self,n,mapping):
        self.k=n;self.ids=FrozenPool(mapping);self.cnf=[(1,-2)]
        self._anchored_successor_order_applied=True
        self._anchored_reachable_cutoff_applied=True
        self._inactive_tail_constraints_applied=True
        self._direct_closure_applied=True
    def clause(self,literals):
        require(all(type(x) is int and x!=0 for x in literals),'Malformed new clause')
        self.cnf.append(tuple(literals))
    def d(self,*args):raise AssertionError('Old transition accessor called')
    def e(self,*args):raise AssertionError('Old final accessor called')

def pool_fingerprint(pool):
    h=hashlib.sha256()
    for key,value in pool.obj2id.items():
        h.update((repr(key)+'\t'+repr(value)+'\n').encode())
    return h.hexdigest()

def fixture(n,states,table):
    # Consume retained quotient literals; do not call step/finish or the old encoder.
    reps=tuple(table['representatives'])
    groups=[tuple(s) for s in table['source_groups']]
    applications=[(tuple(s),out) for s,out in table['applications']]
    routes={}
    for target_input,application in table['routes']:
        routes.setdefault(tuple(target_input),[]).append((tuple(application[0]),application[1]))
    require(len(groups)==38 and len(applications)==248 and len(routes)==62,
            'Retained quotient fixture cardinalities differ')
    # Original folded.finish extra-letter pairs always end in E, final slot 0.
    last_targets=[(out,0) for out in range(19)]
    pool={('control_prior',0):1,('control_prior',1):2}
    def put(key):
        require(key not in pool,'Duplicate synthetic fixture key');pool[key]=len(pool)+1
    for q in range(20,n):put((CUTOFF_TAG,q))
    for a in range(n):
        for b in range(n):
            for i in reps:put(('Rc',a,b,states[i]))
    for a in range(n):
        for m in range(4):put(('canonical_safety_raw',a,m))
    for sources in groups:
        if len(sources)>1:
            for a in range(n):
                for b in range(n):put(('SuGroup',a,b,sources))
    for sources,out in applications:
        for a in range(n):
            for b in range(n):put(('SuZ',a,b,sources,out))
    for (target,letter),incoming in routes.items():
        if len(incoming)>1:
            for a in range(n):
                for b in range(n):put(('SuY',a,b,states[target],letter))
    for out,slot in last_targets:
        for b in range(n):put(('FcFinal',b,out,slot))
    return RecordingLearner(n,pool),{'groups':groups,'applications':applications,'routes':routes}

def coordinates(key):
    if key[0] in PAIR_TAGS:return key[1:3]
    if key[0] in SINGLE_TAGS:return key[1:2]
    return ()

def semantic_clauses(pool,tags):
    result=[]
    for key,value in pool.obj2id.items():
        if key[0] not in tags:continue
        # Independent support obligation on each distinct potentially inactive coordinate.
        seen=set()
        for q in coordinates(key):
            if q>=20 and q not in seen:
                seen.add(q);result.append((pool.obj2id[(CUTOFF_TAG,q)],-value))
    return result

def main():
    require(__debug__,'Optimized Python is forbidden')
    parser=argparse.ArgumentParser()
    parser.add_argument('--profile-acceptance',type=Path,required=True)
    parser.add_argument('--profile-acceptance-sha256',required=True)
    parser.add_argument('--control-review',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    plan_path=HERE/'plan.json';plan=json.loads(plan_path.read_text())
    require(plan['script_sha256']==digest(Path(__file__)) and plan['states']==[20,21,23,36],
            'Frozen control script or intended state sizes differ')
    review=json.loads(args.control_review.read_text())
    require(review['status']=='PASS_INACTIVE_PROFILE_COLLECTOR_CONTROL_SOURCE' and
            review['plan_sha256']==digest(plan_path) and review['script_sha256']==digest(Path(__file__)) and
            review['narrow_sha256']==NARROW_SHA and review['collector_sha256']==COLLECTOR_SHA,
            'Exact independent new-control source review required')
    for row in plan['files']:exact_file(HERE,row)
    require(digest(HERE/'inputs/source_review.json')==SOURCE_REVIEW_SHA,'Collector source review differs')
    require(args.profile_acceptance_sha256==plan['profile_acceptance']['sha256'],
            'The reviewed actual ProfileWitness report is required')
    acceptance=check_acceptance(args.profile_acceptance,args.profile_acceptance_sha256)
    require(not args.output.exists(),'Preserve existing control attempt; no repeat')
    require(args.output.parent.is_dir() and shutil.disk_usage(args.output.parent).free>=512*1024**2,
            'The unchanged 512 MiB free-space reserve is required')
    args.output.mkdir();start=time.monotonic()
    inputs_before={row['path']:digest(HERE/row['path']) for row in plan['files']}
    write_json(args.output/'started.json',{'status':'RUNNING_NEW_ADAPTER_CONTROLS','script_sha256':digest(Path(__file__)),
        'plan_sha256':digest(plan_path),'control_review_sha256':digest(args.control_review),
        'profile_acceptance':acceptance,'old_controls_repeated':0,'solver_calls':0,'Lean_calls':0})
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(300,300));sys.dont_write_bytecode=True
    result={'schema':'p196-new-inactive-profile-collector-controls-v1','status':'RUNNING',
            'sizes':[],'preflight_refusals':[],'old_encoding_blocks_executed':0,
            'old_controls_repeated':0,'solver_calls':0,'Lean_calls':0,'checker_calls':0,
            'native_queries':0,'candidate_claim':False,'full_CNF_completeness_claimed':False,
            'profile_acceptance':acceptance}
    try:
        python_inputs=HERE/'inputs/python';vendor=HERE/'inputs/vendor'
        for name in ['reachable_cutoff_adapter','inactive_tail_adapter','incoming_profile_adapter',
                     'inactive_profile_adapter','inactive_collector_adapter']:
            load_module(name,python_inputs/(name+'.py'))
        folded=load_module('folded',vendor/'folded.py')
        narrow=sys.modules['inactive_profile_adapter'];collector=sys.modules['inactive_collector_adapter']
        table=json.loads((HERE/'inputs/quotient_table.json').read_text())
        states=[s for s in folded.states(10) if s!=folded.INVALID]
        require(len(states)==45 and states[0]==folded.INIT,'Existing native index list differs')
        def forbidden(*args,**kwargs):raise AssertionError('Old transducer step/finish census invoked')
        folded.step=forbidden;folded.finish=forbidden
        for n in plan['states']:
            result['sizes'].append(positive_case(n,states,table,narrow,collector,vendor))
        result['preflight_refusals']=rejection_cases(states,table,narrow,collector,vendor)
        require({row['path']:digest(HERE/row['path']) for row in plan['files']}==inputs_before,
                'Frozen input changed during controls')
        result.update(status='PASS_NEW_PROFILE_AND_COLLECTOR_CONTROLS',elapsed_seconds=time.monotonic()-start,
            input_files_unchanged=True,allocation_attempts=0,script_sha256=digest(Path(__file__)),
            plan_sha256=digest(plan_path),control_review_sha256=digest(args.control_review))
        write_json(args.output/'result.json',result)
        print(json.dumps({'status':result['status'],'state_cases':len(result['sizes']),
                          'preflight_refusals':len(result['preflight_refusals']),
                          'result_sha256':digest(args.output/'result.json')},sort_keys=True))
    except BaseException as error:
        result.update(status='FAILED_OR_INCOMPLETE_NEW_CONTROLS',error_class=type(error).__name__,
                      error=str(error),elapsed_seconds=time.monotonic()-start)
        write_json(args.output/'failure.json',result);raise

def supported_truth(pool,cutoff):
    truth=set()
    for key,value in pool.obj2id.items():
        if key[0]==CUTOFF_TAG:
            if key[1]<cutoff:truth.add(value)
        elif key[0] in PAIR_TAGS|SINGLE_TAGS and all(q<cutoff for q in coordinates(key)):
            truth.add(value)
    return truth

def satisfies(clauses,truth):
    return all(any((abs(lit) in truth)==(lit>0) for lit in clause) for clause in clauses)

def records(n,narrow):
    # Bookkeeping only: no inherited clause-emission routine runs.
    return [narrow.tail.expected_parent_record(n),narrow.expected_tail_record(n),
            narrow.expected_profile_record(n),narrow.expected_safety_record(n)]

def alias_checks(pool,metadata,states,n,emitted):
    counter=collections.Counter(emitted)
    checked_group=checked_route=0
    for sources in metadata['groups']:
        if len(sources)!=1:continue
        for a in range(n):
            for b in range(n):
                require(('SuGroup',a,b,sources) not in pool.obj2id,'Singleton group key allocated')
                value=pool.obj2id[('Rc',a,b,states[sources[0]])]
                for q in set((a,b)):
                    if q>=20:require(counter[(pool.obj2id[(CUTOFF_TAG,q)],-value)]==1,'Rc alias guard missing')
                checked_group+=1
    for (target,letter),incoming in metadata['routes'].items():
        if len(incoming)!=1:continue
        sources,out=incoming[0]
        for a in range(n):
            for b in range(n):
                require(('SuY',a,b,states[target],letter) not in pool.obj2id,'Singleton route key allocated')
                value=pool.obj2id[('SuZ',a,b,sources,out)]
                for q in set((a,b)):
                    if q>=20:require(counter[(pool.obj2id[(CUTOFF_TAG,q)],-value)]==1,'SuZ alias guard missing')
                checked_route+=1
    require(checked_group==26*n*n and checked_route==4*n*n,'Singleton coverage differs')
    return {'group_alias_pairs':checked_group,'route_alias_pairs':checked_route}

def positive_case(n,states,table,narrow,collector,vendor):
    learner,metadata=fixture(n,states,table)
    before=pool_fingerprint(learner.ids);top=learner.ids.top;prefix=tuple(learner.cnf)
    expected_narrow=semantic_clauses(learner.ids,{'Rc','canonical_safety_raw'})
    expected_collectors=semantic_clauses(learner.ids,COLLECTOR_TAGS)
    record1=narrow.add_inactive_profile_guards(learner,vendor,*records(n,narrow))
    split=len(learner.cnf)
    require(collections.Counter(learner.cnf[len(prefix):])==collections.Counter(expected_narrow),
            'Narrow emission differs from independent support obligations')
    record2=collector.add_inactive_collector_guards(learner,vendor,record1)
    require(collections.Counter(learner.cnf[split:])==collections.Counter(expected_collectors),
            'Collector emission differs from independent support obligations')
    free=n-20
    require(record1['clause_families']=={'rc_left':27*free*n,
        'rc_right_off_diagonal':27*free*(n-1),'safety_raw':4*free},'Narrow closed-form count differs')
    require(record2['clause_families']=={'SuGroup':12*free*(2*n-1),'SuZ':248*free*(2*n-1),
        'SuY':58*free*(2*n-1),'FcFinal':19*free},'Collector closed-form count differs')
    require(len(expected_narrow)==free*(54*n-23) and len(expected_collectors)==free*(636*n-299),
            'Independent total count differs')
    require(tuple(learner.cnf[:len(prefix)])==prefix and pool_fingerprint(learner.ids)==before and
            learner.ids.top==top and learner.ids.allocation_attempts==0,'Prior clauses or ID map changed')
    clauses=learner.cnf[len(prefix):];counts=collections.Counter(clauses)
    require(all(v==1 for v in counts.values()),'Duplicate binary support clause')
    require(max(map(len,clauses),default=0)==(2 if free else 0),'Maximum clause length differs')
    valuations=[]
    for cutoff in sorted({20,n,max(20,n-1),min(n,21)}):
        truth=supported_truth(learner.ids,cutoff)
        require(satisfies(clauses,truth),'Simultaneous supported witness violates a guard')
        valuations.append({'cutoff':cutoff,'case':'supported_witnesses_true','satisfied':True})
        active_only={v for k,v in learner.ids.obj2id.items() if k[0]==CUTOFF_TAG and k[1]<cutoff}
        require(satisfies(clauses,active_only),'All-false witnesses violate a guard')
        valuations.append({'cutoff':cutoff,'case':'all_witnesses_false','satisfied':True})
    require(satisfies(clauses,set(learner.ids.obj2id.values())),'K=N must allow arbitrary witness values')
    faults=[]
    if free:
        truth=supported_truth(learner.ids,20)
        patterns=[('left',(20,0)),('right',(0,20)),('diagonal',(20,20))]
        if n>21:patterns.append(('both_distinct',(20,21)))
        for tag in sorted(PAIR_TAGS):
            for label,coords in patterns:
                key=next(k for k in learner.ids.obj2id if k[0]==tag and k[1:3]==coords)
                value=learner.ids.obj2id[key];affected=[c for c in clauses if c[1]==-value]
                require(len(affected)==len(set(q for q in coords if q>=20)),'Coordinate coverage differs')
                require(not satisfies(affected,truth|{value}),'Inactive true witness accepted')
                faults.append({'tag':tag,'case':label,'rejected':True,'guard_count':len(affected)})
        for tag in sorted(SINGLE_TAGS):
            key=next(k for k in learner.ids.obj2id if k[0]==tag and k[1]==20)
            value=learner.ids.obj2id[key];affected=[c for c in clauses if c[1]==-value]
            require(len(affected)==1 and not satisfies(affected,truth|{value}),'Inactive unary witness accepted')
            faults.append({'tag':tag,'case':'inactive','rejected':True,'guard_count':1})
    aliases=alias_checks(learner.ids,metadata,states,n,clauses)
    repeats=[]
    for name,invoke in [('narrow',lambda:narrow.add_inactive_profile_guards(learner,vendor,*records(n,narrow))),
                       ('collectors',lambda:collector.add_inactive_collector_guards(learner,vendor,record1))]:
        count_before=len(learner.cnf)
        try:invoke()
        except ValueError as error:require('already emitted' in str(error),'Unexpected repeat refusal')
        else:raise AssertionError('Repeated extension accepted')
        require(len(learner.cnf)==count_before and pool_fingerprint(learner.ids)==before and
                learner.ids.allocation_attempts==0,'Repeat refusal changed fixture')
        repeats.append(name)
    return {'states':n,'narrow_record':record1,'collector_record':record2,
            'original_prefix_unchanged':True,'original_ID_map_unchanged':True,'new_ID_allocations':0,
            'valuations':valuations,'inactive_truth_refusals':faults,
            'singleton_aliases':aliases,'repeat_refusals':repeats}

def first_key(learner,tag,predicate=lambda k:True):
    return next(k for k in learner.ids.obj2id if k[0]==tag and predicate(k))

def replace_key(learner,key,newkey):
    value=learner.ids.obj2id.pop(key)
    require(newkey not in learner.ids.obj2id,'Negative fixture replacement collides')
    learner.ids.obj2id[newkey]=value

def rejection_cases(states,table,narrow,collector,vendor):
    base,_=fixture(23,states,table);result=[];cases=[]
    def case(lane,name,needle,change):cases.append((lane,name,needle,change))
    case('narrow','boolean_state_count','Invalid original DFA size',lambda l,r:setattr(l,'k',True))
    case('narrow','below_anchor_count','Invalid original DFA size',lambda l,r:setattr(l,'k',19))
    case('narrow','missing_tail_block','required original encoding block',lambda l,r:setattr(l,'_inactive_tail_constraints_applied',False))
    case('narrow','missing_cutoff_atom','required existing atom',lambda l,r:l.ids.obj2id.pop((CUTOFF_TAG,20)))
    case('narrow','missing_Rc_atom','required existing atom',lambda l,r:l.ids.obj2id.pop(first_key(l,'Rc',lambda k:k[1]==20)))
    case('narrow','missing_raw_atom','required existing atom',lambda l,r:l.ids.obj2id.pop(('canonical_safety_raw',20,0)))
    case('narrow','boolean_Rc_ID','required existing atom',lambda l,r:l.ids.obj2id.__setitem__(first_key(l,'Rc',lambda k:k[1]==20),True))
    case('narrow','float_raw_ID','required existing atom',lambda l,r:l.ids.obj2id.__setitem__(('canonical_safety_raw',20,0),1.0))
    case('narrow','aliased_required_ID','distinct native IDs',lambda l,r:l.ids.obj2id.__setitem__(('canonical_safety_raw',20,0),l.ids.obj2id[(CUTOFF_TAG,20)]))
    case('narrow','Boolean_numeric_parent_substitution','original tail record differs',lambda l,r:r[1].__setitem__('cutoff_fixed_in_advance',0))
    case('narrow','integer_float_parent_substitution','original profile record differs',lambda l,r:r[2].__setitem__('states',23.0))
    case('narrow','incorrect_safety_record','original safety record differs',lambda l,r:r[3].__setitem__('clauses',r[3]['clauses']+1))
    case('collector','missing_narrow_block','Rc/raw extension must already be present',lambda l,r:setattr(l,'_inactive_profile_constraints_applied',False))
    case('collector','Boolean_numeric_parent_substitution','predecessor record differs',lambda l,r:r.__setitem__('new_variables',False))
    case('collector','integer_float_parent_substitution','predecessor record differs',lambda l,r:r.__setitem__('states',23.0))
    case('collector','missing_cutoff_atom','Missing cutoff atom',lambda l,r:l.ids.obj2id.pop((CUTOFF_TAG,20)))
    case('collector','missing_group_atom','collector-family inventory differs',lambda l,r:l.ids.obj2id.pop(first_key(l,'SuGroup')))
    case('collector','duplicate_existing_ID','distinct bounded native IDs',lambda l,r:l.ids.obj2id.__setitem__(first_key(l,'SuZ'),1))
    case('collector','out_of_range_existing_ID','distinct bounded native IDs',lambda l,r:l.ids.obj2id.__setitem__(first_key(l,'SuZ'),l.ids.top+1))
    case('collector','collector_arity','Malformed original collector DFA coordinate',lambda l,r:replace_key(l,first_key(l,'SuZ'),first_key(l,'SuZ')[:-1]))
    case('collector','nonrepresentative_source','Malformed canonical source-set collector key',lambda l,r:replace_key(l,first_key(l,'SuGroup'),('SuGroup',0,0,(0,14))))
    case('collector','duplicate_source','Malformed canonical source-set collector key',lambda l,r:replace_key(l,first_key(l,'SuGroup'),('SuGroup',0,0,(0,0))))
    case('collector','allocated_singleton_group','Malformed canonical source-set collector key',lambda l,r:replace_key(l,first_key(l,'SuGroup'),('SuGroup',0,0,(0,))))
    case('collector','invalid_route_target','Malformed original route target/input key',lambda l,r:replace_key(l,first_key(l,'SuY'),('SuY',0,0,('INVALID',),0)))
    case('collector','invalid_route_letter','Malformed original route target/input key',lambda l,r:replace_key(l,first_key(l,'SuY'),('SuY',0,0,first_key(l,'SuY')[3],19)))
    case('collector','invalid_final_slot','Malformed original final collector key',lambda l,r:replace_key(l,first_key(l,'FcFinal'),('FcFinal',0,0,11)))
    case('collector','invalid_DFA_coordinate','Malformed original collector DFA coordinate',lambda l,r:replace_key(l,first_key(l,'SuZ'),('SuZ',23,0,first_key(l,'SuZ')[3],first_key(l,'SuZ')[4])))
    case('collector','Boolean_DFA_coordinate','Malformed original collector DFA coordinate',lambda l,r:replace_key(l,first_key(l,'SuZ',lambda k:k[1]==1),('SuZ',True,0,first_key(l,'SuZ',lambda k:k[1]==1)[3],first_key(l,'SuZ',lambda k:k[1]==1)[4])))
    for lane,name,needle,change in cases:
        learner=RecordingLearner(23,base.ids.obj2id)
        parent=records(23,narrow) if lane=='narrow' else collector.expected_narrow_record(23)
        if lane=='collector':learner._inactive_profile_constraints_applied=True
        change(learner,parent)
        before=pool_fingerprint(learner.ids);clauses=tuple(learner.cnf);top=learner.ids.top
        try:
            if lane=='narrow':narrow.add_inactive_profile_guards(learner,vendor,*parent)
            else:collector.add_inactive_collector_guards(learner,vendor,parent)
        except ValueError as error:
            require(needle in str(error),'Unexpected refusal in '+name+': '+str(error));message=str(error)
        else:raise AssertionError('Malformed input accepted: '+name)
        require(pool_fingerprint(learner.ids)==before and tuple(learner.cnf)==clauses and
                learner.ids.top==top and learner.ids.allocation_attempts==0,
                'Preflight refusal mutated IDs or emitted clauses: '+name)
        result.append({'lane':lane,'case':name,'refused_before_emission':True,'message':message})
    return result

if __name__=='__main__':
    main()
