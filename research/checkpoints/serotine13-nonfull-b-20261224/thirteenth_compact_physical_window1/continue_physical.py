"""Bounded physical-only continuation. No augmented states, orbits or inverse queries."""
from pathlib import Path
from datetime import datetime, timezone
from functools import lru_cache
import argparse, hashlib, importlib.util, json, os, resource, time
from compact_storage import (CompactGraph, EDGE, MEMORY_BYTES, atomic_bytes, atomic_json,
                             decode_cache, decode_node, memory_limit, node_key, sha, tuple_node)

ROOT=Path(__file__).resolve().parent
BASE=ROOT/'identity_base'
OUT=ROOT/'physical_window_1'
MAX_NODES,MAX_EDGES,MAX_COMPLETED,MAX_SECONDS=250000,400000,5000,20
MAX_CHILDREN=19*2*4096
EXPECTED_FIRST=117026

class Bound(Exception):
    pass

def load_module(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    result=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result

class Engine:
    def __init__(self,resume):
        self.pins=json.loads((ROOT/'driver_pins.json').read_text())
        for name,item in self.pins['prepared_files'].items():
            assert sha(ROOT/name)==item['sha256'],name
        receipt=json.loads((ROOT/'identity_receipt.json').read_text())
        assert receipt['status']=='IDENTITY_ROUNDTRIP_PASSED_NO_GENERATION'
        for name,item in receipt['files'].items():
            assert (BASE/name).stat().st_size==item['bytes'] and sha(BASE/name)==item['sha256']
        self.graph=CompactGraph(BASE)
        self.completed_total=117026
        self.identity_digest=sha(ROOT/'identity_receipt.json')
        self.driver_digest=sha(Path(__file__))
        self.pins_digest=sha(ROOT/'driver_pins.json')
        self.seq=0;self.previous=None;self.events=[];self.cache_files={}
        self.counters={k:0 for k in ('old12_requests','retained905_requests','new_cache_hits',
            'new12_query_attempts','new12_queries_completed','centre_digit_checks',
            'primitive_nexts_calls','primitive_feed_calls','primitive_finish_calls','primitive_flush_calls')}
        self.state={'active':None,'new_completed':0,'status':'READY','counters':self.counters}
        if OUT.exists():
            assert resume,'Existing window requires explicit --resume'
            self.replay()
        else:
            assert not resume
            for name in ('journal','children','cache'):(OUT/name).mkdir(parents=True)
        self.orphan_cache=[]
        for p in sorted((OUT/'cache').glob('*.json')):
            key,answer=self.validate_cache(json.loads(p.read_text()))
            assert key not in self.graph.component_cache
            assert p.name==key.hex()+'.json'
            if key not in self.cache_files:
                self.orphan_cache.append({'file':str(p.relative_to(OUT)),'sha256':sha(p)})
                self.event({'op':'cache','key':key.hex(),
                            'file':str(p.relative_to(OUT)),'sha256':sha(p)})
            else:
                assert self.cache_files[key]==p
        self.started=None;self.deadline=None;self.helper=None;self.prefix=None

    def validate_cache(self,data):
        assert data['schema']=='complete-original12-answer-v1' and data['complete'] is True
        assert data['physical_binding']==self.pins['physical_binding']
        key=bytes.fromhex(data['key']);answer=bytes.fromhex(data['answer'])
        assert data['answer_sha256']==hashlib.sha256(answer).hexdigest()
        assert len(answer)%14==0 and len(answer)//14<=4096
        assert decode_cache(key,answer)['input']<=18
        old_id=self.graph.old_index.get(key[:13])
        assert old_id is None or not self.graph.old_completed[old_id]
        return key,answer

    def apply_event(self,e):
        g=self.graph;op=e['op']
        if op=='begin':
            assert g.frontier[g.frontier_head]==e['source']
            assert not g.completed[e['source']] and e['source']>=EXPECTED_FIRST
            g.frontier_head+=1
        elif op=='cache':
            p=OUT/e['file'];assert sha(p)==e['sha256']
            key,answer=self.validate_cache(json.loads(p.read_text()))
            assert key.hex()==e['key'] and key not in self.cache_files
            self.cache_files[key]=p
        elif op=='edge':
            source,target,a,y=e['source'],e['target'],e['input'],e['output']
            assert not g.completed[source]
            record=EDGE.pack(source,target,a,y)
            if e['created']:
                key=bytes.fromhex(e['key'])
                assert target==len(g.nodes) and key not in g.index
                decode_node(key,13)
                g.index[key]=target;g.nodes.append(key)
                g.depths.append(g.depths[source]+1);g.parents.extend(record)
                g.completed.append(0);g.frontier.append(target)
                g.closure_masks.append(0);g.closure_done.append(key[-1]!=6)
            else:assert 0<=target<len(g.nodes)
            g.edges.extend(record)
        elif op=='centre':
            node=e['node'];assert not g.closure_done[node] and 0<=e['mask']<1024
            g.closure_masks[node]=e['mask'];g.closure_done[node]=e['done']
        elif op=='complete':
            source=e['source'];assert not g.completed[source]
            g.completed[source]=1
            self.completed_total+=1
        else:raise ValueError(op)

    def event(self,e):
        self.apply_event(e);self.events.append(e)

    def counts(self):
        g=self.graph
        return {'nodes':len(g.nodes),'edges':len(g.edges)//EDGE.size,
            'completed':self.completed_total,'frontier':len(g.frontier)-g.frontier_head,
            'cache12_keys':len(g.component_cache),'cache12_empty':895,
            'complete_new12_cache_keys':len(self.cache_files)}

    def commit(self,reason):
        self.seq+=1
        obj={'schema':'p196-r13-physical-delta-v1','sequence':self.seq,
             'previous_sha256':self.previous,'reason':reason,'events':self.events,
             'state':self.state,'counts':self.counts(),'at_utc':datetime.now(timezone.utc).isoformat()}
        p=OUT/'journal'/f'{self.seq:08d}.json';assert not p.exists()
        atomic_json(p,obj);digest=sha(p)
        atomic_json(OUT/'manifest.json',{'schema':'p196-r13-physical-delta-head-v1',
            'sequence':self.seq,'head_sha256':digest,
            'base_identity_sha256':self.identity_digest,
            'driver_sha256':self.driver_digest,'pins_sha256':self.pins_digest,
            'state':self.state,'counts':self.counts()})
        self.previous=digest;self.events=[]

    def replay(self):
        manifest=json.loads((OUT/'manifest.json').read_text())
        assert manifest['base_identity_sha256']==sha(ROOT/'identity_receipt.json')
        assert manifest['driver_sha256']==sha(Path(__file__))
        assert manifest['pins_sha256']==sha(ROOT/'driver_pins.json')
        for i in range(1,manifest['sequence']+1):
            p=OUT/'journal'/f'{i:08d}.json';row=json.loads(p.read_text())
            assert row['sequence']==i and row['previous_sha256']==self.previous
            for e in row['events']:self.apply_event(e)
            self.state=row['state'];self.counters=self.state['counters']
            assert row['counts']==self.counts()
            self.seq=i;self.previous=sha(p)
        assert self.previous==manifest['head_sha256']
        assert self.state==manifest['state'] and self.counts()==manifest['counts']
        assert not (OUT/'journal'/f'{self.seq+1:08d}.json').exists(), 'Uncommitted journal exists; preserve for review'

    def check(self):
        if time.monotonic()>=self.deadline:raise Bound('ALGORITHM_WALL_BOUND')
        if len(self.graph.nodes)>=MAX_NODES:raise Bound('TOTAL_NODE_BOUND')
        if len(self.graph.edges)//EDGE.size>=MAX_EDGES:raise Bound('TOTAL_EDGE_BOUND')
        if self.state['new_completed']>=MAX_COMPLETED:raise Bound('NEW_COMPLETED_SOURCE_BOUND')
        if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024>=MEMORY_BYTES-16*1024*1024:
            raise Bound('MEMORY_RESERVE_BOUND')

    def primitives(self):
        self.helper=load_module('frozen_odd_center_primitives',ROOT/'primitives/explore_twelfth_odd_center.py')
        self.prefix=load_module('frozen_thirteen_prefix',ROOT/'primitives/explore_thirteenth_prefix_four.py')
        assert self.prefix.CLOCK==(0,1,0,0,1,0,0,0,1,1,0,0,0)
        def guarded(fn,counter):
            def call(*args):
                self.check();self.counters[counter]+=1
                return fn(*args)
            return call
        self.helper.physical.nexts=lru_cache(maxsize=2048)(guarded(
            self.helper.physical.nexts.__wrapped__,'primitive_nexts_calls'))
        self.helper.physical.feed=lru_cache(maxsize=8)(guarded(
            self.helper.physical.feed.__wrapped__,'primitive_feed_calls'))
        self.helper.finish_layer=lru_cache(maxsize=8)(guarded(
            self.helper.finish_layer.__wrapped__,'primitive_finish_calls'))
        self.helper.flush=guarded(self.helper.flush,'primitive_flush_calls')

    def remaining(self,tail_key,b):
        self.check();g=self.graph
        assert tail_key[-1]>=4, 'Earlier prefix inputs were restricted'
        old_id=g.old_index.get(tail_key)
        if old_id is not None and g.old_completed[old_id]:
            self.counters['old12_requests']+=1
            return g.old_out.get((old_id<<5)|b,b'')
        key=tail_key+bytes([b])
        if key in g.component_cache:
            self.counters['retained905_requests']+=1
            return g.component_cache[key]
        if key in self.cache_files:
            self.counters['new_cache_hits']+=1
            actual,answer=self.validate_cache(json.loads(self.cache_files[key].read_text()))
            assert actual==key
            return answer
        self.counters['new12_query_attempts']+=1
        ports,grammar=tuple_node(tail_key,12)
        answer=bytearray()
        for y,ts in self.helper.physical.feed(ports,b):
            ng=self.prefix.next_g(grammar,y)
            if ng is not None and ng<=6:
                assert len(answer)//14<4096
                answer.extend(node_key((ts,ng),12));answer.append(y)
        # Completed answers, including empty answers, become durable before use.
        data={'schema':'complete-original12-answer-v1','complete':True,
              'physical_binding':self.pins['physical_binding'],'key':key.hex(),
              'answer':answer.hex(),'answer_sha256':hashlib.sha256(answer).hexdigest(),
              'created_at_utc':datetime.now(timezone.utc).isoformat()}
        p=OUT/'cache'/(key.hex()+'.json');assert not p.exists()
        atomic_json(p,data)
        self.event({'op':'cache','key':key.hex(),'file':str(p.relative_to(OUT)),'sha256':sha(p)})
        self.counters['new12_queries_completed']+=1
        self.commit('complete_component_answer_before_consumption')
        return bytes(answer)

    def begin(self):
        g=self.graph;source=g.frontier[g.frontier_head]
        assert g.nodes[source][-1]>=4
        self.event({'op':'begin','source':source})
        self.state['active']={'source':source,'phase':'build','input_index':0,'branch_index':0,
            'children_file':None,'children_sha256':None,'children_count':0,
            'next_child':0,'centre':None}
        self.commit('begin_retained_unexpanded_source')

    def saved_children(self):
        a=self.state['active']
        if a['children_file'] is None:return bytearray()
        p=OUT/a['children_file'];assert sha(p)==a['children_sha256']
        data=bytearray(p.read_bytes())
        assert len(data)==a['children_count']*16 and len(data)//16<=MAX_CHILDREN
        return data

    def save_build(self,data,ai,bi,complete):
        a=self.state['active']
        p=OUT/'children'/f"source{a['source']}_sequence{self.seq+1}.bin"
        assert not p.exists()
        atomic_bytes(p,data)
        a.update({'input_index':ai,'branch_index':bi,'children_file':str(p.relative_to(OUT)),
            'children_sha256':sha(p),'children_count':len(data)//16,
            'phase':'apply' if complete else 'build'})
        self.commit('complete_children_before_assignment' if complete else 'partial_children_generation')

    def build(self):
        a=self.state['active'];assert a['phase']=='build'
        data=self.saved_children();source_key=self.graph.nodes[a['source']]
        ports,grammar=tuple_node(source_key,13);assert grammar>=4
        inputs=self.prefix.inputs(grammar);assert inputs==list(range(19))
        ai,bi=a['input_index'],a['branch_index']
        last_save=time.monotonic()
        try:
            while ai<len(inputs):
                self.check();x=inputs[ai]
                branches=self.helper.physical.nexts(ports[0],x)
                while bi<len(branches):
                    self.check();b,first=branches[bi]
                    answer=self.remaining(source_key[1:],b)
                    first_byte=node_key(((first,),0),1)[:1]
                    assert len(data)//16+len(answer)//14<=MAX_CHILDREN
                    for j in range(0,len(answer),14):
                        data.extend(first_byte+answer[j:j+13]+bytes([x,answer[j+13]]))
                    bi+=1
                    if time.monotonic()-last_save>=1:
                        self.save_build(data,ai,bi,False);last_save=time.monotonic()
                ai+=1;bi=0
            self.save_build(data,ai,bi,True)
        except Bound:
            self.save_build(data,ai,bi,False)
            raise

    def finish_centre(self):
        a=self.state['active'];job=a['centre']
        if job is None:return
        node=job['node'];ports,grammar=tuple_node(self.graph.nodes[node],13)
        assert grammar==6 and not self.graph.closure_done[node]
        while job['next_digit']<10:
            self.check();digit=job['next_digit']
            closes=((11,11),0) in self.helper.flush(ports,(),2*digit)
            mask=job['mask']|((1<<digit) if closes else 0)
            self.counters['centre_digit_checks']+=1
            job.update({'next_digit':digit+1,'mask':mask})
            self.event({'op':'centre','node':node,'mask':mask,'done':digit==9})
            if digit==9:a['centre']=None
            self.commit('completed_original_centre_digit')

    def apply_children(self):
        a=self.state['active'];assert a['phase']=='apply'
        data=self.saved_children();source=a['source']
        self.finish_centre()
        while a['next_child']<a['children_count']:
            self.check();offset=16*a['next_child']
            key=bytes(data[offset:offset+14]);x,y=data[offset+14:offset+16]
            decode_node(key,13)
            created=key not in self.graph.index
            target=len(self.graph.nodes) if created else self.graph.index[key]
            event={'op':'edge','source':source,'target':target,'input':x,'output':y,
                   'created':created}
            if created:event['key']=key.hex()
            self.event(event)
            a['next_child']+=1
            if created and key[-1]==6:
                a['centre']={'node':target,'next_digit':0,'mask':0}
            # A new node, edge, child cursor and initial centre job commit together.
            self.commit('physical_child_and_optional_centre_start')
            self.finish_centre()
        assert a['centre'] is None
        self.event({'op':'complete','source':source})
        self.state['new_completed']+=1;self.state['active']=None
        self.commit('source_fully_completed')

    def run(self):
        self.started=time.monotonic();self.deadline=self.started+MAX_SECONDS
        self.state['status']='RUNNING'
        self.commit('bounded_window_started')
        self.primitives()
        try:
            while True:
                if self.state['active'] is None and self.graph.frontier_head==len(self.graph.frontier):
                    self.state['status']='FULL_PHYSICAL_GRAPH_CLOSED';break
                self.check()
                if self.state['active'] is None:self.begin()
                if self.state['active']['phase']=='build':self.build()
                self.apply_children()
        except Bound as e:
            self.state['status']=str(e)
        self.commit('bounded_window_stopped')
        report={'schema':'p196-r13-compact-physical-window-v1',
            'status':self.state['status'],'algorithm_seconds':time.monotonic()-self.started,
            'limits':{'newly_completed_sources':MAX_COMPLETED,'total_nodes':MAX_NODES,
                'total_edges':MAX_EDGES,'algorithm_seconds':MAX_SECONDS,
                'address_space_bytes':MEMORY_BYTES,'pure_cache_sizes':[2048,8,8]},
            'counts':self.counts(),'newly_completed_sources':self.state['new_completed'],
            'pending':self.state['active'],'counters':self.counters,
            'closing_nodes':[{'node':i,'digits':[d for d in range(10) if m&(1<<d)]}
                for i,m in enumerate(self.graph.closure_masks) if m],
            'unfinished_centres':[i for i,v in enumerate(self.graph.closure_done) if not v],
            'physical_graph_closed':self.state['status']=='FULL_PHYSICAL_GRAPH_CLOSED',
            'peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
            'journal_head_sequence':self.seq,'journal_head_sha256':self.previous,
            'recovered_complete_orphan_cache_files':self.orphan_cache,
            'initial_retained_completed13':117026,'initial_retained_complete12_cache':905,
            'retained_completed13_sources_reexpanded':0,'retained_completed12_sources_requeried':0,
            'initial_source':EXPECTED_FIRST,'physical_specification':self.pins['lean_specification'],
            'old_cap24_unretained_progress':'UNKNOWN_NOT_CLAIMED_UNREPEATED',
            'augmented_tuple_states_created':0,'inverse_queries':0,'numeric_orbit_evaluations':0,
            'native_processes':0,'actual196_membership_claimed':False,
            'mathematical_acceptance_claimed':False}
        atomic_json(OUT/'report.json',report)
        return report

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--execute',action='store_true')
    parser.add_argument('--resume',action='store_true')
    args=parser.parse_args()
    assert args.execute,'No physical work without explicit --execute'
    memory_limit()
    engine=Engine(args.resume)
    process_path=OUT/f'process_after_sequence{engine.seq:08d}_pid{os.getpid()}.json'
    assert not process_path.exists(), 'Preserve previous process provenance'
    atomic_json(process_path,{'requested_at_utc':datetime.now(timezone.utc).isoformat(),
        'pid':os.getpid(),'cwd':os.getcwd(),'driver_sha256':sha(Path(__file__)),
        'identity_receipt_sha256':sha(ROOT/'identity_receipt.json'),'resume':args.resume})
    try:
        print(json.dumps(engine.run(),indent=2))
    except (MemoryError,OSError) as e:
        # Do not certify an in-memory mutation after an allocation or I/O failure.
        # The last manifest remains the sole committed replay boundary.
        atomic_json(OUT/'interrupted_exception.json',{
            'type':type(e).__name__,'message':str(e),'new_uncommitted_progress':'UNKNOWN',
            'last_committed_manifest_sha256':sha(OUT/'manifest.json') if (OUT/'manifest.json').exists() else None,
            'native_processes':0})
        raise

if __name__=='__main__':
    main()
