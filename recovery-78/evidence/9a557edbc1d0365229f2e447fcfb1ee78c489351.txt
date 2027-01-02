#!/usr/bin/env python3
"""Retained-input continuation with disjoint, bounded native-tree partitions."""
import argparse,base64,hashlib,importlib.util,json,os,resource,zlib
from pathlib import Path
D=Path(__file__).resolve().parent
OLD=dict(bytes=23445,git_blob='e9fa66259a3dc493b1b65e069cee7fb2b1d3c00e',sha256='c659ac165cb615d08ce9ed29060b7a4da9e67794df349910d595c399f2959598')
old_raw=(D/'antecedent/collect.py').read_bytes()
if len(old_raw)!=OLD['bytes'] or hashlib.sha256(old_raw).hexdigest()!=OLD['sha256']:raise ValueError('Literal antecedent before import')
spec=importlib.util.spec_from_file_location('original_finite_collector',D/'antecedent/collect.py')
C=importlib.util.module_from_spec(spec);spec.loader.exec_module(C)
C.require(C.pin(old_raw)==OLD,'Whole original collector')
PROFILE=dict(schema='p196.latest663.disjoint-native-partitions.v1',directory_depth=3,paths_per_partition=200000,
 raw_part_bytes=524288,checkpoint_edges=25,complete_root_required=True,complete_native_provider_equality=True,
 aggregate_count='exact_partition_sum_and_every_native_edge_delta',aggregate_inventory_bytes='both_complete_native_streams_within_original_git_stdout_at_every_edge')

def checked_file(root,name,identity):
    C.safe_path(name);root=Path(root).resolve();p=root/name
    C.require(p.is_file() and not p.is_symlink() and root in p.resolve().parents,'Ordinary retained control file')
    raw=p.read_bytes();C.require(len(raw)<=C.LIMITS['file_bytes'] and C.pin(raw)==identity,'Exact retained file');return raw

def partition(path):
    parts=C.safe_path(path).split('/')
    return ('/'.join(parts[:3]),'/'.join(parts[3:])) if len(parts)>3 else ('',path)

def typed_row(r):
    C.require(set(r)=={'mode','type','git_blob','bytes'} and r['mode'] in ('100644','100755') and r['type']=='blob'
      and isinstance(r['git_blob'],str) and C.SHA.fullmatch(r['git_blob']) and type(r['bytes']) is int and r['bytes']>=0,'Exact ordinary typed leaf')

def row_stream_bytes(path,row):
    n=len(path.encode());return 54+n,55+max(7,len(str(row['bytes'])))+n

def chunks(raw):
    C.require(len(raw)<=C.LIMITS['git_stdout'] and (raw==b'' or raw.endswith(b'\0')),'Bounded complete native inventory stream')
    offset=0;start=0
    while offset<len(raw):
        end=raw.index(b'\0',offset)+1
        C.require(end-offset<=C.LIMITS['pack_bytes'],'Bounded whole native inventory row')
        if end-start>C.LIMITS['pack_bytes']:yield raw[start:offset];start=offset
        offset=end
    if start<len(raw):yield raw[start:]

def partitioned_inventory(raw,sized):
    buckets={}
    for piece in chunks(raw):
        for path,row in C.parse_inventory(piece,sized).items():
            prefix,local=partition(path);bucket=buckets.setdefault(prefix,{})
            C.require(local not in bucket,'No duplicate leaf across parts');bucket[local]=row
            C.require(len(bucket)<=C.LIMITS['inventory_paths'],'Original path guard in every semantic partition')
    return buckets

class Forest:
    """Literal NativeTree and its unchanged path guard operate on each disjoint cone."""
    def __init__(self,buckets):
        self.parts={}
        for prefix,rows in buckets.items():
            C.require(prefix=='' or len(C.safe_path(prefix).split('/'))==3,'Fixed-depth partition prefix')
            C.require(len(rows)<=C.LIMITS['inventory_paths'],'Original partition path bound')
            for local,row in rows.items():
                C.require(partition((prefix+'/' if prefix else '')+C.safe_path(local))==(prefix,local),'Exact nonoverlapping membership');typed_row(row)
            if rows or prefix=='':self.parts[prefix]=C.NativeTree(rows)
        if '' not in self.parts:self.parts['']=C.NativeTree({})
        sizes=[row_stream_bytes(p,r) for p,r in self.rows()]
        self.stream_bytes=[sum(x[i] for x in sizes) for i in (0,1)]
        C.require(all(n<=C.LIMITS['git_stdout'] for n in self.stream_bytes),'Both aggregate native streams retain original byte bound')
        self.frame()
    @classmethod
    def from_rows(cls,rows):
        buckets={}
        for path,row in rows.items():
            prefix,local=partition(path);bucket=buckets.setdefault(prefix,{})
            C.require(local not in bucket,'Distinct full leaf domain');bucket[local]=row
        return cls(buckets)
    def frame(self):
        dirs={'':{}}
        def add(path,value):
            parent,_,name=path.rpartition('/')
            C.require(name not in dirs.setdefault(parent,{}),'No shallow leaf or cone collision');dirs[parent][name]=value
            while parent:parent=parent.rpartition('/')[0];dirs.setdefault(parent,{})
        for path,row in self.parts[''].rows.items():add(path,(row['mode'],'blob',row['git_blob']))
        for prefix,part in self.parts.items():
            if prefix:C.require(part.rows,'No empty cone');add(prefix,('040000','tree',part.ids['']))
        self.frame_ids={};self.frame_raw={}
        for path in sorted(dirs,key=lambda p:(-p.count('/'),-len(p),p)):
            es=dirs[path];names=sorted(es,key=lambda n:n.encode()+(b'/' if es[n][1]=='tree' else b'\0'))
            raw=b''.join(es[n][0].lstrip('0').encode()+b' '+n.encode()+b'\0'+bytes.fromhex(es[n][2]) for n in names)
            sha=C.object_id('tree',raw);self.frame_ids[path]=sha;self.frame_raw[sha]=raw
            if path:
                parent,_,name=path.rpartition('/');C.require(name not in dirs[parent],'No framed leaf/directory collision');dirs[parent][name]=('040000','tree',sha)
    @property
    def root(self):return self.frame_ids['']
    @property
    def count(self):return sum(len(p.rows) for p in self.parts.values())
    def row(self,path):
        prefix,local=partition(path);p=self.parts.get(prefix);return None if p is None else p.rows.get(local)
    def ids(self):
        result=dict(self.frame_ids)
        for prefix,part in self.parts.items():
            if prefix:
                for path,sha in part.ids.items():result[prefix+('/'+path if path else '')]=sha
        return result
    def native(self,path):
        names=path.split('/') if path else []
        if len(names)>=3:
            part=self.parts.get('/'.join(names[:3]));sha=None if part is None else part.ids.get('/'.join(names[3:]))
            return None if sha is None else (sha,part.raw[sha])
        sha=self.frame_ids.get(path);return None if sha is None else (sha,self.frame_raw[sha])
    def rows(self):
        for prefix,part in self.parts.items():
            for local,row in part.rows.items():yield (prefix+'/' if prefix else '')+local,row
    def equals(self,other):return set(self.parts)==set(other.parts) and all(self.parts[p].rows==other.parts[p].rows for p in self.parts)
    def manifest(self):return [dict(prefix=p,files=len(t.rows),root=t.ids[''] if p else None) for p,t in sorted(self.parts.items())]

    def apply(self,operations,inverse=False):
        selected=set();groups={};changed={''};stream_bytes=self.stream_bytes.copy()
        for op in operations:
            path=C.safe_path(op['path']);C.require(path not in selected,'No duplicate chronological operation');selected.add(path)
            before,after=(op['after'],op['before']) if inverse else (op['before'],op['after'])
            for row in (op['before'],op['after']):
                if row is not None:typed_row(row)
            C.require((op['kind']=='A' and op['before'] is None and op['after'] is not None) or
              (op['kind']=='D' and op['before'] is not None and op['after'] is None) or
              (op['kind']=='M' and op['before'] is not None and op['after'] is not None and op['before']!=op['after']),'Exact operation kind')
            C.require(self.row(path)==before,'Exact complete partitioned leaf preimage')
            for row,sign in ((before,-1),(after,1)):
                if row is not None:
                    for i,n in enumerate(row_stream_bytes(path,row)):stream_bytes[i]+=sign*n
            prefix,local=partition(path);groups.setdefault(prefix,[]).append({**op,'path':local})
            parent=path.rpartition('/')[0]
            while True:
                changed.add(parent)
                if not parent:break
                parent=parent.rpartition('/')[0]
        C.require(all(0<=n<=C.LIMITS['git_stdout'] for n in stream_bytes),'Both complete native streams bounded throughout history')
        for prefix,ops in groups.items():
            if prefix not in self.parts:self.parts[prefix]=C.NativeTree({})
            part=self.parts[prefix];part.apply(ops,inverse)
            C.require(len(part.rows)<=C.LIMITS['inventory_paths'],'Literal original partition guard after apply')
            if prefix and not part.rows:del self.parts[prefix]
        self.stream_bytes=stream_bytes;self.frame();return sorted(changed)

def stream_rows(rows,sized):
    for path in sorted(rows,key=lambda p:p.encode()):
        r=rows[path]
        yield (r['mode']+' blob '+r['git_blob']+(' '+str(r['bytes']).rjust(7) if sized else '')+'\t'+path).encode()+b'\0'

def deliver_bytes(delivery,stem,raw):
    parts=[]
    for i,start in enumerate(range(0,len(raw),C.LIMITS['pack_bytes'])):
        piece=raw[start:start+C.LIMITS['pack_bytes']];name=f'{stem}/{i:04}.bin'
        parts.append(dict(path=name,offset=start,**delivery.write(name,piece)))
    return dict(whole=C.pin(raw),parts=parts,complete=True)

def inflate_exact(compressed,expected):
    C.require(type(expected['bytes']) is int and 0<=expected['bytes']<=C.LIMITS['file_bytes'],'Bounded exact decoded inventory length')
    decoder=zlib.decompressobj(16+zlib.MAX_WBITS);raw=decoder.decompress(compressed,expected['bytes']+1)
    C.require(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail and C.pin(raw)==expected,'Exact bounded single-member gzip inverse')
    return raw

def restore_seed(root,seed_raw,expected_seed):
    C.require(C.pin(seed_raw)==expected_seed,'Whole separately selected retained seed');seed=C.strict(seed_raw)
    C.require(seed['schema']=='p196.latest663.retained-failed-run-seed.v1' and seed['previous_run']==dict(id=53264341051,attempt=1,
      head='13e9fa824e1b33dd0bea6825212501d8adc8260b',status='FAILED_TARGET_INVENTORY_BOUND',artifact_id=18451284591)
      and seed['original_Actions_requests']==0,'Exact closed prior failed run')
    for name,p in seed['predecessor_files'].items():checked_file(root,name,p)
    fixed={name:checked_file(root,name,p) for name,p in seed['fixed_files'].items()}
    custody=C.strict(fixed['seed/custody.json'])
    C.require(C.pin(fixed['seed/custody.json'])==seed['custody'] and custody['artifact_id']==18451284591 and custody['member_count']==10
      and custody['original_GitHub_archive_requests']==1 and custody['signed_materialization_requests']==1 and custody['automatic_retries']==0,'Exact closed original custody')
    C.require({x['path']:x for x in custody['members']}==seed['original_members'],'Exact original ten-member domain')
    selected={'seed/original-root.json':'payload/Root_binding.json','seed/native-commits.jsonl':'payload/native-commits/0000.jsonl','seed/failure.stderr':'run.stderr','seed/tests.stderr':'tests.stderr'}
    for local,original in selected.items():C.require(C.pin(fixed[local])==seed['original_members'][original]['identity'],'Exact retained original '+original)
    wanted=seed['base'];C.require(wanted['raw_inventory']['bytes']<=C.LIMITS['file_bytes'],'Original decoded seed file bound')
    compressed=bytearray()
    for part in wanted['parts']:
        raw=checked_file(root,part['path'],part['file']);C.require(raw.endswith(b'\n') and raw.count(b'\n')==1,'Canonical base64 part')
        piece=base64.b64decode(raw[:-1],validate=True)
        C.require(len(piece)<=C.LIMITS['pack_bytes'] and C.pin(piece)==part['raw'] and part['offset']==len(compressed),'Ordered complete compressed seed part')
        compressed.extend(piece)
    C.require(C.pin(compressed)==wanted['compressed'],'Whole compressed seed identity')
    inventory_raw=inflate_exact(bytes(compressed),wanted['raw_inventory'])
    C.require(C.pin(inventory_raw)==seed['original_members']['payload/base/inventory.json']['identity'],'Exact original base member inverse')
    inventory=C.strict(inventory_raw);forest=Forest.from_rows(inventory)
    C.require(forest.count==wanted['files']==192818 and forest.root==wanted['tree']==C.BASE_TREE and wanted['commit']==C.BASE,'Exact retained full base and root')
    for sized,path in [(False,'payload/base/plain.bin'),(True,'payload/base/sized.bin')]:
        C.require(C.pin(b''.join(stream_rows(inventory,sized)))==seed['original_members'][path]['identity'],'Complete original raw-stream inverse')
    C.require(fixed['seed/failure.stderr'].endswith(b'ValueError: Finite observed inventory bound\n'),'Old failed outcome remains failed')
    C.require(b'Ran 16 tests in 0.436s\n\nOK\n' in fixed['seed/tests.stderr'] and fixed['seed/tests.stderr'].count(b' ... ok\n')==16,'Prior actual sixteen fixtures')
    commits=[C.strict(line) for line in fixed['seed/native-commits.jsonl'].splitlines()]
    metadata_raw=checked_file(root,'antecedent/metadata.json',seed['predecessor_files']['antecedent/metadata.json'])
    rows=C.metadata_rows(metadata_raw,C.BASE,C.BASE_TREE,C.TARGET,C.TARGET_TREE,C.COMMITS)
    C.require(len(commits)==seed['native_commits']['count']==664,'Complete retained native commit count')
    for i,r in enumerate(commits):
        C.require(C.native_commit(r['sha'],base64.b64decode(r['raw_base64'],validate=True))==r,'Whole retained native commit')
        if i:C.require({k:r[k] for k in ('sha','tree','parents')}==rows[i-1],'Retained ordered native metadata')
    C.require(commits[0]['sha']==C.BASE and commits[0]['tree']==C.BASE_TREE,'Retained native base correspondence')
    return seed,inventory_raw,inventory,forest,commits,rows,fixed

def complete_target(source,commit,expected_tree,delivery):
    plain=C.git(source,['ls-tree','-r','-z','--full-tree',commit])
    sized=C.git(source,['ls-tree','-r','-z','-l','--full-tree',commit])
    raw_delivery=dict(plain=deliver_bytes(delivery,'target/plain',plain),sized=deliver_bytes(delivery,'target/sized',sized))
    delivery.write('target/observed-streams.json',C.encoded(dict(status='OBSERVED_COMPLETE_STREAMS_PENDING_TYPED_ROOT_VALIDATION',commit=commit,raw_streams=raw_delivery)))
    a=partitioned_inventory(plain,False);b=partitioned_inventory(sized,True)
    C.require(set(a)==set(b),'Same complete native partition domains')
    for prefix in a:
        C.require(a[prefix]=={p:{k:r[k] for k in ('mode','type','git_blob')} for p,r in b[prefix].items()},'Both complete native streams agree in every partition')
    forest=Forest(b);C.require(forest.root==expected_tree,'Complete partitioned native inventory root')
    C.require(forest.stream_bytes==[len(plain),len(sized)],'Both whole native stream lengths match exact typed partition sum')
    inventory_parts=delivery.packs('target/typed-leaves',(dict(path=p,leaf=r) for p,r in sorted(forest.rows())))
    manifest=dict(schema='p196.latest663.partitioned-target-inventory.v1',commit=commit,tree=expected_tree,files=forest.count,
      partitions=forest.manifest(),stream_bytes=forest.stream_bytes,raw_streams=raw_delivery,typed_leaf_parts=inventory_parts,profile=PROFILE,all_partitions_complete=True)
    delivery.write('target/manifest.json',C.encoded(manifest));return forest

def provider_candidates(forest,paths):
    out={}
    for path in paths:
        value=forest.native(path)
        if value is None:continue
        sha,raw=value
        C.require(C.object_id('tree',raw)==sha and (sha not in out or out[sha]==raw),'Exact reconstructed native provider')
        out[sha]=raw
    return out

def close_providers(source,wanted,seen,delivery,stem):
    for sha,raw in wanted.items():C.require(sha not in seen or seen[sha]==raw,'Native provider identity consistency')
    ids=sorted(set(wanted)-seen.keys());records=[]
    for start in range(0,len(ids),256):
        subset=ids[start:start+256]
        for sha,raw in zip(subset,C.batch_objects(source,subset,'tree')):
            C.require(raw==wanted[sha],'Whole actual native directory body equality')
            records.append(dict(sha=sha,bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),raw_base64=base64.b64encode(raw).decode()))
            seen[sha]=raw
    return delivery.packs(stem,records)

def changed_ancestors(operations):
    result={''}
    for op in operations:
        path=op['path'].rpartition('/')[0]
        while True:
            result.add(path)
            if not path:break
            path=path.rpartition('/')[0]
    return sorted(result)

def authenticated_diff(source,before,after,cache):
    raw=C.git(source,['diff-tree','--raw','-z','--no-renames','--no-commit-id','-r','--abbrev=40',before,after])
    fields=raw.split(b'\0')[:-1] if raw else [];C.require(len(fields)%2==0,'Whole raw diff pair domain')
    wanted=[]
    for header in fields[::2]:
        tokens=header.split();C.require(len(tokens)==5,'Exact raw header before size lookup')
        for value in tokens[2:4]:
            C.require(C.SHA.fullmatch(value.decode()),'Exact raw native blob selector')
            if value!=b'0'*40:wanted.append(value.decode())
    C.sizes(source,wanted,cache);return raw,C.parse_diff(raw,cache)

def collect_partitioned(source,rows,commits,base_inventory,current,base,base_tree,target,target_tree,delivery,batch_edges=25):
    C.require(type(batch_edges) is int and 1<=batch_edges<=PROFILE['checkpoint_edges'],'Bounded native checkpoint batch')
    C.require(current.root==base_tree and len(commits)==len(rows)+1 and commits[0]['sha']==base,'Exact retained starting scope')
    for expected,actual in zip(rows,commits[1:]):C.require(expected=={k:actual[k] for k in ('sha','tree','parents')},'Every retained commit bound to exact metadata')
    observed=C.git(source,['rev-list','--reverse','--topo-order',base+'..'+target]).decode().splitlines()
    C.require(observed==[r['sha'] for r in rows],'Complete finite native ancestry remains exact')
    endpoint=complete_target(source,target,target_tree,delivery)
    cache={r['git_blob']:r['bytes'] for r in base_inventory.values()}
    for path,r in endpoint.rows():
        C.require(r['git_blob'] not in cache or cache[r['git_blob']]==r['bytes'],'Exact consistent endpoint blob sizes');cache[r['git_blob']]=r['bytes']
    seen={};wanted=provider_candidates(current,current.ids())
    for sha,raw in provider_candidates(endpoint,endpoint.ids()).items():
        C.require(sha not in wanted or wanted[sha]==raw,'Both endpoint provider identities agree');wanted[sha]=raw
    close_providers(source,wanted,seen,delivery,'native-trees/endpoints')
    base_partitions=len(current.parts)
    previous=base;previous_tree=base_tree;totals={'A':0,'M':0,'D':0};all_paths=set();all_versions=set();lexical=[]
    edge_batch=[];diff_batch=[];need={};closed=0;checkpoint_pins=[];max_partition=max(len(x.rows) for x in current.parts.values())
    for number,row in enumerate(rows,1):
        raw,ops=authenticated_diff(source,previous,row['sha'],cache);changed=changed_ancestors(ops)
        before_dirs={p:(current.native(p) or (None,None))[0] for p in changed};before_count=current.count
        C.require(current.apply(ops)==changed and current.root==row['tree'],'Every full partitioned forward native root')
        after_dirs={p:(current.native(p) or (None,None))[0] for p in changed};after_count=current.count
        C.require(after_count==before_count+sum(o['kind']=='A' for o in ops)-sum(o['kind']=='D' for o in ops),'Exact aggregate count from authenticated native edge')
        for sha,body in provider_candidates(current,changed).items():
            C.require(sha not in need or need[sha]==body,'Batch native body consistency');need[sha]=body
        current.apply(ops,True);C.require(current.root==previous_tree and current.count==before_count,'Every complete inverse root and count')
        current.apply(ops);C.require(current.root==row['tree'] and current.count==after_count,'Exact forward reapplication')
        max_partition=max(max_partition,max(len(x.rows) for x in current.parts.values()))
        edge_batch.append(dict(edge=number,before=dict(commit=previous,tree=previous_tree,files=before_count),after=dict(commit=row['sha'],tree=row['tree'],files=after_count),operations=ops,
          directories=[dict(path=p,before=before_dirs[p],after=after_dirs[p]) for p in changed],raw_diff=C.pin(raw),inverse_checked=True))
        diff_batch.append(dict(edge=number,identity=C.pin(raw),raw_base64=base64.b64encode(raw).decode()))
        for op in ops:
            totals[op['kind']]+=1;all_paths.add(op['path'])
            for side in ('before','after'):
                if op[side] is not None:
                    q=op[side];all_versions.add((op['path'],q['mode'],q['git_blob'],q['bytes']))
            if op['path'].startswith('lean/') or 'registry' in op['path'].lower():lexical.append(dict(edge=number,commit=row['sha'],operation=op))
        previous=row['sha'];previous_tree=row['tree']
        if number%batch_edges==0 or number==len(rows):
            stem=f'batch-{number:04}';providers=close_providers(source,need,seen,delivery,'native-trees/'+stem)
            for edge in edge_batch:
                C.require(all(d[side] is None or d[side] in seen for d in edge['directories'] for side in ('before','after')),'Every checkpoint directory side has a whole actual provider')
            edge_parts=delivery.packs('edges/'+stem,edge_batch);diff_parts=delivery.packs('raw-diffs/'+stem,diff_batch)
            checkpoint=dict(schema='p196.latest663.closed-partitioned-history-checkpoint.v1',closed_range=[closed+1,number],current=dict(commit=previous,tree=current.root,files=current.count,stream_bytes=current.stream_bytes),
              previous_checkpoint=checkpoint_pins[-1] if checkpoint_pins else None,edge_parts=edge_parts,raw_diff_parts=diff_parts,new_native_parts=providers,native_provider_count=len(seen),
              partitions=current.manifest(),all_forward_inverse_roots=True,all_changed_native_sides_verified=True)
            name=f'checkpoints/{number:04}.json';cp=delivery.write(name,C.encoded(checkpoint));checkpoint_pins.append(dict(path=name,identity=cp))
            closed=number;edge_batch.clear();diff_batch.clear();need.clear()
            print(json.dumps(dict(event='CLOSED_PARTITIONED_NATIVE_EDGES',edges=number,files=current.count,checkpoint=cp)),flush=True)
    C.require(closed==len(rows) and current.equals(endpoint) and current.root==target_tree,'Full chronological transition domain equals complete target inventory')
    endpoint_map=dict(endpoint.rows());changes=[]
    for path in sorted(set(base_inventory)|set(endpoint_map)):
        before=base_inventory.get(path);after=endpoint_map.get(path)
        if before!=after:changes.append(dict(path=path,kind='A' if before is None else 'D' if after is None else 'M',before=before,after=after))
    delivery.packs('endpoint-changes',changes);delivery.packs('lean-and-registry-events',lexical)
    delivery.packs('typed-blob-sizes',(dict(git_blob=h,bytes=n) for h,n in sorted(cache.items())))
    return dict(edges=closed,native_commits=len(commits),native_trees=len(seen),base_files=len(base_inventory),target_files=endpoint.count,
      base_partitions=base_partitions,target_partitions=len(endpoint.parts),maximum_partition_paths=max_partition,
      operations=totals,changed_paths=len(all_paths),path_versions=len(all_versions),endpoint_operations=len(changes),lexical_lean_and_registry_events=len(lexical),
      complete_base_tree=base_tree,complete_target_tree=target_tree,all_forward_inverse_roots=True,all_actual_native_providers=True,
      native_blob_bodies_acquired=False,retained_commit_bodies_reacquired=False,retained_base_inventory_reacquired=False,closed_checkpoints=checkpoint_pins)

def validate_binding(raw,sha256,interface):
    C.require(hashlib.sha256(raw).hexdigest()==sha256,'Externally selected genuine Root binding')
    r=C.strict(raw)
    C.require(r['schema']=='p196.latest663.Root-partitioned-continuation.v1' and r['status']=='ROOT_SELECTED_EXPLICIT_PARTITIONED_HISTORY','Exact Root continuation scope')
    C.require(r['interval']==dict(base=C.BASE,base_tree=C.BASE_TREE,target=C.TARGET,target_tree=C.TARGET_TREE,commits=C.COMMITS),'Only exact frozen663 interval')
    C.require(C.encoded(r['limits'])==C.encoded(C.LIMITS) and C.encoded(r['partition_profile'])==C.encoded(PROFILE) and r['explicit_partitioned_inventory_selection'] is True,'Explicit partition profile with unchanged byte/process bounds')
    C.require(type(r['expected_run_number']) is int and r['expected_run_number']==1 and type(r['expected_attempt']) is int and r['expected_attempt']==1,'First separately named continuation run only')
    C.require(C.encoded(r['previous_failed_run'])==C.encoded(dict(id=53264341051,attempt=1,head='13e9fa824e1b33dd0bea6825212501d8adc8260b',artifact_id=18451284591,status='FAILED_TARGET_INVENTORY_BOUND')),'Exact failed predecessor remains explicit')
    C.require(type(r['original_Actions_requests']) is int and r['original_Actions_requests']==0 and r['source_mutations'] is False and r['ref_mutations'] is False and r['mathematical_acceptance'] is None,'Read-only evidence continuation only')
    parents=r['expected_ci_parents']
    C.require(isinstance(parents,list) and len(parents)==1 and isinstance(parents[0],str) and C.SHA.fullmatch(parents[0]),'One exact existing CI parent')
    C.require(r['collector']==C.pin(Path(__file__).read_bytes()) and r['collector']==interface['files'][interface['collector_path']],'Exact current continuation source')
    C.require(r['seed']==interface['files'][interface['seed_path']],'Exact retained failed-run seed selection')
    return r

def main():
    p=argparse.ArgumentParser()
    for flag in ('source','ci','binding','binding-sha256','output'):p.add_argument('--'+flag,required=True)
    args=p.parse_args()
    for kind,key in [(resource.RLIMIT_AS,'address_space'),(resource.RLIMIT_STACK,'stack'),(resource.RLIMIT_CPU,'cpu_seconds')]:resource.setrlimit(kind,(C.LIMITS[key],C.LIMITS[key]))
    interface_raw=(D/'INTERFACE.json').read_bytes();interface=C.strict(interface_raw)
    binding_raw=Path(args.binding).read_bytes();binding=validate_binding(binding_raw,args.binding_sha256,interface)
    C.require(binding['interface']==C.pin(interface_raw),'Whole externally reviewed caller interface')
    source=Path(args.source).resolve();ci=Path(args.ci).resolve();out=Path(args.output).resolve()
    C.require(source!=ci and source not in ci.parents and ci not in source.parents and out!=source and source not in out.parents and out!=ci and ci not in out.parents,'Disjoint source, controls and evidence')
    for name,identity in interface['files'].items():checked_file(ci,name,identity)
    C.require(os.environ.get('GITHUB_REPOSITORY')=='taco-jpg/p196-algorithm' and os.environ.get('GITHUB_REF')=='refs/heads/organization/synthetic-migration-fixtures-01'
      and os.environ.get('GITHUB_RUN_NUMBER')=='1' and os.environ.get('GITHUB_RUN_ATTEMPT')=='1','Exact existing branch and first new attempt')
    before=C.observe(source);ci_before=C.observe(ci)
    C.require(before['commit']==C.TARGET and before['tree']==C.TARGET_TREE,'Exact frozen source checkout')
    C.require(ci_before['commit']==os.environ.get('GITHUB_SHA'),'Actual executing CI identity')
    ci_native=C.native_commit(ci_before['commit'],C.git(ci,['cat-file','commit','HEAD']))
    C.require(ci_native['parents']==binding['expected_ci_parents'],'Literal executing parent headers')
    seed_raw=(D/'SEED.json').read_bytes()
    seed,inventory_raw,inventory,current,commits,rows,fixed=restore_seed(D,seed_raw,binding['seed'])
    delivery=C.Delivery(out)
    delivery.write('Root_binding.json',binding_raw);delivery.write('retained_seed.json',seed_raw)
    for name,raw in fixed.items():delivery.write('retained/'+name.split('/',1)[1],raw)
    delivery.write('selected_metadata.json',(D/'antecedent/metadata.json').read_bytes())
    delivery.write('base/inventory.json',inventory_raw)
    base_streams={}
    for sized,name in [(False,'plain'),(True,'sized')]:base_streams[name]=deliver_bytes(delivery,'base/'+name,b''.join(stream_rows(inventory,sized)))
    delivery.write('base/manifest.json',C.encoded(dict(commit=C.BASE,tree=C.BASE_TREE,files=current.count,partitions=current.manifest(),raw_streams=base_streams,retained_run=seed['previous_run'])))
    counts=collect_partitioned(source,rows,commits,inventory,current,C.BASE,C.BASE_TREE,C.TARGET,C.TARGET_TREE,delivery)
    after=C.observe(source);ci_after=C.observe(ci)
    C.require(before==after and ci_before==ci_after,'Both source and controls remain unchanged')
    receipt=dict(schema='p196.latest663.complete-partitioned-native-history-receipt.v1',status='PASS_COMPLETE_PARTITIONED_NATIVE_HISTORY',Root_binding=C.pin(binding_raw),collector=binding['collector'],seed=binding['seed'],
      interface=C.pin(interface_raw),limits=C.LIMITS,partition_profile=PROFILE,previous_failed_run=binding['previous_failed_run'],run_id=int(os.environ['GITHUB_RUN_ID']),run_number=1,attempt=1,job=os.environ['GITHUB_JOB'],
      source_before=before,source_after=after,ci_before=ci_before,ci_after=ci_after,counts=counts,outputs=delivery.outputs.copy(),output_bytes=delivery.total,
      original_Actions_requests=0,source_mutations=False,ref_mutations=False,current_Lean_acceptance=None,manifest_admission=False)
    rp=delivery.write('receipt.json',C.encoded(receipt))
    print(json.dumps(dict(status=receipt['status'],receipt=rp,edges=counts['edges'],target_files=counts['target_files'],partitions=counts['target_partitions'],evidence_files=len(delivery.outputs),evidence_bytes=delivery.total)),flush=True)

if __name__=='__main__':main()
