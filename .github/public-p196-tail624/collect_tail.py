#!/usr/bin/env python3
"""A distinct finite native interval, using the literal partition engine."""
import argparse,base64,hashlib,importlib.util,json,os,re,resource
from pathlib import Path
D=Path(__file__).resolve().parent
OLD_PATH=D.parent/'public-p196-latest663-partitioned'/'resume.py'
OLD={"bytes":29729,"sha256":"fe1822676458cc26ccedc125936ff2b3afa5bced8fb3e6fd6c0f596577daf09d","git_blob":"9a557edbc1d0365229f2e447fcfb1ee78c489351"}
old_raw=OLD_PATH.read_bytes()
if len(old_raw)!=OLD['bytes'] or hashlib.sha256(old_raw).hexdigest()!=OLD['sha256']:raise ValueError('Literal partition engine before import')
spec=importlib.util.spec_from_file_location('retained_partition_engine',OLD_PATH)
R=importlib.util.module_from_spec(spec);spec.loader.exec_module(R);C=R.C
C.require(C.pin(old_raw)==OLD,'Whole literal partition engine')
INTERVAL={"base":"c5618937904040b9c93fa60519789bd2e1f90ee3","base_tree":"d0344caa1851071cf5420af50a584087baab7bb3","target":"4ef1c00a20462e076a78f969b5289f682c0892ab","target_tree":"e92e195631742c5ba56712da97006cb50baf1d9b","commits":624}
BASE_FILES=202409
BASE_NATIVE_BYTES=349
BASE_NATIVE_SHA256='82f6b3c6f35b168073238c66564bf576c2a29ab1deec54eb57b87283b3a41351'
METADATA={"bytes":132167,"sha256":"c0589ef2abff980e09e2379e4bb366bab698c9ac47278cbaf87dfe8ecf9a7a1c","git_blob":"a536b95d26b3aae304f42c9f67e65b26fbc843a9"}
PREFIX='.github/public-p196-tail624'
ROOT_KEYS={'schema','status','interval','base_files','limits','partition_profile','collector','metadata','interface','expected_branch','expected_ci_parent','existing_CI_tree','existing_CI_files','expected_run_number','expected_attempt','original_Actions_requests','source_mutations','ref_mutations','current_Lean_acceptance','manifest_admission'}
def metadata_rows(raw):
    C.require(C.pin(raw)==METADATA,'Exact independently paginated finite metadata')
    return C.metadata_rows(raw,INTERVAL['base'],INTERVAL['base_tree'],INTERVAL['target'],INTERVAL['target_tree'],INTERVAL['commits'])
def capture_commits(source,rows,base,base_tree,expected_base=None):
    selected=[base]+[r['sha'] for r in rows];C.require(len(selected)==len(set(selected)),'Distinct finite native commit domain')
    records=[]
    for start in range(0,len(selected),128):
        ids=selected[start:start+128]
        records.extend(C.native_commit(h,b) for h,b in zip(ids,C.batch_objects(source,ids,'commit')))
    C.require(len(records)==len(rows)+1 and records[0]['sha']==base and records[0]['tree']==base_tree,'Complete native base plus finite records')
    previous=base
    for expected,actual in zip(rows,records[1:]):
        C.require(expected=={k:actual[k] for k in ('sha','tree','parents')} and actual['parents']==[previous],'Every native one-parent edge equals selected metadata')
        previous=actual['sha']
    if expected_base is not None:
        raw=base64.b64decode(records[0]['raw_base64'],validate=True)
        C.require(len(raw)==expected_base['bytes'] and hashlib.sha256(raw).hexdigest()==expected_base['sha256'],'Exact retained boundary native object correspondence')
    return records
def capture_base(source,base,tree,files,delivery):
    C.require(type(files) is int and files>=0,'Exact nonnegative base cardinality')
    plain=C.git(source,['ls-tree','-r','-z','--full-tree',base])
    sized=C.git(source,['ls-tree','-r','-z','-l','--full-tree',base])
    raw_streams=dict(plain=R.deliver_bytes(delivery,'base/plain',plain),sized=R.deliver_bytes(delivery,'base/sized',sized))
    delivery.write('base/observed-streams.json',C.encoded(dict(status='OBSERVED_COMPLETE_STREAMS_PENDING_TYPED_ROOT_VALIDATION',commit=base,raw_streams=raw_streams)))
    a=R.partitioned_inventory(plain,False);b=R.partitioned_inventory(sized,True)
    C.require(set(a)==set(b),'Same complete native base partition domains')
    for prefix in a:C.require(a[prefix]=={p:{k:r[k] for k in ('mode','type','git_blob')} for p,r in b[prefix].items()},'Both complete base streams agree in every partition')
    forest=R.Forest(b)
    C.require(forest.root==tree and forest.count==files,'Exact complete native base root and cardinality')
    C.require(forest.stream_bytes==[len(plain),len(sized)],'Both complete base lengths equal exact partition sum')
    rows=dict(forest.rows())
    typed_parts=delivery.packs('base/typed-leaves',(dict(path=p,leaf=r) for p,r in sorted(rows.items())))
    delivery.write('base/manifest.json',C.encoded(dict(schema='p196.tail624.partitioned-base.v1',commit=base,tree=tree,files=files,
      partitions=forest.manifest(),stream_bytes=forest.stream_bytes,raw_streams=raw_streams,typed_leaf_parts=typed_parts,profile=R.PROFILE,all_partitions_complete=True)))
    return rows,forest
def validate_binding(raw,sha256,interface,collector_pin):
    C.require(isinstance(sha256,str) and re.fullmatch(r'[0-9a-f]{64}',sha256) and hashlib.sha256(raw).hexdigest()==sha256,'Externally selected whole genuine Root binding')
    r=C.strict(raw);C.require(isinstance(r,dict) and set(r)==ROOT_KEYS,'Exact current Root key domain')
    C.require(r['schema']=='p196.tail624.Root-native-history.v1' and r['status']=='ROOT_SELECTED_SEPARATE_FINITE_HISTORY','Distinct later-interval authority')
    C.require(r['interval']==INTERVAL and type(r['interval']['commits']) is int and type(r['base_files']) is int and r['base_files']==BASE_FILES,'Exact624 interval and prior observed boundary')
    C.require(C.encoded(r['limits'])==C.encoded(C.LIMITS) and C.encoded(r['partition_profile'])==C.encoded(R.PROFILE),'All literal resource and partition guards')
    C.require(r['collector']==collector_pin==interface['files'][PREFIX+'/collect_tail.py'] and r['metadata']==METADATA==interface['files'][PREFIX+'/METADATA.json'],'Exact new collector and metadata')
    C.require(type(r['expected_run_number']) is int and r['expected_run_number']==1 and type(r['expected_attempt']) is int and r['expected_attempt']==1,'First separately named workflow attempt')
    C.require(isinstance(r['expected_branch'],str) and re.fullmatch(r'refs/heads/organization/[A-Za-z0-9._/-]+',r['expected_branch'])
      and all(x not in ('','..','.') for x in r['expected_branch'].split('/')),'One externally selected existing organization branch')
    C.require(isinstance(r['expected_ci_parent'],str) and C.SHA.fullmatch(r['expected_ci_parent']) and isinstance(r['existing_CI_tree'],str)
      and C.SHA.fullmatch(r['existing_CI_tree']) and type(r['existing_CI_files']) is int and r['existing_CI_files']>0,'Exact existing CI boundary')
    C.require(type(r['original_Actions_requests']) is int and r['original_Actions_requests']==0 and r['source_mutations'] is False and r['ref_mutations'] is False
      and r['current_Lean_acceptance'] is None and r['manifest_admission'] is False,'Read-only collection without acceptance')
    return r
def ensure_paths(source,ci,out):
    for a,b in ((source,ci),(source,out),(ci,out)):
        C.require(a!=b and a not in b.parents and b not in a.parents,'Disjoint source, controls and fresh evidence')
def run_collection(source,rows,delivery):
    records=capture_commits(source,rows,INTERVAL['base'],INTERVAL['base_tree'],dict(bytes=BASE_NATIVE_BYTES,sha256=BASE_NATIVE_SHA256))
    C.require(len(records)==625,'Exact625 native records: one base plus624')
    delivery.packs('native-commits',records)
    initial,forest=capture_base(source,INTERVAL['base'],INTERVAL['base_tree'],BASE_FILES,delivery)
    counts=R.collect_partitioned(source,rows,records,initial,forest,INTERVAL['base'],INTERVAL['base_tree'],INTERVAL['target'],INTERVAL['target_tree'],delivery)
    C.require(counts['edges']==624 and counts['native_commits']==625 and counts['base_files']==BASE_FILES,'Complete later interval only')
    return counts
def verify_ci_domain(ci,head,binding_raw,binding,interface_raw,interface):
    selected_branch=binding['expected_branch'][len('refs/heads/'):]
    template=interface['workflow_template_text']
    C.require(template.count('@ROOT_SHA256@')==1 and template.count('@EXISTING_BRANCH@')==1
      and C.pin(template.encode())==interface['workflow_template'],'Whole reviewed workflow template')
    workflow=template.replace('@ROOT_SHA256@',hashlib.sha256(binding_raw).hexdigest()).replace('@EXISTING_BRANCH@',selected_branch).encode()
    expected={name:interface['files'][name] for name in interface['new_source_paths']}
    expected.update({PREFIX+'/INTERFACE.json':C.pin(interface_raw),PREFIX+'/ROOT.json':C.pin(binding_raw),interface['workflow_path']:C.pin(workflow)})
    C.require(len(expected)==6 and set(expected)==set(interface['operation_paths']),'Exact six new path domain')
    for path,identity in expected.items():R.checked_file(ci,path,identity)
    parent_inventory=C.parse_inventory(C.git(ci,['ls-tree','-r','-z','--full-tree',binding['expected_ci_parent']]),False)
    C.require(len(parent_inventory)==binding['existing_CI_files'],'Exact parent file count')
    unused,ops=R.authenticated_diff(ci,binding['expected_ci_parent'],head,{})
    C.require(len(ops)==6 and {x['path'] for x in ops}==set(expected),'No unrelated current CI change')
    for op in ops:
        p=expected[op['path']]
        C.require(op['kind']=='A' and op['before'] is None and op['after']==dict(mode='100644',type='blob',git_blob=p['git_blob'],bytes=p['bytes']),'Exact bounded current CI afterimage')
    return dict(parent=binding['expected_ci_parent'],parent_tree=binding['existing_CI_tree'],parent_files=binding['existing_CI_files'],additions=6,all_prior_files_literal=True)
def main():
    p=argparse.ArgumentParser()
    for flag in ('source','ci','binding','binding-sha256','output'):p.add_argument('--'+flag,required=True)
    args=p.parse_args()
    for kind,key in [(resource.RLIMIT_AS,'address_space'),(resource.RLIMIT_STACK,'stack'),(resource.RLIMIT_CPU,'cpu_seconds')]:resource.setrlimit(kind,(C.LIMITS[key],C.LIMITS[key]))
    interface_raw=(D/'INTERFACE.json').read_bytes();interface=C.strict(interface_raw)
    binding_raw=Path(args.binding).read_bytes();binding=validate_binding(binding_raw,args.binding_sha256,interface,C.pin(Path(__file__).read_bytes()))
    C.require(binding['interface']==C.pin(interface_raw),'Whole externally reviewed caller interface')
    source=Path(args.source).resolve();ci=Path(args.ci).resolve();out=Path(args.output).resolve();ensure_paths(source,ci,out)
    for name,identity in interface['files'].items():R.checked_file(ci,name,identity)
    C.require(os.environ.get('GITHUB_REPOSITORY')=='taco-jpg/p196-algorithm' and os.environ.get('GITHUB_REF')==binding['expected_branch']
      and os.environ.get('GITHUB_RUN_NUMBER')=='1' and os.environ.get('GITHUB_RUN_ATTEMPT')=='1','Exact selected branch and first new attempt')
    before=C.observe(source);ci_before=C.observe(ci)
    C.require(before['commit']==INTERVAL['target'] and before['tree']==INTERVAL['target_tree'],'Exact separately frozen source')
    C.require(ci_before['commit']==os.environ.get('GITHUB_SHA'),'Actual executing current CI identity')
    ci_native=C.native_commit(ci_before['commit'],C.git(ci,['cat-file','commit','HEAD']))
    C.require(ci_native['parents']==[binding['expected_ci_parent']],'Exact literal current CI parent')
    parent=C.native_commit(binding['expected_ci_parent'],C.git(ci,['cat-file','commit',binding['expected_ci_parent']]))
    C.require(parent['tree']==binding['existing_CI_tree'],'Actual selected parent tree')
    ci_domain=verify_ci_domain(ci,ci_before['commit'],binding_raw,binding,interface_raw,interface)
    raw=R.checked_file(ci,PREFIX+'/METADATA.json',METADATA);rows=metadata_rows(raw);delivery=C.Delivery(out)
    delivery.write('Root_binding.json',binding_raw);delivery.write('selected_metadata.json',raw)
    counts=run_collection(source,rows,delivery)
    after=C.observe(source);ci_after=C.observe(ci);C.require(before==after and ci_before==ci_after,'Both checkouts unchanged')
    receipt=dict(schema='p196.tail624.complete-native-history-receipt.v1',status='PASS_COMPLETE_SEPARATE_NATIVE_HISTORY',Root_binding=C.pin(binding_raw),
      collector=binding['collector'],metadata=METADATA,interface=C.pin(interface_raw),limits=C.LIMITS,partition_profile=R.PROFILE,interval=INTERVAL,
      run_id=int(os.environ['GITHUB_RUN_ID']),run_number=1,attempt=1,job=os.environ['GITHUB_JOB'],source_before=before,source_after=after,
      ci_before=ci_before,ci_after=ci_after,ci_domain=ci_domain,counts=counts,outputs=delivery.outputs.copy(),output_bytes=delivery.total,
      provenance=dict(native_records=625,base_plus_edges='1+624',earlier663_edges_replayed=0,fresh_base_endpoint_capture=True,
        literal_partition_engine=OLD,legacy_retained_flags_scope='Flags inside the unchanged generic engine refer only to its supplied records and base; new wrapper captures them before that call.'),
      original_Actions_requests=0,source_mutations=False,ref_mutations=False,current_Lean_acceptance=None,manifest_admission=False)
    pin=delivery.write('receipt.json',C.encoded(receipt))
    print(json.dumps(dict(status=receipt['status'],receipt=pin,edges=counts['edges'],native_records=625,target_files=counts['target_files'],
      evidence_files=len(delivery.outputs),evidence_bytes=delivery.total)),flush=True)
if __name__=='__main__':main()
