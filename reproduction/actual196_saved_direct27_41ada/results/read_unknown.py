#!/usr/bin/env python3
"""Read a completed UNKNOWN run. No native solve or proof checker is invoked."""
from pathlib import Path
import hashlib,json,os,resource,sys,time,zipfile,gzip
BASE=Path('/workspace/scratch/41adaf5a294f')
OUT=BASE/'defect_research/direct27_readback'
ZIP=Path('/dev/shm/p196_41ada_direct27_readback/P196_Direct27_Unknown_51603547445.zip')
PREFIX='workspace/scratch/41adaf5a294f/dfa196_search/runs/direct27_actions_51603547445_1/'
def need(ok,message):
    if not ok:raise ValueError(message)
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(v):return json.dumps(v,sort_keys=True,separators=(',',':')).encode()
def main():
    if not __debug__:raise RuntimeError('No optimized Python')
    resource.setrlimit(resource.RLIMIT_AS,(512*1024*1024,512*1024*1024))
    resource.setrlimit(resource.RLIMIT_CPU,(300,310))
    os.nice(10)
    helpers={'direct_query_stream.py':'cd8705043569d198609f58cae9ca162191fb44b502f200a9da300ab1b1989df5',
             'warm_ice_records_sparse.py':'96dc25f9077d97a2a92e77316a1652d51ae4101996e6f04c587533cb74957396',
             'sparse_dataset_journal.py':'85e86327148f71b1e45721b4bdad244d9d2573bfe48360fab677d7ddeb53fe2c'}
    for name,digest in helpers.items():
        need(sha((BASE/'dfa196_search'/name).read_bytes())==digest,'Helper source mismatch '+name)
    sys.path.insert(0,str(BASE/'dfa196_search'))
    from direct_query_stream import scan_query
    from warm_ice_records_sparse import validate_config
    started=time.monotonic()
    with zipfile.ZipFile(ZIP) as z:
        names=z.namelist()
        get=lambda name:json.loads(z.read(PREFIX+name))
        cfg=get('config.json');run=get('run.json');commit=get('query_commits/000000.json')
        ext=get('encoding_extensions.json');cfg_hash=sha(enc(cfg))
        validate_config(cfg,get('prefix_certificate.json')['prefixes'])
        need(cfg['states']==27 and cfg['full_original_closure'] is True and cfg['four_case_constraints'] is False,'Scope changed')
        need(run['outcome']=='UNKNOWN' and run['phase']=='FINISHED' and run['exit_code']==-9 and run['stop_reason']=='total_wall_limit','Unknown outcome differs')
        need(run['config_sha256']==cfg_hash and ext['config_sha256']==cfg_hash,'Configuration binding')
        need(run['memory_mib']==6144 and run['single_solve_seconds']==1500.0 and run['total_seconds']==1800.0,'Resource scope')
        need(run['driver_sha256']=='c8963dc603245b38d69fcdcbd88f36c20a4ec608c5c60501c386bfc60f11e350','Driver identity')
        need(not any(n.startswith(PREFIX+p) for n in names for p in ['terminal.json','native_proof','candidates/','validation/','refinements/']),'Unexpected terminal, candidate, proof or refinement')
        need([n for n in names if n.startswith(PREFIX+'queries/')]==[PREFIX+'queries/000000.json.gz'],'Query coverage')
        with z.open(PREFIX+'queries/000000.json.gz') as raw:
            query=scan_query(raw)
        need(query['iteration']==0 and query['config_sha256']==cfg_hash and query['parent_sha256'] is None,'Query identity')
        need(query['total_clauses']==query['added_clause_count']==35591121 and query['total_variables']==503717,'Query dimensions')
        storage=get('dataset_storage/000000.json')
        packed=z.read(PREFIX+storage['gzip_path'])
        need(len(packed)==storage['gzip_bytes'] and sha(packed)==storage['gzip_sha256'],'Saved dataset gzip pin')
        data_raw=gzip.decompress(packed);data=json.loads(data_raw)
        need(len(data_raw)==storage['dataset_bytes'] and sha(data_raw)==storage['dataset_sha256'],'Dataset source pin')
        history=dict(iteration=0,config_sha256=cfg_hash,query_sha256=query['query_sha256'],
                     dataset_sha256=sha(data_raw),total_clauses=query['total_clauses'],total_variables=query['total_variables'])
        for k,v in history.items():need(commit.get(k)==v,'Committed cursor mismatch '+k)
        need(get('checkpoint.json')==commit,'Checkpoint/commit mismatch')
        need(data['config_sha256']==cfg_hash and data['query_sha256']==query['query_sha256'] and data['cumulative_refinements']==0,'Dataset query binding')
        need(data['variables']==503717 and data['clauses']==35591121 and data['states']==27 and data['base']==10 and data['seed']==196,'Dataset scope')
        need(ext['encoding_complete'] is True and ext['full_closure']['closure_clauses']==30246940 and ext['full_closure']['partial'] is False and ext['full_closure']['bfs_symmetry'] is False,'Incomplete closure encoding')
        need(ext['global_safety']['clauses']==55000 and ext['prefix_exclusions']['clauses']==213 and ext['four_cases']=={'applied':False,'reason':'21-state theorem is inapplicable at27'},'Necessary constraint scope')
        need(run['native_search_state_reused'] is False and run['exact_native_resume_available'] is False and run['lean_theorem'] is False,'Overstated scope')
    receipt={'schema':'p196-direct27-unknown-artifact-independent-readback-v1',
             'status':'PASS_COMPLETE_QUERY_IDENTITY_UNKNOWN_OUTCOME',
             'archive_sha256':'bb1f01677ba8ab759671473e219ea6d46db953200160a79b634f2952d9c09ac8',
             'run_id':51603547445,'artifact_id':17777233447,'source_commit':'a23343141ee5599c5fb71212f262c999a5607ae2',
             'config_sha256':cfg_hash,'query':query,'dataset_sha256':sha(data_raw),
             'run_outcome':run['outcome'],'stop_reason':run['stop_reason'],'exit_code':run['exit_code'],
             'peak_child_rss_kib':run['peak_child_rss_kib'],'wall_seconds':run['wall_seconds'],
             'terminal_present':False,'candidate_present':False,'native_proof_present':False,
             'pinned_helpers':helpers,'readback_seconds':time.monotonic()-started,
             'solver_calls':0,'proof_checker_calls':0,'lean_calls':0,
             'scope':'The saved query and its committed dataset are intact. The time-limited run has no satisfiability verdict, candidate or complete native proof. No unchanged terminal checker is claimed to pass, because no terminal exists.'}
    (OUT/'unknown_readback_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt),flush=True)
if __name__=='__main__':main()

