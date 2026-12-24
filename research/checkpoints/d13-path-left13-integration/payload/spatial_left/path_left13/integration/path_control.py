#!/usr/bin/env python3
"""Proof-bound combined-row migration and bounded native continuation.
Only the exact latest frozen headed cursor may supply production ancestry.
Disposable engineering states are never production inputs.
"""
import argparse,contextlib,fcntl,hashlib,importlib.util,json,os,shutil,time
from pathlib import Path
ROOT=Path(__file__).resolve().parent
SPATIAL=ROOT.parent.parent
HEADED=SPATIAL/'headed_left13'
JOINED=SPATIAL/'joined_left13'
CHARGED=SPATIAL/'charged_left13'
GENERAL=SPATIAL/'native_left13'
NODE=os.environ.get('CODEX_PRIMARY_RUNTIME_NODE') or shutil.which('node')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
spec=importlib.util.spec_from_file_location('path_preparation',ROOT/'prepare.py')
prepare=importlib.util.module_from_spec(spec);spec.loader.exec_module(prepare)
head=prepare.head;transport=head.transport;write=head.write;digest=head.digest
LINEAGE=['migration','chargeProofBinding','joinProofBinding','joinMigration','headProofBinding','headMigration']
PARENT_SHA='c35aa453b810dc383c1a7202dee71fc41e23e64f00eaed7a06be20caffe105f5'
CORE_REVIEW_SHA='6e924edab3ba64b8f86c7bb1be0eeba26715eb46d95953596238f9fffe927ca3'


def base_evidence():
    hcfg,hproof=head.verify_evidence();foundation=prepare.foundation.verify()
    core_path=SPATIAL/'source_reviews/PATH_PROPAGATION_CORE_REVIEW.json'
    assert sha(core_path)==CORE_REVIEW_SHA
    core=read(core_path)
    assert core['status']=='SOURCE_BOUND_PATH_PROPAGATION_CORE_REVIEW_PASS'
    assert core['semantic_defects_found']==[]
    for p,h in core['source_pins'].items():assert sha(p)==h
    assert sha(ROOT/'GENERATED.json')==core['generated_manifest_sha256']
    assert sha(ROOT/'controls/engineering_0001/receipt.json')==core['existing_engineering_receipt_sha256']
    assert sha(ROOT/'path_engine')==core['native_binary_sha256']
    m=read(ROOT/'model_manifest.json');assert m['status']=='PATH_INITIAL_FIXED_POINT_PASS' and m['initialOK'] is True
    for p,h in m['source_pins'].items():assert sha(p)==h
    for k in ['fresh','initial','initial_trace']:assert sha(m[k])==m[k+'_sha256']
    assert m['headed_proof']==hproof and m['foundation']==foundation
    dfs=read(ROOT/'controls/dfs_0001/receipt.json')
    assert dfs['status']=='BOUNDED_PATH_DFS_NATIVE_REFERENCE_EQUIVALENCE_PASS'
    assert dfs['all_encoded_fields_equal_except_elapsedMs'] is True
    assert dfs['actual_branch_attempts']==1000 and dfs['production_search_coverage_added']==0
    assert dfs['binary_sha256']==sha(ROOT/'path_engine')
    assert dfs['model_manifest_sha256']==sha(ROOT/'model_manifest.json')
    assert dfs['control_source_sha256']==sha(ROOT/'dfs_control.py')
    assert dfs['reference_control_source_sha256']==sha(ROOT/'reference_control.js')
    return hcfg,{'headed':hproof,'foundation':foundation,'core_review_sha256':CORE_REVIEW_SHA,
      'core_controls_sha256':core['existing_engineering_receipt_sha256'],
      'DFS_control_sha256':sha(ROOT/'controls/dfs_0001/receipt.json'),
      'model_manifest_sha256':sha(ROOT/'model_manifest.json'),'engine_sha256':sha(ROOT/'path_engine'),
      'transport_sha256':sha(JOINED/'join_convert.py'),'new_Lean_compiler_started':False,
      'all14279_ordinary_constraints_retained':True,'new_ordinary_relations':0,'even_path_events':114}


def configure():
    assert not (ROOT/'config.json').exists() and not (ROOT/'ACTIVE.json').exists()
    hcfg,proof=base_evidence()
    parent=HEADED/'runs/run0006/resume.json'
    assert sha(parent)==PARENT_SHA
    old=read(parent);head.check_state(old,hcfg,proof['headed'])
    assert old['status']=='UNKNOWN' and 'pathLeft13' not in old
    pins={str(p):sha(p)for p in sorted(ROOT.iterdir())if p.suffix in ['.py','.js','.hpp','.inc','.cpp']}
    cfg={'status':'PREPARED_CONTROLLER_REVIEW_PENDING','parent':str(parent),'parent_sha256':PARENT_SHA,
         'parent_stats':old['stats'],'parent_lineage_sha256':{k:digest(old[k])for k in LINEAGE},
         'source_pins':pins,'model_manifest_sha256':proof['model_manifest_sha256'],
         'core_review_sha256':CORE_REVIEW_SHA,'core_controls_sha256':proof['core_controls_sha256'],
         'DFS_control_sha256':proof['DFS_control_sha256'],'engine_sha256':proof['engine_sha256'],
         'headed_config_sha256':sha(HEADED/'config.json'),'transport_sha256':proof['transport_sha256'],
         'scope':'LEFT13 cut0 all228; all headed ordinary tables plus114 necessary complete even-row filters',
         'prefix17307_constraint_active':False,'initial_actual1000_comparison_required':True}
    write(ROOT/'config.json',cfg)
    print(json.dumps({'status':cfg['status'],'configuration_sha256':sha(ROOT/'config.json'),
                      'parent_sha256':PARENT_SHA,'parent_stats':old['stats']}))


def verify_evidence(approved=True):
    cfg=read(ROOT/'config.json');hcfg,proof=base_evidence()
    for p,h in cfg['source_pins'].items():assert sha(p)==h,'Changed path source '+p
    for k in ['model_manifest_sha256','core_review_sha256','core_controls_sha256','DFS_control_sha256',
              'engine_sha256','transport_sha256']:assert proof[k]==cfg[k]
    assert sha(HEADED/'config.json')==cfg['headed_config_sha256']
    assert cfg['parent_sha256']==PARENT_SHA and sha(cfg['parent'])==PARENT_SHA
    proof.update(configuration_sha256=sha(ROOT/'config.json'),source_pins=cfg['source_pins'])
    if approved:
        approval=read(ROOT/'APPROVAL.json');assert sha(approval['review'])==approval['review_sha256']
        review=read(approval['review'])
        assert review['status']=='SOURCE_BOUND_PATH_CONTROLLER_REVIEW_PASS'
        assert review['configuration_sha256']==proof['configuration_sha256']
        assert review['source_pins']==cfg['source_pins']
        for k in ['model_manifest_sha256','core_review_sha256','DFS_control_sha256']:
            assert review[k]==cfg[k]
        assert review['headed_parent_sha256']==PARENT_SHA
        proof['controller_review_sha256']=approval['review_sha256']
    return cfg,hcfg,proof


@contextlib.contextmanager
def leases():
    with contextlib.ExitStack() as stack:
        for directory in [GENERAL,CHARGED,JOINED,HEADED,ROOT]:
            p=directory/'controller.lock'
            if directory!=ROOT:assert p.exists()
            handle=stack.enter_context(p.open('a+'));fcntl.flock(handle,fcntl.LOCK_EX|fcntl.LOCK_NB)
        yield


def upstream(hcfg,cfg):
    ja,ca,ga=head.check_upstream(hcfg)
    ha=read(HEADED/'ACTIVE.json')
    assert not ha.get('pending_run') and not (HEADED/'MIGRATION_PENDING.json').exists()
    assert ha['cursor_sha256']==cfg['parent_sha256']==sha(ha['last_completed_resume'])
    assert Path(ha['last_completed_resume']).resolve()==Path(cfg['parent']).resolve()
    assert ha['joined_parent_sha256']==ja['cursor_sha256']
    assert ha['charged_parent_sha256']==ca['cursor_sha256'] and ha['general_parent_sha256']==ga['cursor_sha256']
    return ha


def check_state(c,cfg,proof):
    m=read(ROOT/'model_manifest.json')
    for k,h in m['model_fields_sha256'].items():assert digest(c[k])==h,'Changed combined model '+k
    for k,h in cfg['parent_lineage_sha256'].items():assert digest(c[k])==h,'Changed upstream lineage '+k
    assert c['seedPhase']==53 and c['initialOK'] is True
    assert c['pathProofBinding']==proof and c['pathMigration']['parent_sha256']==cfg['parent_sha256']
    assert len(c['dom'])==20547 and len(c['cons'])==14279 and len(c['rels'])==27
    for value,initial in zip(c['dom'],m['initial_domains']):assert value>0 and value&~initial==0
    transport.validate_model(c,JOINED/'frozen/input.json')


def migrate(args):
    with leases():
        assert not (ROOT/'ACTIVE.json').exists(),'Combined frontier already adopted'
        assert not (ROOT/'MIGRATION_PENDING.json').exists(),'Pending migration requires explicit recovery'
        cfg,hcfg,proof=verify_evidence();ha=upstream(hcfg,cfg)
        assert args.state.resolve()==Path(cfg['parent']).resolve()
        assert sha(args.state)==cfg['parent_sha256']==args.expect_parent_sha256
        old=read(args.state);head.check_state(old,hcfg,proof['headed'])
        assert old['stats']==ha['stats']==cfg['parent_stats'] and old['status']=='UNKNOWN'
        out=args.out.resolve();assert out.is_relative_to(ROOT) and not out.exists()
        out.mkdir(parents=True);write(out/'gate.json',proof)
        write(ROOT/'MIGRATION_PENDING.json',{'status':'RECONSTRUCTING','parent':str(args.state.resolve()),
              'parent_sha256':cfg['parent_sha256'],'last_completed_resume':ha['last_completed_resume'],
              'last_completed_receipt':ha['last_completed_receipt'],'output':str(out),
              'initial_state':str(ROOT/'templates/initial.json'),'search_attempts_added':0})
        summary,replay=head.execute([NODE,'--max-old-space-size=128','--expose-gc',str(ROOT/'path_phase.js'),
              'replay',str(args.state),str(ROOT/'templates/initial.json'),str(out/'replayed.json'),
              str(out/'reconstruction.json')],out,'replay',timeout=180,cpu=165)
        c,report=read(out/'replayed.json'),read(out/'reconstruction.json')
        assert c['stats']==old['stats'] and c['elapsedMs']==old['elapsedMs']
        assert report['search_attempts_added']==0 and len(c['stack'])<=len(old['stack'])
        for frame,before in zip(c['stack'],old['stack']):
            for key in ['v','j','options','next']:assert frame[key]==before[key]
        if not c['descend'] and c['stack']:assert len(c['trail'])==c['stack'][-1]['mark']
        c['pathProofBinding']=proof
        metadata={'parent':str(args.state.resolve()),'parent_sha256':cfg['parent_sha256'],
                  'parent_stats':old['stats'],'reconstruction':report,'source_pins':cfg['source_pins'],
                  'model_manifest_sha256':cfg['model_manifest_sha256'],
                  'initial_sha256':sha(ROOT/'templates/initial.json'),
                  'replay_process_sha256':sha(out/'replay.process.json'),
                  'search_attempts_added':0,'completed_sibling_indices_preserved':True,'seedPhase':53,
                  'all14279_ordinary_constraints_retained':True,'new_ordinary_constraints':0,
                  'new_ordinary_relations':0,'even_path_events':114,
                  'production_actual1000_comparison_pending':True,
                  'new_Lean_proof_claimed_by_migration':False,'exclusion_claimed':False,
                  'lean_cap_certificate_obtained':False}
        c['pathMigration']=metadata;check_state(c,cfg,proof)
        assert sha(args.state)==cfg['parent_sha256']
        write(out/'resume.json',c)
        receipt={**metadata,'status':c['status'],'stats':c['stats'],'depth':len(c['stack']),
                 'descend':c['descend'],'proof':proof,'resume_sha256':sha(out/'resume.json'),
                 'isolated_replay':summary,'replay_process':replay}
        write(out/'migration_receipt.json',receipt)
        active={'status':c['status'],'last_completed_kind':'migration','last_completed_run':str(out),
                'last_completed_resume':str(out/'resume.json'),
                'last_completed_receipt':str(out/'migration_receipt.json'),
                'cursor_sha256':receipt['resume_sha256'],'stats':c['stats'],
                'headed_parent':str(args.state.resolve()),'headed_parent_sha256':cfg['parent_sha256'],
                'joined_parent_sha256':ha['joined_parent_sha256'],
                'charged_parent_sha256':ha['charged_parent_sha256'],
                'general_parent_sha256':ha['general_parent_sha256'],
                'last_completed_migration':str(out/'migration_receipt.json'),
                'first_actual1000_comparison_passed':False,'updated_unix':time.time()}
        write(ROOT/'ACTIVE.json',active)
        (ROOT/'MIGRATION_PENDING.json').rename(out/'pending_completed.json')
        print(json.dumps({'status':c['status'],'resume_sha256':receipt['resume_sha256'],
                          'stats':c['stats'],'depth':len(c['stack']),'descend':c['descend'],
                          'truncation':report['truncation'],'search_attempts_added':0,
                          'reconstruction_stats':report['reconstruction_final_stats'],
                          'max_rss_kib':summary['max_rss_kib']}))


def run(args):
    assert 0<=args.milliseconds<=60000 and args.decisions>=0
    with leases():
        cfg,hcfg,proof=verify_evidence();ha=upstream(hcfg,cfg)
        previous=read(ROOT/'ACTIVE.json')
        assert not previous.get('pending_run') and not (ROOT/'MIGRATION_PENDING.json').exists()
        assert args.state.resolve()==Path(previous['last_completed_resume']).resolve()
        assert previous['cursor_sha256']==sha(args.state)
        assert previous['headed_parent_sha256']==ha['cursor_sha256']
        first=not previous['first_actual1000_comparison_passed']
        if first:assert args.verify_reference and args.decisions==1000 and args.milliseconds==60000
        c=read(args.state);check_state(c,cfg,proof)
        assert c['status']=='UNKNOWN' and c['stats']==previous['stats']
        out=args.out.resolve();assert out.is_relative_to(ROOT) and not out.exists()
        out.mkdir(parents=True);write(out/'gate.json',proof)
        packed=transport.pack(args.state,ROOT/'path_reference.js',JOINED/'frozen/input.json',out/'snapshot.bin')
        pending=dict(previous)
        pending.update(status='RUNNING',pending_run=str(out),input_state=str(args.state.resolve()),
                       input_cursor_sha256=sha(args.state),started_unix=time.time(),
                       reference_comparison_pending=bool(args.verify_reference))
        write(ROOT/'ACTIVE.json',pending)
        summary,process=head.execute([str(ROOT/'path_engine'),str(out/'snapshot.bin'),str(out/'dynamic.json'),
                     str(args.decisions),str(args.milliseconds)],out,'native',timeout=90,memory=512*1024**2,cpu=75)
        merged=transport.merge(args.state,out/'dynamic.json',ROOT/'path_reference.js',
                               JOINED/'frozen/input.json',out/'resume.json')
        final=read(out/'resume.json');check_state(final,cfg,proof)
        actual=final['stats']['decisions']-c['stats']['decisions']
        comparison=None
        if args.verify_reference:
            assert actual==args.decisions or final['status']!='UNKNOWN','Native tranche stopped before intended comparison budget'
            reference,reference_process=head.execute([NODE,'--max-old-space-size=128','--expose-gc',
                  str(ROOT/'reference_control.js'),'advance',str(args.state),str(out/'reference.json'),
                  str(args.decisions)],out,'reference',timeout=240,memory=8*1024**3,cpu=220)
            compared=read(out/'reference.json');native_copy=dict(final)
            native_elapsed=native_copy.pop('elapsedMs',0);reference_elapsed=compared.pop('elapsedMs',0)
            assert native_copy==compared,'Actual native/reference continuation mismatch'
            comparison={'all_encoded_fields_equal_except_elapsedMs':True,
                        'elapsedMs':[native_elapsed,reference_elapsed],'actual_branch_attempts':actual,
                        'native_continuation_counted_once':True,'reference_duplicate_coverage_added':0,
                        'reference_sha256':sha(out/'reference.json'),'reference_summary':reference,
                        'reference_process':reference_process}
        validated=False
        if final['status']=='CANDIDATE':
            validation,_=head.execute([NODE,'--max-old-space-size=128','--expose-gc',
                 str(GENERAL/'reference.js'),'validate',str(ROOT/'path_reference.js'),
                 str(out/'resume.json'),'-','0'],out,'candidate',timeout=60,cpu=55)
            assert validation['actual_candidate_validated'] is True;validated=True
        assert sha(args.state)==previous['cursor_sha256']
        receipt={'status':final['status'],'stats':final['stats'],'input_state':str(args.state.resolve()),
                 'input_sha256':previous['cursor_sha256'],'resume_sha256':sha(out/'resume.json'),
                 'proof':proof,'packed':packed,'merged':merged,'native_process':process,
                 'native_summary':summary,'wrapper_sha256':sha(__file__),
                 'depth':len(final['stack']),'descend':final['descend'],'failure':final['failure'],
                 'actual_branch_attempts':actual,'reference_comparison':comparison,
                 'candidate_all228_checksum_and_heads_validated':validated,
                 'exclusion_claimed':False,'lean_cap_certificate_obtained':False}
        write(out/'receipt.json',receipt)
        active=dict(previous)
        active.update(status=final['status'],last_completed_kind='native_batch',last_completed_run=str(out),
                      last_completed_resume=str(out/'resume.json'),last_completed_receipt=str(out/'receipt.json'),
                      cursor_sha256=receipt['resume_sha256'],stats=final['stats'],updated_unix=time.time())
        if first:
            assert comparison is not None and comparison['all_encoded_fields_equal_except_elapsedMs']
            active['first_actual1000_comparison_passed']=True
            active['first_actual1000_comparison_receipt']=str(out/'receipt.json')
        write(ROOT/'ACTIVE.json',active)
        print(json.dumps({'status':final['status'],'resume_sha256':receipt['resume_sha256'],
                          'stats':final['stats'],'actual_branch_attempts':actual,
                          'depth':len(final['stack']),'descend':final['descend'],
                          'reference_comparison_passed':comparison is not None,
                          'production_continuation_counted_once':True}))


def main():
    parser=argparse.ArgumentParser();sub=parser.add_subparsers(dest='mode',required=True)
    sub.add_parser('configure');sub.add_parser('verify')
    p=sub.add_parser('migrate');p.add_argument('--state',type=Path,required=True)
    p.add_argument('--expect-parent-sha256',required=True);p.add_argument('--out',type=Path,required=True)
    p=sub.add_parser('run');p.add_argument('--state',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True);p.add_argument('--decisions',type=int,default=10000000)
    p.add_argument('--milliseconds',type=int,default=60000);p.add_argument('--verify-reference',action='store_true')
    args=parser.parse_args()
    if args.mode=='configure':configure()
    elif args.mode=='verify':print(json.dumps(verify_evidence()[2]))
    elif args.mode=='migrate':migrate(args)
    else:run(args)


if __name__=='__main__':main()
