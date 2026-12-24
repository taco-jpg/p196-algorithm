#!/usr/bin/env python3
"""Bounded1000 DFS equivalence from an engineering clone; never adopt its cursor."""
import gzip,hashlib,importlib.util,json,os,shutil
from pathlib import Path
ROOT=Path(__file__).resolve().parent
SPATIAL=ROOT.parent.parent
OUT=ROOT/'controls/dfs_0001'
TMP=Path('/tmp/p196_d13_path_dfs_0001')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
spec=importlib.util.spec_from_file_location('path_prepare_module',ROOT/'prepare.py')
prepare=importlib.util.module_from_spec(spec);spec.loader.exec_module(prepare)
head=prepare.head;write=head.write;transport=head.transport
NODE=os.environ.get('CODEX_PRIMARY_RUNTIME_NODE') or shutil.which('node')


def archive(p,name):
    target=OUT/(name+'.gz')
    with target.open('wb') as f:
        with gzip.GzipFile(fileobj=f,mode='wb',mtime=0) as z:z.write(Path(p).read_bytes())
    assert gzip.decompress(target.read_bytes())==Path(p).read_bytes()
    return {'path':str(target),'gzip_sha256':sha(target),'uncompressed_sha256':sha(p)}


def main():
    OUT.mkdir(parents=True,exist_ok=False);TMP.mkdir(parents=True,exist_ok=False)
    m=read(ROOT/'model_manifest.json');assert m['status']=='PATH_INITIAL_FIXED_POINT_PASS'
    for p,h in m['source_pins'].items():assert sha(p)==h
    controls=read(ROOT/'controls/engineering_0001/receipt.json')
    assert controls['status']=='NATIVE_REFERENCE_COMBINED_GAC_AND_UNDO_CONTROLS_PASS'
    assert sha(ROOT/'path_engine')==controls['binary_sha256']
    cfg,proof=head.verify_evidence();prepare.foundation.verify()
    parent=SPATIAL/'headed_left13/migration_joined_run0007/resume.json'
    parent_hash='8a7615e3dd48565b91b2d88766cc91c3415f8ad628c1535b3904894edda4a23d'
    assert sha(parent)==parent_hash;old=read(parent);head.check_state(old,cfg,proof)
    replay,_=head.execute([NODE,'--max-old-space-size=128','--expose-gc',str(ROOT/'path_phase.js'),'replay',
        str(parent),m['initial'],str(TMP/'replayed.json'),str(OUT/'reconstruction.json')],OUT,'replay')
    c=read(TMP/'replayed.json');reconstruction=read(OUT/'reconstruction.json')
    assert c['stats']==old['stats'] and reconstruction['search_attempts_added']==0
    assert c['status']=='UNKNOWN' and c['initialOK'] is True
    for k,h in m['model_fields_sha256'].items():assert head.digest(c[k])==h
    for f,before in zip(c['stack'],old['stack']):
        for k in ['v','j','options','next']:assert f[k]==before[k]
    if not c['descend'] and c['stack']:assert len(c['trail'])==c['stack'][-1]['mark']
    packed=transport.pack(TMP/'replayed.json',ROOT/'path_reference.js',SPATIAL/'joined_left13/frozen/input.json',TMP/'snapshot.bin')
    native_summary,_=head.execute([str(ROOT/'path_engine'),str(TMP/'snapshot.bin'),str(TMP/'native.dynamic.json'),
                                  '1000','60000'],OUT,'native',timeout=90,memory=512*1024**2,cpu=75)
    transport.merge(TMP/'replayed.json',TMP/'native.dynamic.json',ROOT/'path_reference.js',
                    SPATIAL/'joined_left13/frozen/input.json',TMP/'native_state.json')
    reference_summary,_=head.execute([NODE,'--max-old-space-size=128','--expose-gc',str(ROOT/'reference_control.js'),
       'advance',str(TMP/'replayed.json'),str(TMP/'reference_state.json'),'1000'],OUT,'reference',
       timeout=240,memory=8*1024**3,cpu=220)
    a,b=read(TMP/'native_state.json'),read(TMP/'reference_state.json')
    native_elapsed=a.pop('elapsedMs',0);reference_elapsed=b.pop('elapsedMs',0)
    assert a==b,'Bounded DFS native/reference mismatch'
    actual=a['stats']['decisions']-c['stats']['decisions']
    assert actual==1000 or a['status']!='UNKNOWN','Time bound interrupted the intended decision tranche'
    candidate_validated=False
    if a['status']=='CANDIDATE':
        head.execute([NODE,'--max-old-space-size=128','--expose-gc',str(SPATIAL/'native_left13/reference.js'),
            'validate',str(ROOT/'path_reference.js'),str(TMP/'native_state.json'),'-','0'],OUT,'candidate',timeout=60,cpu=55)
        candidate_validated=True
    assert sha(parent)==parent_hash
    for p,h in m['source_pins'].items():assert sha(p)==h
    archives={name:archive(TMP/name,name) for name in ['replayed.json','snapshot.bin','native.dynamic.json',
                                                    'native_state.json','reference_state.json']}
    receipt={'status':'BOUNDED_PATH_DFS_NATIVE_REFERENCE_EQUIVALENCE_PASS',
      'scope':'Disposable old-headed engineering clone only; all searched outputs are forbidden production parents',
      'parent':str(parent),'parent_sha256':parent_hash,'parent_unchanged':True,
      'model_manifest_sha256':sha(ROOT/'model_manifest.json'),'source_pins':m['source_pins'],
      'control_source_sha256':sha(__file__),'reference_control_source_sha256':sha(ROOT/'reference_control.js'),
      'binary_sha256':sha(ROOT/'path_engine'),'core_controls_sha256':sha(ROOT/'controls/engineering_0001/receipt.json'),
      'replay':replay,'reconstruction':reconstruction,'packed':packed,
      'all_encoded_fields_equal_except_elapsedMs':True,'elapsedMs':[native_elapsed,reference_elapsed],
      'branch_attempt_budget':1000,'actual_branch_attempts':actual,'status_after_control':a['status'],
      'result_stats':a['stats'],'result_depth':len(a['stack']),'result_descend':a['descend'],
      'native_summary':native_summary,'reference_summary':reference_summary,
      'archives':archives,'production_search_coverage_added':0,'production_modified':False,
      'candidate_actual228_checksum_and_heads_validated':candidate_validated,
      'Lean_cap_certificate_obtained':False,'exclusion_claimed':False}
    write(OUT/'receipt.json',receipt)
    print(json.dumps({k:receipt[k]for k in ['status','actual_branch_attempts','status_after_control',
       'result_stats','result_depth','result_descend','production_search_coverage_added']}))


if __name__=='__main__':main()
