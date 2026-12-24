#!/usr/bin/env python3
"""Copy completed finite search evidence; never rerun search or compilation."""
from pathlib import Path
import gzip,hashlib,json,shutil
ROOT=Path(__file__).resolve().parents[4]
R=ROOT/'spatial_left/path_left13/integration'
OUT=Path(__file__).resolve().parent/'packet'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())

def main():
    cfg=read(R/'config.json');active=read(R/'ACTIVE.json')
    for p,h in cfg['source_pins'].items():assert sha(p)==h
    assert active['status']=='EXHAUSTED_COMPUTATIONAL_ONLY' and not active.get('pending_run')
    assert active['cursor_sha256']=='3108f8306291f83cf15775b360423657b6275488001c5de63f2b94581e070333'
    final=Path(active['last_completed_resume']);state=read(final)
    assert sha(final)==active['cursor_sha256'] and state['stats']==active['stats']
    assert state['stack']==[] and state['descend'] is False and state['status']==active['status']
    assert active['first_actual1000_comparison_passed'] is True
    previous=sha(R/'migration_headed_run0006/resume.json');batches=[];added=[]
    for i in range(1,6):
        folder=R/f'runs/run{i:04d}';record=read(folder/'receipt.json')
        assert record['input_sha256']==previous
        assert sha(folder/'resume.json')==record['resume_sha256']
        assert record['native_process']['exit_code']==0 and record['native_process']['timed_out'] is False
        previous=record['resume_sha256']
        batches.append({'run':i,'status':record['status'],'stats':record['stats'],
          'input_sha256':record['input_sha256'],'resume_sha256':previous,'receipt_sha256':sha(folder/'receipt.json'),
          'actual_branch_attempts':record['actual_branch_attempts'],'native_wall_seconds':record['native_process']['seconds']})
        if i>1:
            for p in folder.iterdir():
                if p.is_file() and p.stat().st_size<50000 and p.suffix in ['.json','.stdout','.stderr']:
                    dst=OUT/'payload'/p.relative_to(ROOT);dst.parent.mkdir(parents=True,exist_ok=True)
                    assert not dst.exists();shutil.copyfile(p,dst);assert sha(dst)==sha(p)
                    added.append(str(dst.relative_to(OUT)))
    assert previous==active['cursor_sha256']
    assert sum(b['actual_branch_attempts']for b in batches)==state['stats']['decisions']-cfg['parent_stats']['decisions']==366282
    compressed=OUT/'final_cursor.json.gz';assert not compressed.exists()
    raw=final.read_bytes()
    with compressed.open('wb')as f:
        with gzip.GzipFile(fileobj=f,mode='wb',mtime=0)as z:z.write(raw)
    assert gzip.decompress(compressed.read_bytes())==raw
    result={'status':'EXHAUSTED_COMPUTATIONAL_ONLY','scope':'spatial-four LEFT13/cut0; full228 independent rows; all14279 ordinary constraints and27 relations retained',
      'source_checkpoint_commit':'685eb460bc1cd2d5a728778393a749c2a44e260d','final_resume':str(final),
      'final_resume_sha256':sha(final),'final_resume_bytes':len(raw),'final_cursor_archive':'final_cursor.json.gz',
      'final_cursor_archive_sha256':sha(compressed),'final_cursor_archive_bytes':compressed.stat().st_size,
      'final_receipt':active['last_completed_receipt'],'final_receipt_sha256':sha(active['last_completed_receipt']),
      'final_stats':state['stats'],'final_depth':0,'final_descend':False,'pending_run':False,
      'batches':batches,'input_output_chain_verified':True,'all_native_processes_exited_normally':True,
      'production_path_decisions_added':366282,'historical_engineering_clone_coverage_added':0,
      'actual_reference_duplicate_coverage_added':0,'all_source_pins_unchanged':True,
      'configuration_sha256':sha(R/'config.json'),'controller_sha256':sha(R/'path_control.py'),
      'tested_native_binary_sha256':sha(R/'path_engine'),'headed_parent_sha256':cfg['parent_sha256'],
      'parent_stats':cfg['parent_stats'],'Prefix17307_active':False,'search_repeated_for_publication':False,
      'compiler_or_checker_started_for_publication':False,'new_kernel_checked_nonexistence_certificate':False,
      'all_width_or_all_cut_or_one_sided_nonexistence_theorem':False,'P196_resolved':False,
      'interpretation':'Completed candidate-generator search in this exact fixed finite domain. Existing necessary filters have Lean foundations; this native DFS exhaustion is not a Lean theorem.',
      'continuation_rule':'Do not restart this finished query from a historical cursor. Broad SpatialFourRigidity proof remains separately pending.',
      'added_receipt_files':added}
    (OUT/'FINAL_COMPUTATIONAL_RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
    shutil.copyfile(__file__,OUT/'build_final_supplement.py')
    p=OUT/'README.md';text=p.read_text().replace('The original broad query remains unfinished.','P196 remains unresolved.')
    banner='''## Final finite computation

Root subsequently completed the same retained query at run0005 with `EXHAUSTED_COMPUTATIONAL_ONLY`:6216168 retained decisions,5617568 conflicts, empty DFS stack. Exact final cursor SHA256 `3108f8306291f83cf15775b360423657b6275488001c5de63f2b94581e070333` is preserved as `final_cursor.json.gz`. `FINAL_COMPUTATIONAL_RESULT.json` binds its raw/compressed bytes, all five native batches, ordinary model, source hashes, 和 complete input/output chain. All native batches exited normally. The path stage added366282 production decisions, including the actual1000 comparison counted once.

This is the exact fixed-width13/cut0 candidate-generator outcome. No new kernel-checked nonexistence certificate, all-width/all-cut theorem, one-sided nonexistence theorem, cap-pair exclusion, or P196 resolution is claimed. `Prefix17307` stayed inactive. Historical migration 和 actual1000 records below remain intact; their unfinished cursors must not restart this now-finished query. The broader symbolic SpatialFourRigidity proof remains separately pending.

'''
    title,rest=text.split('\n',1);p.write_text(title+'\n\n'+banner+rest.lstrip('\n'))
    files=[]
    for p in sorted(OUT.rglob('*')):
        if p.is_file():
            b=p.read_bytes();files.append({'path':p.relative_to(OUT).as_posix(),'bytes':len(b),
              'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()})
    inventory={'prefix':'research/checkpoints/d13-path-left13-integration','files':files,'file_count':len(files),'bytes':sum(x['bytes']for x in files)}
    (OUT.parent/'FINAL_UPLOAD_MANIFEST.json').write_text(json.dumps(inventory,separators=(',',':'))+'\n')
    print(json.dumps({'files':len(files),'bytes':inventory['bytes'],'final_result_sha256':sha(OUT/'FINAL_COMPUTATIONAL_RESULT.json'),
      'final_cursor_gzip_sha256':sha(compressed),'final_cursor_gzip_bytes':compressed.stat().st_size}))

if __name__=='__main__':main()
