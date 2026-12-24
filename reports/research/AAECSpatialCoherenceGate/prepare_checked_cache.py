"""Retain only source/object pairs with complete accepted target receipts."""
from pathlib import Path
import hashlib,json,os,shutil
ROOT=Path(os.environ['RUNNER_TEMP'])/'aaec-spatial-target-evidence'
DEST=Path(os.environ['RUNNER_TEMP'])/'aaec-spatial-checked-target-cache'
DEST.mkdir(parents=True,exist_ok=True)
report_path=ROOT/'TARGET_GATE_REPORT.json'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
record={'scope':'accepted target leaf storage only; future consumers must verify dependencies independently','accepted':[],'unaccepted_objects_copied':False,'native_work_started':False}
if report_path.is_file():
    raw=report_path.read_bytes()
    report=json.loads(raw)
    if any(row.get('passed') for row in report.get('targets',{}).values()):
        assert report['official_checker_commit']=='e11f65c651edd58d68ba260015d2bfde5102cd7f'
        assert report['compiler_binary_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
        assert report['official_checker_binary_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
    for module,row in report.get('targets',{}).items():
        if not row.get('passed'): continue
        assert module in report['requested_modules']
        assert row['source_unchanged'] is True
        assert len(row['steps'])==2 and all(s['exit']==s['native_returncode']==0 for s in row['steps'])
        assert row['compiled_olean_sha256']==row['post_replay_olean_sha256']
        assert all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in row['axioms'].values())
        stem=Path(*module.split('.'))
        src=ROOT/'overlay'/stem.with_suffix('.lean')
        obj=ROOT/'overlay'/stem.with_suffix('.olean')
        assert sha(src)==row['source_sha256'] and sha(obj)==row['compiled_olean_sha256']
        for p in [src,obj]:
            target=DEST/'overlay'/p.relative_to(ROOT/'overlay')
            target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(p,target)
            assert sha(target)==sha(p)
        record['accepted'].append({'module':module,'source_sha256':row['source_sha256'],'object_sha256':row['compiled_olean_sha256'],'recovery':row.get('recovery_of_previously_verified_object',False),'prior_object_equal':row.get('recovered_object_matches_prior')})
    (DEST/'TARGET_GATE_REPORT.json').write_bytes(raw)
    if (ROOT/'verification').is_dir():
        shutil.copytree(ROOT/'verification',DEST/'verification',dirs_exist_ok=True)
    record['gate_report_sha256']=sha(report_path)
else:
    record['report_status']='NO_GATE_REPORT_OBSERVED'
(DEST/'CACHE_CONTENTS.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record),flush=True)
