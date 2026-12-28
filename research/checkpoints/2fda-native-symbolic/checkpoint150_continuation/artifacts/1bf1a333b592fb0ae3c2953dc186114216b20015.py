#!/usr/bin/env python3
"""Copy exact existing accepted members and materialize reviewed candidate Git blobs."""
from pathlib import Path
import hashlib, json, stat, subprocess
ROOT=Path('/workspace/scratch/2fda1e9ac317').resolve(strict=True)
BASE=ROOT/'native-core27';P=json.loads((BASE/'plan001.json').read_text())
SHARED=ROOT/'native-shared/accepted189';CACHE=ROOT/'native-eighteen/transport-git'
def pin(b):return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def write_new(path,data):
    assert not path.exists();path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(data);path.chmod(0o444)
rows=[]
for row in P['accepted']:
    for kind,prefix,suffix,destprefix in [('source','sources','.lean','accepted/sources'),('object','lib','.olean','lib')]:
        rel=Path(row['module'].replace('.','/')+suffix);original=SHARED/prefix/rel
        assert original.is_file() and not original.is_symlink() and original.stat().st_nlink==1
        assert stat.S_IMODE(original.stat().st_mode)==0o444
        data=original.read_bytes();assert pin(data)==row[kind+'_pin']
        dest=BASE/destprefix/rel;write_new(dest,data)
        assert dest.stat().st_ino!=original.stat().st_ino
        rows.append({'module':row['module'],'kind':kind,'original':str(original),'destination':str(dest),'pin':pin(data)})
for row in P['targets']:
    data=subprocess.check_output(['git','--git-dir',str(CACHE),'cat-file','blob',row['source_pin']['blob']])
    assert pin(data)==row['source_pin'];write_new(BASE/'sources'/(row['module'].replace('.','/')+'.lean'),data)
report={'schema':'p196.native.core27.input-preparation.v1','status':'PASS','plan':pin((BASE/'plan001.json').read_bytes()),'accepted_pairs':len(P['accepted']),'accepted_members':len(rows),'accepted_bytes':sum(x['pin']['bytes'] for x in rows),'targets':len(P['targets']),'candidate_source_bytes':sum(x['source_pin']['bytes'] for x in P['targets']),'rows':rows,'new_hydration':False,'new_decoding':False,'accepted_rebuilds':0,'proof_invocations':0,'actual196_resolved':False}
(BASE/'preparation001.json').write_text(json.dumps(report,indent=2)+'\n');(BASE/'plan001.json').chmod(0o444)
print(json.dumps({k:report[k] for k in ['status','accepted_pairs','accepted_members','accepted_bytes','targets','candidate_source_bytes']}))
