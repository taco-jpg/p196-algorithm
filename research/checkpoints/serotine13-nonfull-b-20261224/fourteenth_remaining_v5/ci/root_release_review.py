from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,tarfile
p=Path(__file__).resolve().parents[1];g=p/'gate';c=p/'ci'
old=p.parent/'nonfull_b_fourteenth_remaining_v5';sha=lambda b:hashlib.sha256(b).hexdigest()
a=json.loads((g/'pins.json').read_text());b=json.loads((old/'gate/pins.json').read_text())
assert b['preparation_hold'] is True and a['preparation_hold'] is False
expected=dict(b);expected['preparation_hold']=False;assert a==expected
assert sha((g/'pins.json').read_bytes())=='1e0c166e82cd7d5c148e8472c50aada4af2eff044a14ad0f9904334dab195bb2'
for path,h in a['prepared_files'].items():
    x=(g/path).read_bytes();assert sha(x)==h and x==(old/'gate'/path).read_bytes()
archive=c/'packet.tar.gz';assert archive.stat().st_size==596448
assert sha(archive.read_bytes())=='90d2a632315d71e10b426513c8aedcd8ac3a27d42aff54a1251eeac55ae01b84'
m=json.loads((c/'MANIFEST.json').read_text())
with tarfile.open(archive,'r:gz') as z:
    assert len(z.getmembers())==len({v.name for v in z.getmembers()})==179
    for row in m['files']:
        data=z.extractfile(row['path']).read()
        assert len(data)==row['bytes'] and sha(data)==row['sha256']
        assert data==(g/row['path']).read_bytes()==(c/'materialized_packet'/row['path']).read_bytes()
old_y=(old/'ci/serotine13-fourteenth-remaining-v5.yml.txt').read_text()
new_y=(c/'serotine13-fourteenth-remaining-v5.yml').read_text()
old_archive=sha((old/'ci/packet.tar.gz').read_bytes());new_archive=sha(archive.read_bytes())
assert new_y==old_y.replace(old_archive,new_archive).replace(sha((old/'ci/MANIFEST.json').read_bytes()),sha((c/'MANIFEST.json').read_bytes())).replace('archive.stat().st_size == 596449','archive.stat().st_size == 596448')
assert sha(new_y.encode())=='cd8658dbc39449ea4421afa0f964526e6926f79169200f287e2ee567c4f22be0'
r=json.loads((c/'archive_preflight_execution.json').read_text());assert r['exit']==r['actual_native_processes']==0
for stream in ['stdout','stderr']:assert sha((c/('archive_preflight.'+stream)).read_bytes())==r[stream+'_sha256']
assert sha((c/'root_control_review.json').read_bytes())=='dcf521bc2fabec5c741cab09d7bd6dc4c6a68c688362f0e812932edde1dd74e3'
out={'status':'EXACT_HOLD_ONLY_RELEASE_REVIEW_PASSED_NATIVE_PENDING','at_utc':datetime.now(timezone.utc).isoformat(),
 'scope':[10,21],'unchanged_prepared_inputs':177,'archive_members':179,
 'sole_pins_change':'preparation_hold true to false','workflow_delta':'archive/manifest SHA256 repins and archive byte count only',
 'actual_extracted_preflight_exit':0,'new_native_processes':0,'ref_mutations':0,
 'pins_sha256':sha((g/'pins.json').read_bytes()),'archive_sha256':new_archive,'workflow_sha256':sha(new_y.encode()),
 'held_parent':'0011ef8a865da3746e61c6e18e7a6514c0e9d03f','P196_verdict':'UNRESOLVED'}
f=c/'root_release_review.json';f.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'status':out['status'],'sha256':sha(f.read_bytes()),'native':0}))
