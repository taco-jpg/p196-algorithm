#!/usr/bin/env python3
"""Metadata-only staging against the independently fetched current Git tree."""
from pathlib import Path
import hashlib,json,os,time
ROOT=Path('/tmp/p196_completion28_root_checkout')
EVIDENCE=Path('/tmp/p196_completion28_peer_review_cf685837')
DEST=EVIDENCE/'checkout'
TREE=json.loads((EVIDENCE/'actual_tree_file_bindings.json').read_text())
SUP={x['path']:x for x in json.loads((EVIDENCE/'remote_supplemental_files.json').read_text())}
PREFIX='research/checkpoints/ffba-left-tail-verified52/completion28-hosted-20261224'
assert len(TREE)==737 and len({x['path'] for x in TREE})==737
assert len(SUP)==8
rows=[]
started=time.monotonic()
for item in TREE:
    rel=item['path']; src=ROOT/rel; dest=DEST/rel
    assert not rel.startswith('/') and '..' not in Path(rel).parts
    assert item['mode']=='100644'
    assert dest.suffix not in {'.olean','.ilean','.a','.o','.so','.zip','.gz'}
    if src.is_file():
        data=src.read_bytes(); origin='root_metadata_checkout'
    else:
        assert rel in SUP,rel
        data=SUP[rel]['content'].encode('utf-8'); origin='exact_remote_published_supplement'
        assert hashlib.sha256(data).hexdigest()==SUP[rel]['sha256']
    blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
    assert len(data)==item['utf8_bytes'],rel
    assert blob==item['git_blob_sha'],rel
    dest.parent.mkdir(parents=True,exist_ok=True)
    if dest.exists():
        assert dest.read_bytes()==data,rel
    elif origin=='root_metadata_checkout':
        os.link(src,dest)
    else:
        dest.write_bytes(data)
    rows.append(dict(item,sha256=hashlib.sha256(data).hexdigest(),origin=origin))
control=json.loads((DEST/PREFIX/'control_manifest.json').read_text())
pins=control['files']
assert len(pins)==726 and len({p['path'] for p in pins})==726
by={x['path']:x for x in rows}
for p in pins:
    assert p['path'] in by,p['path']
    assert by[p['path']]['sha256']==p['sha256'],p['path']
    assert by[p['path']]['utf8_bytes']==p['bytes'],p['path']
counts={
 'source':sum('/completion28-source-20261224/' in p for p in by),
 'intake':sum('/accepted417-intake-controls-20261224/' in p for p in by),
 'published_controls':sum('/completion28-hosted-20261224/' in p for p in by)+sum(p=='.github/workflows/ffba-completion28.yml' for p in by),
 'downloader':sum(p.endswith('/accepted222-artifact-inventory-preparation-20261224/inventory.py') for p in by)}
assert counts=={'source':122,'intake':595,'published_controls':19,'downloader':1},counts
result={
 'schema':'completion28-peer-metadata-stage/v1','status':'PASS',
 'candidate_commit':'cf6858376addc248dd8d5545b890ed8effb82a71',
 'candidate_tree':'a34997df55a70a798c0585922aca24553cd2b922',
 'execution_context':'LOCAL_NATIVE_METADATA_ONLY',
 'actual_tree_files':len(rows),'execution_pins':len(pins),'counts':counts,
 'root_metadata_files_hardlinked':sum(r['origin']=='root_metadata_checkout' for r in rows),
 'remote_published_supplements':sum(r['origin']=='exact_remote_published_supplement' for r in rows),
 'data_file_bytes':sum(r['utf8_bytes'] for r in rows),
 'elapsed_seconds':time.monotonic()-started,
 'prepare_calls':0,'read_intake_calls':0,'proof_calls':0,'artifact_downloads':0,
 'object_bytes_read':0,'ref_mutations':0,'files':rows}
(EVIDENCE/'stage_result.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='files'},indent=2))

