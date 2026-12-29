#!/usr/bin/env python3
"""Materialize exact reviewed text and historical metadata without executing proofs."""
from pathlib import Path
import json,os
from io_exact import blob,exact,relative,write_new
D=Path(__file__).resolve().parent
control=json.loads((D/'activation_policy.json').read_bytes())
repo=Path(os.environ['GITHUB_WORKSPACE']).resolve();P=repo/control['original_packet_path']
p=json.loads((P/'hosted/activation_policy.json').read_bytes());W=Path(p['workspace']);H=Path(p['custody_root'])
assert W==Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root116-two-normalization-hosted-v1')
assert not W.exists() and not H.exists()
W.mkdir(mode=0o700,parents=True);H.mkdir(mode=0o700,parents=True);cache=H/'blobs'
manifest_raw=(P/'hosted/payload_manifest.json').read_bytes();exact(manifest_raw,control['selected_payload_manifest']);m=json.loads(manifest_raw)
assert m['schema']==1 and isinstance(m['entries'],list) and m['entries']
repo=Path(os.environ['GITHUB_WORKSPACE']).resolve()
rows=[]
for row in m['entries']:
 relative(row['path']);relative(row['staged_relative_path'])
 assert row['path'].startswith(p['packet_path']+'/')
 b=(repo/row['path']).read_bytes();wanted=dict(bytes=row['bytes'],sha256=row['sha256'],git_blob=row['git_blob_sha1'])
 exact(b,wanted);write_new(W/row['staged_relative_path'],b);rows.append(dict(relative_path=row['staged_relative_path'],**wanted))
for row in m['original_referenced_files']:
 relative(row['relative_path']);b=blob(row,cache);write_new(W/row['relative_path'],b);rows.append(row)
for name,row in p['repository_files'].items():
 if name.startswith('hosted/'):
  b=(D.parent/'reference/original_payload_manifest.json.txt').read_bytes() if name=='hosted/payload_manifest.json' else (P/name).read_bytes()
  if name!='hosted/activation_policy.json':exact(b,row)
  write_new(W/name,b)
inventory_raw=(P/'hosted/metadata_inventory.json').read_bytes();exact(inventory_raw,p['metadata_inventory']);inventory=json.loads(inventory_raw)
assert [x['root'] for x in inventory['roots']]==p['immutable_metadata_roots']
historical=[]
for root in inventory['roots']:
 B=Path(root['root']);assert not B.exists();B.mkdir(parents=True,mode=0o700)
 for row in root['files']:
  relative(row['relative_path']);b=blob(row,cache);write_new(B/row['relative_path'],b);historical.append(dict(root=str(B),**row))
cpu=sorted(os.sched_getaffinity(0));assert cpu
(W/'input/hosted_cpu.json').write_text(json.dumps(dict(schema='p196.hosted.single-cpu-location.v1',available_cpus=cpu,selected_cpu=cpu[0],cpu_count=1,original_host_cpu=7,location_delta_only=True,gate_limits_unchanged=True),indent=2)+'\n')
(W/'input/hosted_materialization.json').write_text(json.dumps(dict(status='EXACT_TEXT_AND_HISTORICAL_METADATA_RESTORED',owned_or_referenced_context_files=len(rows),historical_metadata_files=len(historical),rows=rows,historical_metadata=historical,native_actions=0,provider_rebuilds=0,provider_replays=0),indent=2)+'\n')
print(json.dumps({'status':'EXACT_TEXT_AND_HISTORICAL_METADATA_RESTORED','context_files':len(rows),'historical_metadata_files':len(historical),'native_actions':0}))
