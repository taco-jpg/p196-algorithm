"""Durable source-only preparation capsule; not a native intake seal."""
from pathlib import Path
import ast,base64,hashlib,io,json,zipfile
S=Path(__file__).resolve().parent
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root106-three-three-five-native-v1')
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def rec(p):return dict(path=str(p),**dig(p.read_bytes()))
def write(p,j):p.write_text(json.dumps(j,indent=2,ensure_ascii=False)+'\n')
assert not (W/'stage').exists() and not (W/'controls/config.json').exists() and not (W/'controls/manifest.json').exists()
subjects=[]
for p in sorted(W.rglob('*')):
 if not p.is_file() or '__pycache__' in p.parts:continue
 assert not p.is_symlink()
 subjects.append(dict(member='native_context/'+str(p.relative_to(W)),absolute_source=str(p),**dig(p.read_bytes())))
for p in sorted(S.glob('*.py')):subjects.append(dict(member='preparation/'+p.name,absolute_source=str(p),**dig(p.read_bytes())))
bio=io.BytesIO()
with zipfile.ZipFile(bio,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for r in subjects:
  info=zipfile.ZipInfo(r['member'],(1980,1,1,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
  z.writestr(info,Path(r['absolute_source']).read_bytes())
b=bio.getvalue()
with zipfile.ZipFile(io.BytesIO(b)) as z:
 assert z.testzip() is None and z.namelist()==[r['member'] for r in subjects]
 for r in subjects:assert dig(z.read(r['member']))=={k:r[k] for k in ['bytes','sha256','git_blob']}
parts=[]
for i in range(0,len(b),600000):
 piece=b[i:i+600000];p=S/('template_archive_part_%02d.json'%(i//600000))
 write(p,dict(schema='p196.335.source-only-template-carrier.v1',index=i//600000,offset=i,bytes=len(piece),sha256=hashlib.sha256(piece).hexdigest(),data_base64=base64.b64encode(piece).decode()))
 parts.append(rec(p))
direct=[W/'controls/common.template.py',W/'controls/provider_authority.py',W/'controls/source_peer.py',W/'controls/run_three_three_five.py',W/'prepare_recovery.py',W/'preflight.py',W/'seal_controls.py',W/'reference/common_template_edits.json',W/'reference/runner_edits.json',W/'seed_inputs.json',S/'assemble_seed.py',S/'build_control_templates.py',S/'build_preflight_seal.py',S/'capture_template_packet.py']
for p in direct:
 if p.suffix=='.py':ast.parse(p.read_text())
record=dict(schema='p196.335.source-only-preparation-capsule.v1',status='COMPLETE_TEMPLATE_WAITING_EXACT621_ACTUAL_ACCEPTANCE',
 intended_control_root=str(W),source='92d5a2360e4a6c0c98270ff6ddb201256ad236eb',audit='ec1aad24fd0a5b289bdf7d6818b16f4730008c1c',source_peer='85db0dde1a8e3ccd97bfe250f97baccfdc66fc3b',
 frozen_old124_plan='65cbef96e2bfc8f02f646ce51d3e533e00531e3d',required_parent_source='c3c669cf0e0784cdb4a8ef49f1d8a680bfd3658d',required_parent_audit='5c31c07e1630108a2e4803d7d5d40156b11f2a0d',
 original621_manifest_sha256='9baf3c8cfc1dc70a9b8de822ecf351da6c3d0064bd5e8ff84055eefeb3c9fbf4',
 files=[rec(p) for p in direct]+parts,archive=dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),members=len(subjects),member_index=subjects),
 observed_prepare_guard=dict(status='WAITING_EXACT621_ACTUAL_ACCEPTANCE',missing=['stage/accepted.json','stage/completion.json'],stage_created=False,config_created=False),
 parsed_python_files=sum(p.suffix=='.py' for p in direct),complete_four_gate_block_literal=True,complete_check_inputs_literal=True,
 original124_rows_must_remain_literal=True,old_historical_three_gate_qualification_preserved=True,native_actions=0,accepted_provider_rebuilds=0,accepted_provider_replays=0,
 scope_after_actual_parent=dict(providers=125,nodes=126,targets=1,full_theorems=5,predicates=0,axiom_endpoints=5),
 limits=dict(seconds_per_action=1200,address_space_bytes=8589934592,threads=1),execution_owner='/root',
 readiness_claim=False,frozen_native_manifest_exists=False,original_pending_source_plan_unchanged=True)
write(S/'template_packet_map.json',record)
print(json.dumps(dict(map=rec(S/'template_packet_map.json'),payloads=len(record['files']),archive_bytes=len(b),members=len(subjects),status=record['status'])))
