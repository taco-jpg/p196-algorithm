#!/usr/bin/env python3
"""Data-only actual pending-input preflight; no constructor/main/native/network/hosted identity."""
from pathlib import Path
import copy,datetime,hashlib,importlib.util,json,os,socket,subprocess,sys,time,urllib.request
sys.dont_write_bytecode=True
P=Path('/workspace/scratch/6c01021eb5e1/physical_visible_return_held_v2')
counts=dict(constructor=0,main=0,native=0,network=0,release_or_restore=0)
def deny(kind,name):
 def blocked(*a,**k):
  counts[kind]+=1
  raise AssertionError('FORBIDDEN_DATA_PREFLIGHT_CALL:'+name)
 return blocked
subprocess.Popen=deny('native','Popen')
subprocess.run=deny('native','run')
os.system=deny('native','os.system')
urllib.request.urlopen=deny('network','urlopen')
urllib.request.OpenerDirector.open=deny('network','OpenerDirector.open')
socket.socket.connect=deny('network','socket.connect')
now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
started=now()
sys.path.insert(0,str(P))
spec=importlib.util.spec_from_file_location('physical_four_pending_preflight',P/'controller.py')
c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
c.PhysicalVisibleReturnGate.__init__=deny('constructor','Gate.__init__')
c.main=deny('main','main')
g=object.__new__(c.PhysicalVisibleReturnGate)
g.packet=P;g.pins_path=P/'pins.json';g.p=json.loads(g.pins_path.read_text())
g.started_monotonic=time.monotonic();g.extra_payload={};g.source_map={}
g.report=dict(status='DATA_ONLY_PREFLIGHT_REQUESTED',native_processes_started=0,target_compilations=0,
 target_replays=0,imported_audits=0,dependency_compilations=0,dependency_replays=0)
saved=[]
g.save=lambda:saved.append(copy.deepcopy(g.report))
for n in ['run_native']:setattr(g,n,deny('native',n))
for n in ['api','fetch_blob','download','fetch']:setattr(g,n,deny('network',n))
for n in ['release_and_dedup','restore_accepted_dependencies','restore_runtime','verify_targets']:
 setattr(g,n,deny('release_or_restore',n))
held=None;failure=None
try:g.preflight()
except c.Hold as exc:held=str(exc)
except Exception as exc:failure=dict(type=type(exc).__name__,message=str(exc))
b=json.loads((P/'pending_input_bindings.json').read_text());a=b['absolute_visible_cycle']
pending=['P196.UniformSixRelaxationProbe.StationaryClockVisibleCycleCoreAbsolute']
nulls=['observed_current_run','artifact','object','master_receipt','module_receipt','accepted_transport']
checks=dict(
 actual_expected_hold=held is not None and failure is None,
 all_four_source_and_full_type_checks_passed=g.report.get('local_target_source_and_full_type_metadata_passed') is True,
 target_modules_exact=list(getattr(g,'sources',{}))==c.MODULES,
 exact_reachable369_dependency_pairs=len(getattr(g,'rows',{}))==369,
 exact373_source_nodes=g.report.get('complete_source_closure_count')==373,
 accepted368_pending1=g.report.get('known_accepted_dependency_pairs')==368 and g.report.get('pending_accepted_input_receipts')==pending,
 only_absolute_pending=getattr(g,'pending_extra_modules',None)==pending,
 absolute_all_actual_receipt_object_slots_null=all(a[k] is None for k in nulls),
 absolute_no_endpoint_acceptance_claim=b['accepted_absolute_endpoints_claimed']==0,
 complement_four_endpoints_actually_reused=b['accepted_clock_endpoints_claimed']==4 and g.report.get('additional_accepted_input_reuse',{}).get('P196.UniformSixRelaxationProbe.StationaryClockComplement',{}).get('original_run')==51683747903,
 preparation_hold_stays_true=g.p['preparation_hold'] is True and g.p['release_reference'] is None,
 no_clock_core_import='P196.UniformSixRelaxationProbe.StationaryClockCore' not in getattr(g,'rows',{}),
 zero_prohibited_calls=not any(counts.values()))
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
r=dict(schema='p196-r62-physical-four-held-data-only-preflight-v2',
 status='EXPECTED_ABSOLUTE_RECEIPT_HOLD_AFTER_SOURCE_AND_GRAPH_PASS' if all(checks.values()) else 'DATA_ONLY_PREFLIGHT_FAILED',
 started_at_utc=started,finished_at_utc=now(),packet=str(P),
 controller_sha256=sha(P/'controller.py'),pins_sha256=sha(P/'pins.json'),
 preflight_script_sha256=sha(Path(__file__)),
 workflow_sha256=sha(P/'serotine62-physical-visible-return.yml.txt'),
 reviewed_engine_sha256=sha(P/'reviewed_runner.py'),prepared_file_count=len(g.p['prepared_files']),
 checks=checks,hold_message=held,failure=failure,prohibited_call_counts=counts,
 constructor_invoked=False,main_invoked=False,hosted_identity_set=False,
 accepted_proof_actions=0,dependency_tree_materialized=False,source_only_no_new_lean_acceptance=True,
 saved_report_count=len(saved),controller_report=g.report)
out=P/'reviews/pending_source_preflight.json';out.parent.mkdir(parents=True,exist_ok=True)
out.write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
raise SystemExit(0 if all(checks.values()) else 1)

