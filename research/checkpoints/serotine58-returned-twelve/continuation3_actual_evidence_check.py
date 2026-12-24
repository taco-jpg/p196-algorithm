import argparse, hashlib, importlib.util, json, pathlib, sys
root=pathlib.Path('/tmp/p196-c3-control')
sys.path.insert(0,str(root))
spec=importlib.util.spec_from_file_location('continuation3_runner',root/'runner.py')
module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
gate=module.Gate(argparse.Namespace(pins=str(root/'pins.json'),work=str(root/'evidence_check_work'),output=str(root/'evidence_check_receipt')))
gate.dependencies={row['module']:row for row in gate.p['dependencies']}
gate.archive_members={entry['member']:entry for row in gate.p['dependencies'] for entry in [row['lean'],row['olean']]}
gate.sources={}
for row in gate.p['modules']:
 data=gate.packet_file(row['source_file']).read_bytes()
 assert len(data)==row['source_bytes'] and hashlib.sha256(data).hexdigest()==row['source_sha256']
 gate.sources[row['module']]=data.decode()
for relative in ['runner.py','runtime_reuse.py','lean_source.py']:
 assert hashlib.sha256(gate.packet_file(relative).read_bytes()).hexdigest()==gate.p['prepared_files'][relative]
gate.validate_original_provenance()
gate.validate_prior_target_prefix()
gate.validate_failed_continuation()
gate.validate_fourth_acceptance()
reached,new,reused=set(),set(),set()
remaining=list(module.MODULES)
while remaining:
 name=remaining.pop()
 if name in gate.sources:
  if name in new:continue
  new.add(name);remaining.extend(module.project_imports(gate.sources[name]));continue
 if name in gate.reused_sources:
  if name in reused:continue
  reused.add(name);remaining.extend(module.project_imports(gate.reused_sources[name]));continue
 if name in reached:continue
 assert name in gate.dependencies,name
 reached.add(name);remaining.extend(x for x in gate.dependencies[name]['imports'] if x.startswith('P196.'))
assert len(reached)==128 and new==set(module.MODULES) and reused=={module.FOURTH_MODULE}
assert len(gate.archive_members)==262
assert len(gate.prior_prefix_payload)==6
assert gate.report['reused_endpoint_count']==20 and len(gate.report['reused_modules'])==3
assert gate.report['native_processes_started']==0
gate.report.update(status='ACTUAL_EVIDENCE_REUSE_CHECK_PASSED_NO_NATIVE',
 source_preflight_passed=False, full_original_archive_preflight_executed=False,
 checked_actual_artifacts=[51655714232,51658421123,51661153538],
 pending_target_count=2,pending_endpoint_count=8,accepted_context_object_count=131,
 original_dependency_graph_metadata_only=True, original_dependency_payload_not_read=True,
 explanation='Individual original-provenance and exact-artifact reuse validators executed against actual archived bytes. Source/import graph metadata checked. Full hosted preflight, live API guard, runtime restoration, Lean, checker and imported audits were not executed.')
gate.save()
print(json.dumps({'status':gate.report['status'],'native_invocations':0,'reused_modules':gate.report['reused_modules'],'reused_endpoints':20,'old_dependency_graph_count':len(reached),'pending_modules':sorted(new),'accepted_context_objects':131,'full_original_archive_preflight_executed':False,'receipt_sha256':hashlib.sha256((root/'evidence_check_receipt/receipt.json').read_bytes()).hexdigest()}))
