#!/usr/bin/env python3
"""Assemble remaining3 pinned source controls. No network or native entry point."""
import argparse, ast, copy, json, textwrap
from pathlib import Path
from derive_common_outer_export import PRE, PUBLIC_PREFIX, TASK, SCOPE, SCOPE_SHA
from derive_common_outer_export import need, pin, sha, canonical, once, assignment, exact_input, inverse_delta

REQUIRED = {
 'prefix83_resource_observer.py','core_delta.json','prepare_host_inputs.py',
 'prepare_remaining3_host_inputs.py','prefix83_transport_common.py',
 'prefix83_materializer.py','prefix83_guard_checks.py','prefix83_preflight.py',
 'prefix83_grant_bridge.py','prefix83_native_outer.py','prefix83_terminal_export.py',
 'independent_source_review.json','original_core.json','delta6_carrier.json',
 'previous_ng9_delta.json','materialize_original_pairs.py',
 'reassemble_carrier_from_parts.py','six_pair_index.json',
 'carrier.part-0000.utf8','carrier.part-0001.utf8',
 'carrier.part-0002.utf8','carrier.part-0003.utf8'}

def source_assignment(text, name):
 node = next(n for n in ast.parse(text).body if isinstance(n,ast.Assign)
             and any(isinstance(t,ast.Name) and t.id==name for t in n.targets))
 return ast.literal_eval(node.value)

def main():
 p=argparse.ArgumentParser();p.add_argument('--bindings',type=Path,required=True)
 p.add_argument('--output',type=Path,required=True);a=p.parse_args()
 b=json.loads(a.bindings.read_bytes())
 need(set(b)=={'manifest','gate','authority','sources','guard_names'},'Exact assembly binding roles')
 mr=exact_input(b['manifest'],'manifest');gr=exact_input(b['gate'],'gate')
 ar=exact_input(b['authority'],'authority');m=json.loads(mr)
 need(m['activation_enabled'] is False and m['native_scope_sha256']==SCOPE_SHA
      and m['accepted_input_count']==89 and m['new_module_count']==3
      and m['endpoint_count']==12 and m['full_audit_argument_count']==154,'Exact inactive scope')
 need(set(b['sources'])==REQUIRED,'Complete immutable source set')
 inputs={n:exact_input(row,n) for n,row in b['sources'].items()};sources_bytes=copy.deepcopy(inputs)
 review_raw=inputs['independent_source_review.json'];review=json.loads(review_raw)
 need(review['controller_sha256']==sha(gr) and review['inactive_manifest_sha256']==sha(mr)
      and review['failed_checks']==0 and review['blockers']==[] and review['native_calls']==0
      and review['status'].startswith('PASS_SOURCE_ONLY'),'Exact independently reviewed core')
 need(sha(inputs['prepare_host_inputs.py'])=='764b562b58edd05154b74394183b1a67c2ec21ab66b5e51f4ddaabbbf3187396'
      and sha(inputs['previous_ng9_delta.json'])=='3e23cb2809991f0ba7d4abaa3336a31b4c094d3c9c5727b1cc9c1e5bca897350','Original83 inputs')
 need(sha(inputs['six_pair_index.json'])=='b357a70ec3400b56e64f39999d8d06e95648f5e9d293aff9e0b5cc5770d075d5','Original pair index')
 ix=json.loads(inputs['six_pair_index.json']);carrier=b''.join(inputs[r['filename']] for r in ix['parts'])
 need(len(carrier)==6951335 and sha(carrier)=='689e61a44e7b3065dd84071c07c6f2bc19d82d2d3d3b1078f27b2a4e3a3f41df','Exact complete pair carrier')
 output={};binding_deltas=[]
 common_sha=sha(inputs['prefix83_transport_common.py'])
 for name in ('prefix83_materializer.py','prefix83_guard_checks.py','prefix83_preflight.py','prefix83_grant_bridge.py'):
  before=inputs[name].decode();text=before;value=source_assignment(text,'COMMON_SHA')
  need(value is None or value==common_sha,'Only explicit unbound or exact COMMON pin')
  if value is None:text=assignment(text,'COMMON_SHA',common_sha)
  if name in ('prefix83_preflight.py','prefix83_grant_bridge.py'):
   guard_sha=sha(sources_bytes['prefix83_guard_checks.py'])
   old_guard=source_assignment(text,'GUARD_SHA')
   need(old_guard is None or old_guard==guard_sha,'Only explicit unbound or exact guard pin')
   if old_guard is None:text=assignment(text,'GUARD_SHA',guard_sha)
  ast.parse(text,filename=name);sources_bytes[name]=text.encode();output[name]=text.encode()
  binding_deltas.append({'path':name,'before':pin(inputs[name]),'after':pin(text.encode()),'changes':inverse_delta(before,text)})
 active=copy.deepcopy(m);active['activation_enabled']=True
 cfg=json.loads((PRE/'prefix83_config.template.json').read_bytes())
 cfg.update(schema='manager231-hosted-c3-ng9-remaining3-89-transport-v1',
  authority_sha256=sha(ar),core_manifest_sha256=sha(mr),core_payload_sha256=sha(inputs['core_delta.json']),
  gate_sha256=sha(gr),host_adapter_sha256=sha(inputs['prepare_remaining3_host_inputs.py']),
  native_scope=copy.deepcopy(SCOPE),native_scope_sha256=SCOPE_SHA,public_prefix=PUBLIC_PREFIX)
 owner=m['execution_authority']
 need(type(owner['native_allocation_event']) is int and owner['native_allocation_event']>8492,'Genuine fresh source allocation')
 owner_keys=('native_task_id','native_fence','native_owner_agent_number','executor_agent_number',
             'native_allocation_event','current_scope_event','priority_order_event')
 cfg['future']={'active_manifest_bytes':len(canonical(active)),'active_manifest_sha256':sha(canonical(active)),
  'allocation_record':{k:m['native_allocation_receipt'][k] for k in ('bytes','sha256')},
  'execution_authority':{k:owner[k] for k in owner_keys},
  'independent_source_review':{k:pin(review_raw)[k] for k in ('bytes','sha256')},
  'preflight_guard_program_sha256':sha(sources_bytes['prefix83_guard_checks.py']),
  'reviewed_inactive_manifest_sha256':sha(mr),'workflow_source_head':None}
 need(cfg['transport_enabled'] is False and cfg['native_grant'] is None and cfg['actual_executable_review'] is None,'No future authority')
 protocol={'schema':'manager231-remaining3-closed-transport-protocol-v1','status':'SOURCE_ONLY_NOT_NATIVE_AUTHORIZATION',
  'native_calls':0,'original196':'UNRESOLVED','native_task':TASK,'native_fence':1,
  'source_allocation_event':owner['native_allocation_event'],'predecessor_cleanup_event':8476,'predecessor_checked_event':8492,
  'native_scope':SCOPE,'native_scope_sha256':SCOPE_SHA,'source_manifest':pin(mr),'source_review':pin(review_raw),
  'source_payload':pin(inputs['core_delta.json']),'configuration_factory_mutations':['transport_enabled','future.workflow_source_head'],
  'active_packet_mutations':['activation_enabled'],'public_prefix':PUBLIC_PREFIX,'execution_authority_operational_keys':list(owner_keys),
  'fresh_current_host_required':True,'fresh_scope_order_census_grant_required':True,'resource_limits':m['resource_limits'],
  'old_dependency_builds':0,'old_dependency_replays':0,'native_engine_unchanged':True,
  'export_limits':{'per_file_bytes':67108864,'raw_total_bytes':100663296,'total_bytes':150994944,'rows':512}}
 output['prefix83_config.template.json']=canonical(cfg);output['prefix83_protocol.json']=canonical(protocol)
 sources_bytes.update(output)
 old_writer=(PRE/'acquire_ng9_sources.py').read_text();old_sources=source_assignment(old_writer,'SOURCES')
 order=[r['path'] for r in old_sources]+sorted(set(sources_bytes)-{r['path'] for r in old_sources})
 need(len(order)==len(set(order)) and set(order)==set(sources_bytes),'Exact complete source order')
 sources=[{'path':n,**pin(sources_bytes[n])} for n in order]
 writer=assignment(old_writer,'SOURCES',sources);output['acquire_remaining3_sources.py']=writer.encode()
 original=(PRE/'workflow.enabled.yml').read_text()
 marker="          python3 -I -B - <<'PY'\n";start=original.index(marker)+len(marker);end=original.index('          PY\n',start)
 need(textwrap.dedent(original[start:end])==old_writer,'Exact inherited inline acquisition')
 wf=original;by_name={r['path']:r for r in sources}
 # Rebind old call sites first: the newly inserted previous_ng9_delta must retain
 # the historical core delta hash rather than inherit the new core's hash.
 for row in old_sources:
  if row['path'] in by_name:wf=wf.replace(row['sha256'],by_name[row['path']]['sha256'])
 start=wf.index(marker)+len(marker);end=wf.index('          PY\n',start)
 wf=wf[:start]+textwrap.indent(writer,'          ')+wf[end:]
 old_line='            --delta6-carrier "$BRIDGE_ROOT/delta6_carrier.json" \\\n'
 wf=once(wf,old_line,'            --original83-delta "$BRIDGE_ROOT/previous_ng9_delta.json" \\\n'+old_line)
 start=wf.index('      - name: Admit the exact original83 DATA inputs\n')
 end=wf.index('      - name: Run prefix83 DATA guards',start)
 host=(Path(__file__).parent/'remaining3_admission_step.yml').read_text()
 host=host.replace('REMAINING_MANIFEST_SHA',sha(mr)).replace('REMAINING_GATE_SHA',sha(gr))
 need('REMAINING_' not in host,'All host-step pins are actually bound')
 wf=wf[:start]+host+wf[end:]
 wf=once(wf,'--host-adapter "$BRIDGE_ROOT/prepare_host_inputs.py"','--host-adapter "$BRIDGE_ROOT/prepare_remaining3_host_inputs.py"')
 wf=once(wf,'name: manager231 DATA recovery then separately authorized NG9\n',
            'name: manager231 DATA recovery then separately authorized remaining NG9 three\n')
 true_gate='    if: '+chr(36)+'{{ true }}\n';false_gate='    if: '+chr(36)+'{{ false }}\n'
 need(wf.count(true_gate)==1,'Single explicit workflow activation gate')
 output['workflow.enabled.yml']=wf.encode();output['workflow.disabled.yml']=once(wf,true_gate,false_gate).encode()
 receipt={'schema':'manager231-remaining3-root-workflow-config-derivation-v1','status':'SOURCE_ONLY_NOT_ACTIVATED',
  'native_calls':0,'provider_calls':0,'sources':sources,'source_acquisition_count':len(sources),'guard_names':b['guard_names'],
  'bound_literal_pin_deltas':binding_deltas,'workflow_inverse':inverse_delta(original,wf),'writer_inverse':inverse_delta(old_writer,writer),
  'files':[{'path':n,**pin(v)} for n,v in output.items()]}
 need(not a.output.exists(),'Fresh owned output directory');a.output.mkdir(parents=True)
 for n,v in output.items():(a.output/n).write_bytes(v)
 (a.output/'EXACT_WORKFLOW_CONFIG_DERIVATION.json').write_bytes(canonical(receipt))
 print(json.dumps({'status':receipt['status'],'sources':len(sources),'files':receipt['files']},sort_keys=True))

if __name__=='__main__':main()
