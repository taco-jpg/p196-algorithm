#!/usr/bin/env python3
"""prefix83 preflight: exact data guards, then Boolean-only active copy. No native call."""
import sys
sys.dont_write_bytecode = True
import argparse, hashlib, importlib.util, json, os, stat
from pathlib import Path
COMMON_SHA = 'a03b1828310282b72619ecead5c529a5a498239a5b55f5fe42d816fe085bac06'
def load_common():
    path = Path(__file__).resolve().with_name("prefix83_transport_common.py")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_size > 1048576:
            raise ValueError("Exact regular transport helper required")
        raw = stream.read(1048577)
    if hashlib.sha256(raw).hexdigest() != COMMON_SHA:
        raise ValueError("Transport helper bytes changed")
    spec = importlib.util.spec_from_file_location("prefix83_transport_common", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
common = load_common()

#!/usr/bin/env python3
"""Bounded author DATA guards. No runtime, donor bytes, proof stages, or actual authority."""
import argparse,ast,copy,hashlib,importlib.util,json,pathlib,shutil,sys,tempfile,types
sys.dont_write_bytecode=True
def denied(event,args):
    if event.startswith(('subprocess.','socket.','urllib.')) or event in ('os.system','os.posix_spawn','os.fork'):
        raise RuntimeError('Native/network call forbidden in author DATA guards: '+event)
sys.addaudithook(denied)
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--preparation',type=pathlib.Path,required=True)
    ap.add_argument('--output',type=pathlib.Path,required=True)
    ap.add_argument('--config',type=pathlib.Path,required=True)
    ap.add_argument('--expected-config',required=True)
    ap.add_argument('--host-admission',type=pathlib.Path,required=True)
    ap.add_argument('--host-adapter',type=pathlib.Path,required=True)
    a=ap.parse_args();root=a.preparation.resolve();packet=root/'packet'
    H=lambda b:hashlib.sha256(b).hexdigest()
    canon=lambda v:(json.dumps(v,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
    checks=[]
    def check(name,value):checks.append({'name':name,'passed':value is True})
    def reject(name,call):
        try:call()
        except (ValueError,KeyError,TypeError) as e:
            checks.append({'name':name,'passed':True,'rejection_type':type(e).__name__,'message':str(e)})
        else:checks.append({'name':name,'passed':False})
    for name in ('gate.py','prefix89_intake_adapter.py','original83_intake_adapter.py','native_authority_adapter.py','original_gate.py','intake.py'):
        ast.parse((packet/name).read_text());check('parse_'+name,True)
    ast.parse(a.host_adapter.read_text());check('parse_host_DATA_adapter',True)
    config=common.load_config(a.config,a.expected_config,True)
    g=common.import_gate(packet)
    ns=types.SimpleNamespace(packet=packet,expected_manifest=H((packet/'input-manifest.json').read_bytes()))
    c=g.packet(ns)
    check('actual_closed_inactive_packet_reader',c['activation_enabled'] is False)
    prefix=g.host_admission.checked_ng9_prefix(packet,c,True)
    check('actual_checked_ng9_prefix6_projection',g.host_admission.accepted_rows(ns,c,True)==c['accepted_imports'])
    check('original83_baseline_preserved',c['accepted_imports'][:83]==prefix['baseline']['accepted_imports'])
    check('old_delta6_distinct_from_new_ng9prefix6',len(prefix['rows'])==6 and not set(g.host_admission.PREFIX_MODULES)&set(g.host_admission.base.DELTA_MODULES))
    check('exact89_three_modules_twelve_endpoints',len(c['accepted_imports'])==89 and [len(t['endpoints']) for t in c['targets']]==[5,4,3])
    check('all_remaining3_targets_excluded_from_accepted89',not {t['module'] for t in c['targets']} & {r['module'] for r in c['accepted_imports']})
    check('all154_explicit_audit_arguments',sum(sum(t['full_audit_argument_counts']) for t in c['targets'])==154)
    check('known_genuine_distinct_task_fence',c['execution_authority']['native_task_id']=='p196-c3-nongrowing-bit-classification-native-9-24-r231' and c['execution_authority']['native_fence']==1 and c['execution_authority']['executor_agent_number']==231)
    check('source_allocation_bound_live_scope_unbound',c['native_allocation_receipt'] is not None and c['execution_authority']['current_scope_event'] is None and c['execution_authority']['priority_order_event'] is None)
    check('actual_source_allocation_reader',g.native_authority.allocation(ns,c,require_bound=True) is not None)
    reject('unbound_current_host_admission_rejected',lambda:g.host_admission.validate(None,c,require_bound=True))
    reject('unbound_final_binding_rejected',lambda:g.final_grant_binding(c,{}))
    variants=[
        ('old83_count_rejected',lambda d:d.update(accepted_input_count=83)),
        ('missing_checked_prefix_rejected',lambda d:d['accepted_ng9_prefix'].update(checked_acceptance_record=None)),
        ('stale_checked8353_rejected',lambda d:d['accepted_ng9_prefix'].update(checked_acceptance_event=8353)),
        ('changed_prefix_object_rejected',lambda d:d['accepted_ng9_prefix']['rows'][0].update(object_sha256='0'*64)),
        ('prefix_canonical_key_rejected',lambda d:d['accepted_ng9_prefix']['rows'][0].update(canonical_kernel_key='0'*64)),
        ('old_delta6_as_ng9_prefix_rejected',lambda d:d['accepted_ng9_prefix']['rows'].__setitem__(0,copy.deepcopy(d['accepted_imports'][0]))),
        ('old_Uniform_task_rejected',lambda d:d['execution_authority'].update(native_task_id='p196-c4-uniform-v2-native-2-6-r85')),
        ('stale_executor181_rejected',lambda d:d['execution_authority'].update(native_owner_agent_number=181,executor_agent_number=181)),
        ('wrong_fence_rejected',lambda d:d['execution_authority'].update(native_fence=3)),
        ('partial_allocation_rejected',lambda d:d['execution_authority'].update(native_allocation_event=1)),
        ('old97_scope_rejected',lambda d:d.update(accepted_input_count=97)),
        ('old_five_endpoints_rejected',lambda d:d.update(endpoint_count=5)),
        ('dropped_old_input_rejected',lambda d:d['accepted_imports'].pop()),
        ('changed_old_input_digest_rejected',lambda d:d['accepted_imports'][0].update(object_sha256='0'*64)),
        ('accepted_first_reproof_rejected',lambda d:d['targets'][0].update(module='P196Research82.BWideCThreeNewTerminalAncestry')),
        ('reduced_full_type_rejected',lambda d:d['targets'][0]['expected_imported_types'].pop()),
        ('changed_cpu_cap_rejected',lambda d:d['resource_limits'].update(cpu_affinity_count=2)),
        ('unexpected_canonical_key_rejected',lambda d:d.update(new_canonical_kernel_key='0'*64)),
        ('scope_digest_change_rejected',lambda d:d.update(native_scope_sha256='0'*64))]
    with tempfile.TemporaryDirectory(prefix='prefix83_host_guard_',dir=a.output.parent) as td:
        tmp=pathlib.Path(td)
        for name,mutate in variants:
            target=tmp/name;shutil.copytree(packet,target)
            modified=copy.deepcopy(c);mutate(modified)
            data=canon(modified);(target/'input-manifest.json').write_bytes(data)
            case=types.SimpleNamespace(packet=target,expected_manifest=H(data))
            reject(name,lambda case=case:g.packet(case))
        auth={'schema':'manager231-ng9-remaining3-native-authorization-v1','activation_enabled':False}
        authpath=tmp/'inactive-authorization.json';authpath.write_bytes(canon(auth))
        ns.authorization=authpath;ns.expected_authorization=H(authpath.read_bytes())
        reject('actual_inactive_authorize_rejected',lambda:g.authorize(ns,c))
    admission_raw=a.host_admission.read_bytes()
    h=g.host_admission.validate({'host_admission_path':str(a.host_admission),'host_admission_sha256':H(admission_raw)},c,True)
    check('actual_current_host89_admission',h['accepted_input_count']==89 and h['accepted_imports']==c['accepted_imports'] and h['native_scope_sha256']==c['native_scope_sha256'] and h['original95_selected_count']==77 and h['delta6_selected_count']==6 and h['ng9_prefix6_selected_count']==6 and h['checked_ng9_acceptance_event']==8492)
    check('actual_transport_config_factory',config['native_scope']['endpoint_count']==12)
    result={'schema':'manager231-ng9-remaining3-hosted-data-guards-v1',
        'status':'PASS_ACTUAL_DATA_GUARDS_INACTIVE_PACKET' if all(r['passed'] for r in checks) else 'FAILED_DATA_GUARDS',
        'controller_sha256':H((packet/'gate.py').read_bytes()),
        'manifest_sha256':H((packet/'input-manifest.json').read_bytes()),
        'config_sha256':a.expected_config,'guard_program_sha256':H(pathlib.Path(__file__).read_bytes()),
        'host_admission_sha256':H(admission_raw),'native_methods_called':[],
        'check_count':len(checks),'failed_checks':sum(not x['passed'] for x in checks),'checks':checks,
        'native_calls':0,'runtime_calls':0,'current_host_admission_calls':1,'accepted_object_reads':0,
        'historical_source_reviews_repeated':False,'actual_grant_created':False,
        'synthetic_negative_data_only':True}
    a.output.write_bytes(canon(result));print(json.dumps({k:result[k] for k in ('status','check_count','failed_checks','native_calls')},sort_keys=True))
    return 0 if result['failed_checks']==0 else 2
if __name__=='__main__':sys.exit(main())
