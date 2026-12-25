#!/usr/bin/env python3
"""Derive one distinct original196 reverse-collector construction, source only."""
from pathlib import Path
import argparse, ast, copy, hashlib, json, pprint
HERE=Path(__file__).resolve().parent
WORK=HERE.parents[1]
PARENT=WORK/'inactive_profile_constructor/derivative/packet'
SOURCE=PARENT/'source/dfa196_search'
PREDECESSOR=WORK/'inactive_profile_constructor/derivative/terminal_result/original_terminal_readback.json'
PREDECESSOR_SHA='7255d14db5ce41a4395ef47a16e0dd9566e10925edbdf4823461faed608634fb'
PREDECESSOR_COMMIT='6d45f5632b63da5b23c742340c41149969bc393e'
ORDER='source-set-major-a-b-then-target-input-major-a-b-output-order'
ADAPTER_SHA='5587a92235dea54683086df0dfad1d9a1e6a832888bca68393a13baff113f50b'
CONTROLS_SHA='3e813281a9c4641bf0259577ade01d0debba7324a797fc79a043437ba8399cd4'
PRIMARY_SHA='7a3e06edd01f9f77114beb782e1e7776dacd6e0eb22d37903cd90a6eac968e8b'
FORMAL_SHA='1b820d4a810bfbe939b41f72a18b2f6efc5713ce88b243731efc14070a0fd06c'
OBJECT_SHA='053a8804cab5cf9a8d3e3ecc11ead5ebb68b18f62778979a02f77dbc4cff3137'
TABLE_SHA='5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86'
PINS={
 'run_actual196_direct36_profile.py':'3c86274b1d42df8fa8033d4a768df5e0516e7386ee91c44c7a55869307e744af',
 'direct36_profile_records.py':'61c9a88ee69f728e39ab523e75c086d87d2c5192ceaff2830649d3eeb5fd46cd',
 'prefix_exclusion_direct36_profile.py':'1eaeb13119a3006f3b5419e0daf4161ed1e2e66474d8d9b9573cfae7a397696d',
 'direct36_profile_binding.json':'66e26cc8da703fe1764072725378936a7515339af78ce98cef499b90a295c1d5'}
IMMUTABLE_LINEAGE=('samples','cache','recovery_receipt','final_logical_query_sha256','last_committed_query_sha256','evidence_counts','completed_refinements','unapplied_legacy_delta','native_search_state_reused')
INHERITED_PROOFS=('incoming_profile_gate','anchored_successor_gate','anchored_successor_order','reachable_cutoff_gate','reachable_cutoff_order','inactive_tail_gate','inactive_tail_order','inactive_profile_gate','inactive_profile_order','inactive_collector_order')

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def encode(value):
    return (json.dumps(value, indent=2) + '\n').encode()

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)

def retain(path, raw):
    need(not path.is_symlink(), 'Symlink destination: ' + str(path))
    path.parent.mkdir(parents=True, exist_ok=True)
    need(not path.exists() or path.read_bytes() == raw, 'Different frozen file: ' + str(path))
    if not path.exists():
        path.write_bytes(raw)

def edit(text, before, after, log, label, count=1):
    actual = text.count(before)
    need(actual > 0 and (count is None or count == actual), 'Forward edit differs: ' + label)
    log.append({'label': label, 'before': before, 'after': after, 'occurrences': actual})
    return text.replace(before, after)

def exact_inverse(original, current, edits):
    for row in reversed(edits):
        need(current.count(row['after']) == row['occurrences'], 'Ambiguous inverse: ' + row['label'])
        current = current.replace(row['after'], row['before'])
    need(current == original, 'Exact source inverse failed')

def function_dump(source, name):
    node = next(x for x in ast.parse(source).body if isinstance(x, ast.FunctionDef) and x.name == name)
    return ast.dump(node, include_attributes=False)


def frozen(name):
    raw=(SOURCE/name).read_bytes()
    need(sha(raw)==PINS[name],'Completed36_profile source differs: '+name)
    return raw.decode()

def actual_inputs(pin_raw,guard,proof_readback_raw,controls_raw):
    pin=json.loads(pin_raw)
    need(type(pin) is dict and pin.get('status')=='FULL_KERNEL_PASS' and
         type(pin.get('module_count')) is int and pin['module_count']==1 and
         type(pin.get('endpoint_count')) is int and pin['endpoint_count']==4,
         'Actual accepted Reverse1/4 pin required')
    serialized=canonical(pin)
    for identity in (FORMAL_SHA,OBJECT_SHA,PRIMARY_SHA):
        need(identity in serialized,'Exact new formal source/object/primary missing from pin')
    ast.parse(guard,filename='reverse_profile_gate.py')
    need(sha((HERE.parent/'reverse_profile_collector_adapter.py').read_bytes())==ADAPTER_SHA,
         'Reviewed corrected reverse adapter differs')
    need(sha(controls_raw)==CONTROLS_SHA,'Sole original new controls differ')
    controls=json.loads(controls_raw)
    need(controls['status']=='PASS_NEW_REVERSE_PROFILE_COLLECTOR_CONTROLS' and
         controls['old_controls_repeated']==controls['old_census_calls']==controls['solver_calls']==controls['native_queries']==controls['Lean_calls']==0 and
         controls['acceptance']['sha256']==PRIMARY_SHA and controls['acceptance']['source_sha256']==FORMAL_SHA and
         controls['acceptance']['object_sha256']==OBJECT_SHA,'Actual proof-bound new controls required')
    rows=[x for x in controls['sizes'] if x['states']==36]
    need(len(rows)==1,'Unique actual N36 control record required')
    record=rows[0]['record']
    need(record['states']==36 and record['order']==ORDER and record['clauses']==90720 and
         record['literals']==524880 and record['new_variables']==0 and record['maximum_clause_length']==12 and
         record['retained_quotient_table_sha256']==TABLE_SHA and record['singleton_keys_allocated']==0 and
         record['parent_clauses_reemitted']==0 and record['original_constraints_replaced'] is False,
         'Exact new reverse block differs')
    readback=json.loads(proof_readback_raw)
    need(type(readback.get('identity')) is dict and readback['identity'].get('modules')==1 and
         readback['identity'].get('endpoints')==4,'Actual new1/4 metadata-copy readback required')
    return pin,record

def derive(pin_raw,guard,proof_readback_raw,controls_raw):
    pin,record=actual_inputs(pin_raw,guard,proof_readback_raw,controls_raw)
    original_binding=frozen('direct36_profile_binding.json');old=json.loads(original_binding)
    need(old['states']==36 and old['completed_refinements']==6805,'Original state/sample cursor differs')
    prior_raw=PREDECESSOR.read_bytes();need(sha(prior_raw)==PREDECESSOR_SHA,'Original native terminal receipt differs')
    prior=json.loads(prior_raw)
    need(prior['status']=='PASS_ORIGINAL_ARTIFACT_AND_COMPLETE_QUERY_RECORDS' and prior['outcome']=='UNKNOWN' and
         prior['run_id']==51716457918 and prior['source_commit']=='743d8932ba21192f39e7b144edfb29d93678dea9' and
         prior['terminal'] is None and prior['candidate_ready_for_existing_intake'] is False and
         prior['query']['query_sha256']=='c1e753d7d17058065bd802906110f6e0f220d2d2749a82a7b12700bd167c412c',
         'Wrong completed original36_profile predecessor')
    binding=copy.deepcopy(old)
    binding.update(reverse_profile_order=ORDER,reverse_profile_gate=pin,
        predecessor_construction={'run':prior['run_id'],'source_commit':prior['source_commit'],'outcome':'UNKNOWN',
          'repeated':False,'artifact':prior['artifact_id'],'artifact_sha256':prior['artifact_sha256'],
          'original_query_sha256':prior['query']['query_sha256'],'independent_readback_sha256':PREDECESSOR_SHA,
          'result_commit':PREDECESSOR_COMMIT,'independent_proof_check':'NOT_APPLICABLE_UNKNOWN','new_refinements':0,
          'native_search_state_reused':False,'structural_predecessor_only':True,
          'preceding_constructor':old['predecessor_construction']})
    inverse=copy.deepcopy(binding)
    del inverse['reverse_profile_order'];del inverse['reverse_profile_gate']
    inverse['predecessor_construction']=old['predecessor_construction']
    need(encode(inverse).decode()==original_binding,'Binding inverse differs from original bytes')
    for key in IMMUTABLE_LINEAGE+INHERITED_PROOFS:
        need(canonical(binding[key])==canonical(old[key]),'Inherited binding differs: '+key)
    table=SOURCE/'incoming_profile_proof/quotient_table.json'
    need(sha(table.read_bytes())==TABLE_SHA,'Retained actual table differs')
    files={'dfa196_search/direct36_reverse_profile_binding.json':encode(binding),
           'dfa196_search/reverse_profile_gate.py':guard,
           'dfa196_search/reverse_profile_collector_adapter.py':(HERE.parent/'reverse_profile_collector_adapter.py').read_bytes()}
    deltas={}
    prefix_old=frozen('prefix_exclusion_direct36_profile.py');log=[]
    prefix=edit(prefix_old,'direct36_profile_binding.json','direct36_reverse_profile_binding.json',log,'owned_binding_path')
    files['dfa196_search/prefix_exclusion_direct36_reverse_profile.py']=prefix.encode();deltas['prefix']=log
    records_old=frozen('direct36_profile_records.py');records=records_old;log=[]
    before='from inactive_profile_gate import check_run_gate as check_profile_support_run_gate\n'
    records=edit(records,before,before+'from reverse_profile_gate import check_run_gate as check_reverse_profile_run_gate\n',log,'separate_reverse_proof_guard')
    before="            'Simultaneous witness-support declaration absent')\n"
    records=edit(records,before,before+
        "    reverse_gate = check_reverse_profile_run_gate(rd, cfg['reverse_profile_gate'])\n"
        "    require(enc(reverse_gate) == enc(cfg['sources']['reverse_profile_lean_gate']),\n"
        "            'Saved canonical reverse-collector proof differs')\n"
        "    require(cfg.get('reverse_profile_order') == '"+ORDER+"',\n"
        "            'Canonical reverse-collector order differs')\n",log,'saved_actual_reverse_proof_and_order')
    before="    proof = audit_native_proof(rd, cfg, query['query_sha256'])\n"
    records=edit(records,before,
        "    require(enc(extension.get('reverse_profile_collectors')) == enc("+pprint.pformat(record,sort_dicts=False,width=90)+"),\n"
        "            'Exact canonical reverse-collector block is incomplete')\n"+before,log,'actual_complete_reverse_record')
    files['dfa196_search/direct36_reverse_profile_records.py']=records.encode();deltas['records']=log
    driver_old=frozen('run_actual196_direct36_profile.py');driver=driver_old;log=[]
    driver=edit(driver,'direct36_profile','direct36_reverse_profile',log,'owned_paths',None)
    before='import inactive_profile_gate\n'
    driver=edit(driver,before,before+'import reverse_profile_collector_adapter\nimport reverse_profile_gate\n',log,'new_reverse_source_imports')
    driver=edit(driver,'SOURCES = {\n','SOURCES = {\n'+
        "    'reverse_profile_collector_adapter': ('dfa196_search/reverse_profile_collector_adapter.py', '"+ADAPTER_SHA+"'),\n"+
        "    'reverse_profile_gate_guard': ('dfa196_search/reverse_profile_gate.py', '"+sha(guard)+"'),\n"+
        "    'reverse_profile_retained_table': ('dfa196_search/incoming_profile_proof/quotient_table.json', '"+TABLE_SHA+"'),\n",log,'new_adapter_guard_and_retained_table_pins')
    before="    out['inactive_profile_lean_gate'] = inactive_profile_gate.check_gate(WORK, prefix_exclusion.BINDING['inactive_profile_gate'])\n"
    driver=edit(driver,before,before+"    out['reverse_profile_lean_gate'] = reverse_profile_gate.check_gate(WORK, prefix_exclusion.BINDING['reverse_profile_gate'])\n",log,'actual_reverse_proof_identity')
    before="            'Simultaneous profile-support proof binding differs')\n"
    driver=edit(driver,before,before+
        "    require(enc(cfg['reverse_profile_gate']) == enc(prefix_exclusion.BINDING['reverse_profile_gate'])\n"
        "            and cfg.get('reverse_profile_order') == '"+ORDER+"',\n"
        "            'Canonical reverse-collector proof binding differs')\n",log,'worker_actual_reverse_proof_binding')
    before="            'Collector support accounting differs')\n"
    driver=edit(driver,before,before+
        "    reverse_collectors = reverse_profile_collector_adapter.add_reverse_profile_collectors(\n"
        "        learner, ROOT/'vendor', ROOT/'incoming_profile_proof/quotient_table.json',\n"
        "        profile_support, collector_support)\n"
        "    require(reverse_collectors['clauses'] == 90720 and reverse_collectors['new_variables'] == 0\n"
        "            and reverse_collectors['literals'] == 524880 and reverse_collectors['maximum_clause_length'] == 12,\n"
        "            'Reverse collector accounting differs')\n",log,'new_reverse_block_after_all_existing_witness_atoms_and_support')
    before='        inactive_collector_support=collector_support,\n'
    driver=edit(driver,before,before+'        reverse_profile_collectors=reverse_collectors,\n',log,'save_actual_reverse_record')
    before="            inactive_collector_order='existing-pool-collector-support-left-before-right-diagonal-once',\n"
    driver=edit(driver,before,before+
        "            reverse_profile_gate=prefix_exclusion.BINDING['reverse_profile_gate'],\n"
        "            reverse_profile_order='"+ORDER+"',\n",log,'config_actual_reverse_proof_and_order')
    before="        inactive_profile_gate.copy_gate_receipts(WORK, rd, cfg['inactive_profile_gate'])\n"
    driver=edit(driver,before,before+"        reverse_profile_gate.copy_gate_receipts(WORK, rd, cfg['reverse_profile_gate'])\n",log,'copy_actual_reverse_proof_metadata')
    for old_pin,new_pin,label in [
      (PINS['prefix_exclusion_direct36_profile.py'],sha(prefix.encode()),'prefix_source_pin'),
      (PINS['direct36_profile_records.py'],sha(records.encode()),'records_source_pin'),
      (PINS['direct36_profile_binding.json'],sha(files['dfa196_search/direct36_reverse_profile_binding.json']),'binding_source_pin')]:
        driver=edit(driver,old_pin,new_pin,log,label)
    files['dfa196_search/run_actual196_direct36_reverse_profile.py']=driver.encode();deltas['driver']=log
    for key,original,current in [('prefix',prefix_old,prefix),('records',records_old,records),('driver',driver_old,driver)]:
        exact_inverse(original,current,deltas[key])
    for path,raw in files.items():
        if path.endswith('.py'):ast.parse(raw,filename=path)
    need(function_dump(records,'checked_terminal')==function_dump(records_old,'checked_terminal'),'Original terminal semantics changed')
    need(function_dump(driver,'add_global_safety')==function_dump(driver_old,'add_global_safety'),'Original safety encoder changed')
    for name in ('validate_inputs','apply_prefix_exclusions'):
        need(function_dump(prefix,name)==function_dump(prefix_old,name),'Original sample/prefix checks changed')
    sn=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='SOURCES' for t in n.targets))
    groups=len(ast.literal_eval(sn.value))+7;need(groups==44,'Complete source group count differs')
    report={'schema':'p196-direct36-reverse-profile-exact-source-delta-v1','status':'SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW',
      'states':36,'predecessor_states':36,'source_groups':groups,'predecessor_source_commit':prior['source_commit'],
      'predecessor_result_commit':PREDECESSOR_COMMIT,'predecessor_readback_sha256':PREDECESSOR_SHA,
      'deltas':deltas,'inverse_recovery':'EXACT','binding_inverse_recovery':'EXACT_ORIGINAL_BYTES',
      'binding_changed_fields':['predecessor_construction','reverse_profile_order','reverse_profile_gate'],
      'structural_predecessor_is_not_sample_probe_cursor':True,'unchanged_sample_probe_lineage_fields':list(IMMUTABLE_LINEAGE),
      'inherited_proof_binding_fields_unchanged':list(INHERITED_PROOFS),'actual_reverse_collector_record':record,
      'added_clauses':90720,'added_variables':0,'expected_total_clauses':25080963,'expected_total_variables':638502,
      'cutoff_interval':[20,36],'same_state_count_and_unknown_cutoff':True,'all_45_original_finish_sources_retained':True,
      'candidate_and_terminal_semantics_unchanged':True,'native_queries':0,'solver_calls':0,'Lean_calls':0,
      'proof_guard_calls':0,'controls_repeated':False,'source_imports':0,'p196_status':'UNRESOLVED'}
    return files,report

def main():
    p=argparse.ArgumentParser();p.add_argument('--proof-root',type=Path,required=True)
    p.add_argument('--proof-readback',type=Path,required=True);p.add_argument('--controls',type=Path,required=True);args=p.parse_args()
    output=HERE/'packet';need(not (output/'source_derivation.json').exists(),'Preserve completed source derivation')
    pin=(args.proof_root/'reverse_profile_pin.json').read_bytes()
    guard=(args.proof_root/'source/dfa196_search/reverse_profile_gate.py').read_bytes()
    readback=args.proof_readback.read_bytes();controls=args.controls.read_bytes()
    files,report=derive(pin,guard,readback,controls)
    for name in PINS:retain(HERE/'original36profile/dfa196_search'/name,(SOURCE/name).read_bytes())
    retain(HERE/'original36profile/original_terminal_readback.json',PREDECESSOR.read_bytes())
    for path,raw in files.items():retain(output/'source'/path,raw)
    report.update(proof_pin_sha256=sha(pin),proof_guard_sha256=sha(guard),proof_readback_sha256=sha(readback),controls_sha256=sha(controls),
      files=[{'path':n,'bytes':len(b),'sha256':sha(b)} for n,b in sorted(files.items())])
    retain(output/'source_derivation.json',encode(report))
    print(json.dumps({k:v for k,v in report.items() if k not in ['deltas','actual_reverse_collector_record']}))

if __name__=='__main__':main()
