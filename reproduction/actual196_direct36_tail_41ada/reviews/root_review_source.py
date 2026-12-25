"""Independent frozen source review; no adapter, constructor or guard execution."""
from pathlib import Path
import ast, copy, hashlib, json

R=Path('/workspace/scratch/41adaf5a294f')
D=R/'inactive_tail_constructor/derivative';P=D/'packet'
O=R/'first36_reachable_constructor/packet'
B=R/'inactive_tail_canonicalization/native_binding'

def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):return json.loads(p.read_bytes())
def frozen(p,h):
    b=p.read_bytes();assert sha(b)==h,str(p);return b
def functions(s):
    return {n.name:ast.dump(n,include_attributes=False) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
def source_map(rows):return {r['path']:{'bytes':r['bytes'],'sha256':r['sha256']} for r in rows}

def main():
    out=D/'independent_source_review.json';assert not out.exists()
    manifest=json.loads(frozen(P/'manifest.json','db1bb8f3bfa7faf3b9ad4b92368545bc3cef4b85e331d761b419231909abfc11'))
    original=json.loads(frozen(O/'manifest.json','0d253896ddfdc4992c07b608e0967794cf70fac4904b1dc758dc3d73b439088c'))
    inv=read(D/'packet_inventory.json');assert inv['file_count']==262 and inv['total_bytes']==11998170
    actual={str(p.relative_to(P)) for p in P.rglob('*') if p.is_file()}
    assert actual=={r['path'] for r in inv['files']}
    for row in inv['files']:
        b=(P/row['path']).read_bytes()
        assert len(b)==row['bytes'] and sha(b)==row['sha256'],row['path']
        assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==row['git_blob']
    old=source_map(original['files']);new=source_map(manifest['files'])
    assert len(old)==165 and len(new)==204 and sum(v['bytes'] for v in new.values())==11019704
    renamed={'dfa196_search/'+f for f in ['direct36_binding.json','direct36_records.py','prefix_exclusion_direct36.py','run_actual196_direct36.py']}
    assert set(old)-set(new)==renamed
    for name in set(old)&set(new):assert old[name]==new[name],name
    assert len(set(old)&set(new))==161
    for path,row in new.items():
        b=(P/'source'/path).read_bytes();assert len(b)==row['bytes'] and sha(b)==row['sha256']
    delta=json.loads(frozen(P/'source_derivation.json','6ffff86f2fce5f2f4888cae4109a2cf1bfa3ee5c5c81adb82e1841f50f503c26'))
    pairs={'prefix':('prefix_exclusion_direct36.py','prefix_exclusion_direct36_tail.py'),
           'records':('direct36_records.py','direct36_tail_records.py'),
           'driver':('run_actual196_direct36.py','run_actual196_direct36_tail.py')}
    changes={}
    for group,(oldname,newname) in pairs.items():
        before=(O/'source/dfa196_search'/oldname).read_text()
        after=(P/'source/dfa196_search'/newname).read_text()
        current=before
        for row in delta['deltas'][group]:
            assert current.count(row['before'])==row['occurrences']
            current=current.replace(row['before'],row['after'])
        assert current==after,group
        for row in reversed(delta['deltas'][group]):
            assert current.count(row['after'])==row['occurrences']
            current=current.replace(row['after'],row['before'])
        assert current==before,group
        a,b=functions(before),functions(after)
        assert set(a)==set(b)
        changes[group]=[name for name in a if a[name]!=b[name]]
    assert changes=={'prefix':[],'records':['audit_history'],'driver':['source_manifest','worker','supervise']}
    oldbind=(O/'source/dfa196_search/direct36_binding.json').read_bytes()
    oldcfg=json.loads(oldbind);cfg=read(P/'source/dfa196_search/direct36_tail_binding.json')
    inverse=copy.deepcopy(cfg)
    del inverse['inactive_tail_order'];del inverse['inactive_tail_gate']
    inverse['predecessor_construction']=oldcfg['predecessor_construction']
    assert (json.dumps(inverse,indent=2)+'\n').encode()==oldbind
    prior=cfg['predecessor_construction']
    assert prior['run']==51697895953 and prior['outcome']=='UNKNOWN' and prior['structural_predecessor_only'] is True
    assert prior['original_query_sha256']=='4818d8d439afdc67220e76a725f47fc1ce8e68c4970ffe24c0c01acc492acca2'
    assert prior['independent_readback_sha256']=='76f0c8ce22bc674bd188ceac920e2dd8420f98a677d49ba80cb72a84de0d085f'
    for name in delta['unchanged_sample_probe_lineage_fields']+delta['inherited_proof_binding_fields_unchanged']:
        assert cfg[name]==oldcfg[name],name
    assert cfg['states']==36 and cfg['completed_refinements']==6805
    assert cfg['inactive_tail_gate']==read(B/'inactive_tail_pin.json')
    binding=read(B/'readback/attempt_0001/readback.json')
    assert binding['status']=='PASS_ACTUAL_INACTIVE_TAIL_COPY_READBACK'
    assert sha((B/'readback/attempt_0001/readback.json').read_bytes())=='bbbb60662a669161e786c53026a8520612f584ff670d714b8d235be6881ef6d7'
    assert binding['identity']['modules']==2 and binding['identity']['endpoints']==19
    bm=read(B/'binding_manifest.json')
    for name,row in bm['source_files'].items():assert new[name]==row,name
    controls=read(P/'inactive_tail_controls/result.json')
    assert sha((P/'inactive_tail_controls/result.json').read_bytes())=='ca5738384612861ff0c0068ff9a28c3597adaa8513c4aa1717d764629f150739'
    assert controls['old_controls_repeated']==controls['solver_calls']==controls['native_queries']==controls['Lean_calls']==0
    extension=next(r['record'] for r in controls['sizes'] if r['states']==36)
    assert extension['clauses']==480 and extension['new_variables']==0 and extension['literals']==960
    assert extension['cutoff_interval']==[20,36] and extension['cutoff_fixed_in_advance'] is False
    source=(P/'source/dfa196_search/run_actual196_direct36_tail.py').read_text()
    tree=ast.parse(source)
    sources=next(ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='SOURCES' for t in n.targets))
    assert len(sources)+5==36
    oldtree=ast.parse((O/'source/dfa196_search/run_actual196_direct36.py').read_text())
    oldsources=next(ast.literal_eval(n.value) for n in oldtree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='SOURCES' for t in n.targets))
    inherited_runtime_pins={}
    for _,(path,h) in sources.items():
        if path in new:assert new[path]['sha256']==h,path
        else:
            assert (path,h) in oldsources.values(),path
            inherited_runtime_pins[path]=h
    assert source.index('reachable_cutoff_adapter.add_reachable_cutoff')<source.index('inactive_tail_adapter.add_inactive_tail_canonicalization')
    assert source.count('inactive_tail_adapter.add_inactive_tail_canonicalization')==1
    assert manifest['resources_proposed']=={'memory_mib':6144,'total_seconds':1800,'solve_seconds':1500,'storage_reserve_mib':512}
    assert manifest['closure_clauses']==15247441 and manifest['global_safety_clauses']==97633
    assert manifest['inactive_tail_clauses']==480 and manifest['inactive_tail_new_variables']==0
    assert manifest['full_original_closure_condition'] is True and manifest['four_case_constraints'] is False
    assert manifest['native_proof_capture_changed'] is False
    report={'schema':'p196-direct36-tail-independent-complete-source-review-v1',
        'status':'PASS_COMPLETE_FROZEN_SOURCE_PENDING_SEPARATE_OPERATIONAL_REVIEW',
        'reviewer':'/root','manifest_sha256':sha((P/'manifest.json').read_bytes()),
        'packet_inventory_sha256':sha((D/'packet_inventory.json').read_bytes()),
        'source_delta_sha256':sha((P/'source_derivation.json').read_bytes()),
        'packet_files':262,'source_files':204,'inherited_source_files_unchanged':161,'source_groups':36,
        'changed_functions':changes,'inherited_runtime_pins':inherited_runtime_pins,'exact_forward_and_inverse':True,'binding_inverse_exact':True,
        'actual_original_predecessor':51697895953,'sample_probe_lineage_preserved_separately':True,
        'separate_proof_scopes':[[9,62],[4,16],[4,10],[2,19]],
        'actual_new_metadata_readback_sha256':'bbbb60662a669161e786c53026a8520612f584ff670d714b8d235be6881ef6d7',
        'N36_added_clauses':480,'N36_added_variables':0,'cutoff_interval':[20,36],
        'checks_retained':['full original closure','global four-state safety','seed196','6805 refinements','213 prefix exclusions','original candidate checks','native proof capture'],
        'resources':manifest['resources_proposed'],
        'scope':'Canonical inactive d/e rows backed by actual Lean2/19; no whole numeric-CNF completeness or decimal196 resolution is inferred.',
        'source_imports':0,'guard_calls':0,'adapter_calls':0,'controls':0,'Lean_calls':0,'solver_calls':0,'native_queries':0,
        'P196':'UNRESOLVED'}
    out.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'status':report['status'],'sha256':sha(out.read_bytes()),'files':262,'query_calls':0}))

if __name__=='__main__':main()
