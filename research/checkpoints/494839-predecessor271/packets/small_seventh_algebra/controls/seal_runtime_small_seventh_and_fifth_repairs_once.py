from pathlib import Path
import re
ROOT=Path('/workspace/scratch/494839441414')
helper=(ROOT/'runtime_pending/checkpoint244/seal_root_fifth_return_once.py').read_text()
exec(compile(helper.split('\nresult=root_packet(',1)[0],'retained-copy-only-custody-helper','exec'))
OUT=ROOT/'runtime_pending/checkpoint268/local_custody'
specs=[('phase11_six_four_fifth_repair', 268, ['b0d962735c3b468fd2cd2db5b834f67bd05058da', 'cb420ef310457ba8f3926a39e9622362f439bbc2']), ('phase11_six_four_fifth_instance_repair', 268, ['7a2ebcc6e9ddfe1f06a6fdf2b64438b81e4641cd', 'cb420ef310457ba8f3926a39e9622362f439bbc2']), ('phase11_six_four_fifth_unfold_repair', 268, ['3f177549d962abc6432dec8747e46b34b0bb9daf', 'cb420ef310457ba8f3926a39e9622362f439bbc2']), ('return_six_small_seventh_algebra_repair', 268, ['4744170ca75faa040bba4a265b0bd47ebbbe5b89']), ('return_six_small_seventh_actual', 268, ['53434ddcaba491ce411ee916a64e944503829c8b']), ('return_six_small_seventh_closed', 268, ['6481c187f715d049c979cabf74b81e04ee3b6391'])]
completed={}
for n in ['phase11_six_four_fifth','return_six_small_seventh']:
    d=OUT/(n+'_original')
    completed[n]={'index':pin((d/'INDEX.json').read_bytes()),'handoff':pin((d/'HANDOFF.json').read_bytes())}
predecessors={'phase11_six_four_fifth_repair':'phase11_six_four_fifth','phase11_six_four_fifth_instance_repair':'phase11_six_four_fifth_repair','phase11_six_four_fifth_unfold_repair':'phase11_six_four_fifth_instance_repair','return_six_small_seventh_algebra_repair':'return_six_small_seventh'}
for name,cp,expected in specs:
    base=ROOT/'runtime_pending/actual_continuation'/name
    attempt=base/('local_'+name+'_attempt01')
    cfg=json.loads((base/'CONFIG.json').read_bytes());ab=(base/'AUTHENTICATION.json').read_bytes();auth=json.loads(ab)
    gb=(attempt/'RESULT.json').read_bytes();result=json.loads(gb)
    rb=(base/'ACCEPTED_ORIGINALS.json').read_bytes();accepted=json.loads(rb)
    assert [s['pin']['git_blob'] for s in cfg['sources']]==expected
    assert auth['fail_checks']==0 and auth['global_result']==pin(gb) and auth['accepted_count']==len(accepted)==result['pass_count']
    assert len(result['results'])==len(cfg['sources']) and result['compiler_invocations']==len(expected)-result['blocked_count']
    assert result['old_source_replays']==result['original_endpoint_requests']==0
    assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
    packet=Packet(name+'_original')
    for p in sorted(base.iterdir()):
        if p.is_file():packet.copy(p.name,p)
    for f in ['BATCH_CONSUMED.json','RESULT.json']:packet.copy('original/'+f,attempt/f)
    outcomes=[];transports=[]
    for i,s in enumerate(cfg['sources']):
        if result['results'][i]['status']=='BLOCKED_NOT_INVOKED':
            row=result['results'][i];assert row['compiler_invocations']==0 and row['source']==s['pin'] and not (attempt/('source_'+str(i))).exists()
            outcomes.append(dict(row,printed_axioms=[],object=None,adoptable_object=False));continue
        e=attempt/('source_'+str(i));ob=(e/'RESULT.json').read_bytes();o=json.loads(ob)
        assert result['results'][i]==dict(o,result_pin=pin(ob))
        assert o['source']==s['pin'] and o['module']==s['module'] and o['compiler_invocations']==1
        assert o['limits']==cfg['limits'] and o['old_source_replays']==o['original_endpoint_requests']==0
        for f,k in [('SOURCE.lean.txt','source'),('STDOUT.txt','stdout'),('STDERR.txt','stderr')]:assert pin((e/f).read_bytes())==o[k]
        for f in ['CONSUMED.json','RESULT.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt']:packet.copy('original/source_'+str(i)+'/'+f,e/f)
        stdout=(e/'STDOUT.txt').read_text()
        audits=[{'declaration':m.group(1),'axioms':[x.strip() for x in (m.group(2) or '').split(',') if x.strip()]} for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",stdout,re.S)]
        assert audits==o['printed_axioms']
        if o['status']=='PASS':
            assert o['returncode']==0 and o['adoptable_object'] and o['standard_axioms_only'] and o['print_names_exact']
            assert [x['declaration'] for x in audits]==s['prints'] and all(set(x['axioms'])<=ALLOW for x in audits)
            row=next(x for x in accepted if x['module']==s['module'])
            assert row['authentication']==pin(ab) and row['process']==pin(ob)
            assert row['object']==o['object']==pin(Path(row['path']).read_bytes()) and Path(row['path']).stat().st_mode&0o222==0
            tp=packet.transport('object_'+str(i),attempt.name,o['module'],o['source'],o['object'],o['compressed'],o['compressed_path'],{'original_result':pin(ob),'authentication':pin(ab),'accepted_rows':pin(rb),'original_raw_verified':True})
            transports.append({'module':o['module'],'object':o['object'],'transport':tp})
        else:
            assert o['status']=='FAILURE' and not o['adoptable_object'] and o['object'] is None
            assert all(x['module']!=o['module'] for x in accepted)
        outcomes.append({'module':o['module'],'source':o['source'],'result':pin(ob),'status':o['status'],'elapsed_seconds':o['elapsed_seconds'],'returncode':o['returncode'],'termination':o['termination'],'printed_axioms':audits,'object':o['object'],'adoptable_object':o['adoptable_object']})
    controls=[]
    for pattern in ['prepare_'+name+'_once*','authenticate_'+name+'*']:
        controls.extend(p for p in (ROOT/'runtime_pending/actual_continuation').glob(pattern) if p.is_file())
    root_copy=None
    if cp is not None:
        rootdir=ROOT/('runtime_pending/checkpoint'+str(cp));rp=rootdir/('ROOT_'+name.upper()+'_CURRENT.json')
        root_copy=packet.copy('ROOT_ACCEPTED_IMPORT_COPY.json',rp)
        controls.extend(p for p in rootdir.glob('restore_root_'+name+'_once*') if p.is_file())
    if name=='return_six_small_seventh_algebra_repair':
        controls.append(ROOT/'runtime_pending/checkpoint268/finalize_small_seventh_single_subject_runner_once.py')
    controls.append(Path(__file__))
    for p in sorted(set(controls)):packet.copy('controls/'+p.name,p)
    prior=None
    if name in predecessors:
        previous=predecessors[name]
        assert previous in completed
        prior={'packet':previous+'_original','index':completed[previous]['index'],'handoff':completed[previous]['handoff'],'qualification':'Exact failed predecessor and any separately accepted first subject remain preserved in the preceding packet; no accepted source replay.'}
        packet.add('PREDECESSOR_CUSTODY.json',encoded(prior))
    if name=='phase11_six_four_future':
        peer=ROOT/'runtime_pending/checkpoint266/phase11_future_independent_peer'
        for f in ['REVIEW.json','COMPARISON.json']:packet.copy('independent_post_native_peer/'+f,peer/f)
        packet.copy('independent_post_native_peer/CHECKER.py',ROOT/'runtime_pending/checkpoint266/review_phase11_future_once.py')
    summary=packet.finish({'scope':cfg['scope'],'global_result':pin(gb),'authentication':pin(ab),'accepted_rows':pin(rb),'outcomes':outcomes,'object_transports':transports,'accepted_objects':len(accepted),'accepted_audits':sum(len(x['printed_axioms']) for x in outcomes if x['status']=='PASS'),'failed_originals_in_current_attempt':result['failure_count'],'blocked_originals_in_current_attempt':result['blocked_count'],'original_source_invocations':result['compiler_invocations'],'accepted_source_replays':0,'root_import_copy':root_copy,'predecessor_custody':prior})
    completed[name]=summary
    print(json.dumps(summary),flush=True)
