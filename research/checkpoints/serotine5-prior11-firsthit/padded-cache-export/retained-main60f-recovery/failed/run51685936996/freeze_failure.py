#!/usr/bin/env python3
"""Preserve the original failed export and inspect only its eleven pinned ledger entries."""
from pathlib import Path
import hashlib, json, re

ROOT = Path(__file__).resolve().parent
PROFILE = ROOT.parent.parent
RESEARCH = PROFILE.parent.parent
ORIGINAL = ROOT/'observed_intake/original'
PACKET = PROFILE/'packet/research/ci/serotine5_rank_certificate/padded_cache_export'
FOUNDATION = 'P196.Foundations.LychrelDigitSums'
GENERIC = 'P196.Actual196NongrowthAdjacency.BoundedReverseProductTransport'

def read(path):
    return json.loads(path.read_bytes())

def pin(path):
    raw=path.read_bytes()
    return {'local_path':str(path),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def save(path, value):
    with path.open('x') as out:
        out.write(json.dumps(value,indent=2,sort_keys=True)+'\n')

def main():
    result=read(ORIGINAL/'result.json'); outcome=read(ORIGINAL/'workflow_outcome.json')
    receipt=read(ROOT/'observed_intake/intake_receipt.json')
    observed=read(ROOT/'observed_intake/observed_members.json')
    binding=read(ROOT/'binding.actual.json')
    plan=read(ORIGINAL/'controls/inputs.json')
    ledger_path=ORIGINAL/'evidence/original-cache-kernel-replay-ok.json'
    ledger=read(ledger_path)
    report=read(ORIGINAL/plan['report']['path'])
    handoff_path=RESEARCH/'accepted8-integration/integration_handoff.json'
    handoff=read(handoff_path)
    assert len(observed)==18
    assert receipt['status']=='ORIGINAL_EXPORT_RETAINED_UNACCEPTED'
    assert receipt['accepted_modules']=={} and receipt['historical_transport_validated'] is False
    assert result['accepted_modules']==result['observed_module_bindings']=={}
    assert result['accepted_transport'] is outcome['accepted_transport'] is False
    assert result['cache_restore']=={'cache_hit':'true','matched_key':plan['cache_key'],
        'primary_key':plan['cache_key'],'restore_outcome':'success'}
    assert result['workflow_commit']==binding['source_commit']=='8fdc41f40e75a6599d6ca00a8b7689701599cf74'
    assert str(result['workflow_run'])==str(binding['workflow_run'])=='51685936996'
    assert str(result['workflow_attempt'])==str(binding['workflow_attempt'])=='1'
    assert outcome['source_commit']==binding['source_commit']
    assert str(outcome['run'])==str(binding['workflow_run'])
    assert str(outcome['attempt'])==str(binding['workflow_attempt'])
    assert result['inputs_sha256']==pin(ORIGINAL/'controls/inputs.json')['sha256']=='2f27ab894fd59445b5704df240fc5fc5c5d8362f20f4b6d8a01261dd7e2508aa'
    assert pin(ORIGINAL/'controls/export_cache.py')['sha256']=='c2f25ad5c19de87ddf57a67462c929fc0fbaa6ffdfbb8ac1e7954743433bed48'
    assert pin(ORIGINAL/plan['report']['path'])['sha256']=='8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d'
    assert report['source_commit']==plan['source_commit']=='92af573a93dc23479019fd189ca711318fb086a1'
    assert report['status']=='passed' and report['errors']==[]
    assert result['original_ledger']['bytes']==pin(ledger_path)['bytes']
    assert result['original_ledger']['sha256']==pin(ledger_path)['sha256']
    assert not any(n.startswith(('sources/','objects/')) or n.endswith(('.olean','.trace')) for n in observed)
    assert all(result[k]==0 for k in ['proof_invocations','compiler_invocations','checker_invocations'])
    assert result['new_mathematical_credit'] is False and result['cache_records_fabricated'] is False
    order=plan['import_order']; modules=plan['modules']
    assert len(order)==11 and len(set(order))==11 and set(order)==set(modules)
    rows=[]; seen=set()
    for name in order:
        p=modules[name]; expected=p['accepted_key']; present=name in ledger
        observed_key=ledger.get(name)
        status='matching' if present and observed_key==expected else 'different' if present else 'absent'
        assert expected==report['phases']['kernel_replay']['accepted_module_keys'][name]
        assert p['source_sha256']==report['source_modules_sha256'][name]
        assert set(x for x in p['imports'] if x.startswith('P196.'))<=seen
        seen.add(name)
        source=PACKET/p['source_path']; source_pin=pin(source)
        assert source_pin['bytes']==p['source_bytes'] and source_pin['sha256']==p['source_sha256']
        lines=source.read_text().splitlines()
        import_lines=[line for line in lines if re.match(r'^\s*import\s+',line)]
        imports=[part for line in import_lines for part in line.split('--',1)[0].split()[1:]]
        assert imports==p['imports']
        rows.append({'module':name,'ledger_status':status,'expected_original_accepted_key':expected,
            'ledger_entry_present':present,'observed_ledger_key':observed_key,
            'source':source_pin,'original_source_commit':plan['source_commit'],
            'direct_imports':p['imports'],'observed_import_lines':import_lines,
            'original_proof_acceptance':'PRESERVED_ORIGINAL_92AF_REPORT_PASS',
            'exporter_object_visit':'NOT_REACHED','cached_object_presence':'UNKNOWN_NOT_VISITED',
            'exported_object':None,'exported_trace':None,
            'already_supplied_accepted_object':name==FOUNDATION})
    counts={state:sum(x['ledger_status']==state for x in rows) for state in ['matching','different','absent']}
    assert counts=={'matching':0,'different':0,'absent':11}
    diag={'schema':'p196-specific-ledger-diagnosis-v1','status':'EXACT_RETAINED_CACHE_HIT_ORIGINAL_KEYS_ABSENT',
        'source_commit':binding['source_commit'],'workflow_run':binding['workflow_run'],
        'workflow_job':binding['workflow_job'],'workflow_attempt':binding['workflow_attempt'],
        'artifact_id':binding['artifact']['id'],'cache_restore':result['cache_restore'],
        'ledger':pin(ledger_path),'ledger_entry_count':len(ledger),'scope':'Only the eleven fixed module names were queried.',
        'specified_module_counts':counts,'modules':rows,'exporter_errors':result['errors'],
        'first_failed_module':FOUNDATION,'first_failure_kind':'ABSENT_LEDGER_ENTRY',
        'object_presence_conclusion':'UNKNOWN: exporter stopped before source/object/trace visits.',
        'objects_inspected_by_exporter':0,'accepted_modules':{},'new_mathematical_credit':False,
        'actual_intake_repeats':0,'cache_retry_calls':0,'native_proof_calls':0}
    save(ROOT/'ledger_diagnosis.json',diag)
    existing={}
    for name in [FOUNDATION,GENERIC]:
        prior=handoff['modules'][name]
        existing[name]={k:prior.get(k) for k in ['native_status','native_acceptance_basis','source','object','trace',
            'lake_accepted_key','direct_imports','original_source_commit','primary_receipt','workflow_run','workflow_job','artifact_id']}
    assert existing[FOUNDATION]['source']['sha256']==modules[FOUNDATION]['source_sha256']
    assert existing[FOUNDATION]['lake_accepted_key']==modules[FOUNDATION]['accepted_key']
    assert existing[GENERIC]['trace'] is None and existing[GENERIC]['lake_accepted_key'] is None
    missing=[row for row in rows if row['module']!=FOUNDATION]
    total=sum(row['source']['bytes'] for row in missing)
    assert len(missing)==10 and total==53665
    estimate={'schema':'p196-bounded-dependency-restoration-inventory-v1',
        'status':'TEN_ORIGINAL_OBJECT_TRANSPORTS_UNRESOLVED_NO_NATIVE_RECOVERY_AUTHORIZED',
        'original_proof_origin':plan['proof_acceptance_origin'],'handoff_basis':pin(handoff_path),
        'existing_genuine_imports':existing,
        'existing_import_recompile_or_replay_requested':False,
        'missing_transport_count':10,'missing_transports':missing,
        'remaining_import_order':[row['module'] for row in missing],
        'remaining_source_bytes':total,'largest_remaining_source_bytes':max(row['source']['bytes'] for row in missing),
        'all_remaining_sources_locally_available_at_exact_original_hash':True,
        'ledger_counts_for_missing_ten':{state:sum(x['ledger_status']==state for x in missing) for state in counts},
        'cached_object_absence_claimed':False,'missing_meaning':'No authenticated reusable object transport for these ten is supplied by this export. Historical proof acceptance is unchanged.',
        'bounded_work_estimate':{'scope':'Exactly ten remaining original dependency modules; Foundation and Generic are supplied imports.',
            'source_bytes':total,'source_file_count':10,'raw_object_bytes':None,'raw_trace_bytes':None,
            'native_elapsed_seconds':None,'native_peak_memory_bytes':None,
            'reason_runtime_is_null':'Source sizes do not establish compile/replay cost; no native timing was requested or performed.'},
        'outside_scope':['Global carrier search','Cache retry','Old-proof build/replay','Downstream five-endpoint gate','Synthetic trace/key construction'],
        'native_calls':0,'global_carrier_scans':0,'binder_calls':0,'old_intake_repeats':0}
    save(ROOT/'restoration_estimate.json',estimate)
    text=['# Original retained-cache export failure','',
        'Run 51685936996 restored the exact retained60f cache. The exporter stopped at the first Foundation ledger check; its finalizer retained acceptance as false.',
        '', 'The 6,258-byte original ledger has 55 entries. For the fixed eleven-module closure, matching: 0; present but different: 0; absent: 11. No cached source, object, or trace was visited. This establishes absent ledger entries, not absent cache objects.',
        '', 'The supplied genuine Foundation 和 Generic objects remain reusable. The unresolved original dependency transports are bounded to these ten sources, totaling 53,665 bytes. Their historical92af acceptance is unchanged.',
        '', '| Order | Module | Source bytes | Ledger |', '|---:|---|---:|---|']
    text += [f"| {i} | `{row['module']}` | {row['source']['bytes']:,} | absent |" for i,row in enumerate(missing,1)]
    text += ['', 'The reviewed data-only reader exited 2, retained the original ZIP 和 eighteen indexed members, accepted zero modules, 和 created no carrier. Compilation, checker execution, cache retry, binder execution, global carrier search, 和 previous-intake repeats: 0.',
        '', 'The machine-readable diagnosis preserves exact expected keys 和 observed nulls. The restoration inventory preserves exact source/import identities 和 supplied-object provenance; unmeasured time, memory, object size, 和 trace size remain null. The publication manifest excludes the private download URI.', '']
    (ROOT/'README.md').write_text('\n'.join(text))
    files={
        'original-artifact.zip':pin(ROOT/'original-export-51685936996.zip'),
        'original_job.log':pin(ROOT/'original_job.log'),
        'metadata/binding.actual.json':pin(ROOT/'binding.actual.json'),
        'metadata/run_metadata.json':pin(ROOT/'run_metadata.json'),
        'metadata/jobs_metadata.json':pin(ROOT/'jobs_metadata.json'),
        'metadata/artifacts_metadata.json':pin(ROOT/'artifacts_metadata.json'),
        'intake/materialization_receipt.json':pin(ROOT/'materialization_receipt.json'),
        'intake/intake_execution.json':pin(ROOT/'intake_execution.json'),
        'intake/intake_receipt.json':pin(ROOT/'observed_intake/intake_receipt.json'),
        'intake/observed_members.json':pin(ROOT/'observed_intake/observed_members.json'),
        'intake/materialize_and_intake.py':pin(ROOT/'materialize_and_intake.py'),
        'intake/export_intake.py':pin(ROOT.parent/'export_intake.py'),
        'intake/independent_reader_delta_review.json':pin(PROFILE/'independent_reader_delta_review.json'),
        'workflow/research-serotine5-rank-certificate.yml':pin(PROFILE/'packet/.github/workflows/research-serotine5-rank-certificate.yml'),
        'diagnosis/ledger_diagnosis.json':pin(ROOT/'ledger_diagnosis.json'),
        'diagnosis/restoration_estimate.json':pin(ROOT/'restoration_estimate.json'),
        'README.md':pin(ROOT/'README.md'),'freeze_failure.py':pin(Path(__file__))}
    for name,p in observed.items():
        entry=pin(ORIGINAL/name)
        assert entry['bytes']==p['bytes'] and entry['sha256']==p['sha256']
        files['original/'+name]=entry
    assert files['original-artifact.zip']['git_blob']=='b4c0c48fc21a4bc26248c748ba14646e268e48b3'
    assert files['intake/export_intake.py']['sha256']=='3d4372ea9947bf4dce1c8edf87700ca1f4a4e0399e3fb6e4d19a4416335bae93'
    manifest={'schema':'p196-original-failed-copy-export-preservation-v1',
        'status':'EXACT_CACHE_HIT_ORIGINAL_LEDGER_ENTRIES_ABSENT_NO_ACCEPTED_EXPORT',
        'source_commit':binding['source_commit'],'workflow_run':binding['workflow_run'],
        'workflow_attempt':binding['workflow_attempt'],'workflow_job':binding['workflow_job'],
        'artifact_id':binding['artifact']['id'],'artifact_digest':binding['artifact']['digest'],
        'original_artifact_members':18,'files':files,'actual_result':result,'actual_workflow_outcome':outcome,
        'ledger_diagnosis_counts':counts,'unresolved_dependency_transports_excluding_supplied_foundation':10,
        'object_presence_conclusion':'NOT_OBSERVED; no source/object/trace visit occurred before the failure.',
        'accepted_modules':{},'carrier_created':False,'new_mathematical_credit':False,
        'root_owned_github_downloads':1,'local_materializations':1,'actual_intake_calls':1,
        'native_proof_calls':0,'same_key_retry_requests':0,'binder_calls':0,
        'private_download_url_excluded':True,'publication_performed_by_this_script':False,
        'publication_note':'Git identities are computed locally. Root owns publication. Reuse existing historical report/control blobs; the private URI file is not selected.'}
    save(ROOT/'publication_manifest.json',manifest)
    print(json.dumps({'status':manifest['status'],'files':len(files),
        'manifest':pin(ROOT/'publication_manifest.json'),'diagnosis':pin(ROOT/'ledger_diagnosis.json'),
        'restoration_estimate':pin(ROOT/'restoration_estimate.json'),
        'ledger_counts':counts,'remaining_modules':len(missing),'remaining_source_bytes':total},sort_keys=True))

if __name__=='__main__':
    main()
