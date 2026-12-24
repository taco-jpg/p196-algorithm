from pathlib import Path
import hashlib,json,re,zipfile
root=Path('/tmp/p196-root10-seven-accepted')
zpath=root/'original.zip'
checks=[]
def ck(label,ok):
    assert ok,label
    checks.append(label)
def sha(b):return hashlib.sha256(b).hexdigest()
repo='p196-algorithm/p196-algorithm/'
packet=repo+'research/checkpoints/serotine10-prior17-seven-native-20261224/'
ev='_temp/r10-prior17-seven-evidence/'
with zipfile.ZipFile(zpath) as z:
    def raw(n):return z.read(n)
    def js(n):return json.loads(raw(n))
    ck('original1708064B SHA',zpath.stat().st_size==1708064 and sha(zpath.read_bytes())=='f94ae37e78254cd2462ad3da13fdc986e7c4d3436bb3b8e5c82333d13e83ce19')
    ck('original88 unique members and CRC',len(z.namelist())==len(set(z.namelist()))==88 and z.testzip() is None)
    report=js(ev+'verification.json'); before=js(ev+'before.json'); after=js(ev+'after.json')
    f=js(packet+'frozen-gate.json'); types=js(ev+'types-receipt.json')
    ck('actual source cdd4',report['source_commit']==before['source_commit']==after['source_commit']=='cdd4ad43f56881510f3ae89f1a3ac06354bfc7c5')
    ck('original baseline5b698',report['base']==f['base_commit']=='5b69857c52c8db2f4f2c2d3213584dc55159f374')
    ck('unchanged verifier8252',report['verification_script_sha256']==f['unchanged_verifier_sha256']=='825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9')
    ck('actual canonical overall pass',report['status']=='passed' and report['errors']==[])
    ck('27 module build exit0',report['phases']['build']['selected_module_count']==27 and report['phases']['build']['returncode']==0 and report['phases']['build']['status']=='passed')
    replay=report['phases']['kernel_replay']
    ck('two fresh25 reused27 total',replay['module_count']==27 and replay['requested_replay_count']==2 and replay['accepted_unchanged_count']==25)
    ck('official replay no errors/incomplete',replay['status']=='passed' and replay['incomplete_count']==0 and replay['errors']==[])
    ck('159 canonical audits pass',report['phases']['axioms']['endpoint_entries_checked']==159 and report['phases']['axioms']['status']=='passed' and report['phases']['axioms']['errors']==[])
    ck('genuine before after pass',before['status']==after['status']=='passed' and before['stage']=='before' and after['stage']=='after')
    ck('old40 exact same recorded source/object/trace/key',len(before['inherited_product_sets'])==40 and before['inherited_product_sets']==after['inherited_product_sets'])
    original_ledger=raw(packet+'original-kernel-replay-ok.json')
    oldkeys=json.loads(original_ledger)
    ck('genuine25 ledger exact7de1',len(oldkeys)==25 and sha(original_ledger)=='7de1ee6275bdf4639fafc8ac7a143f0954d4bb9940f1604f271b5b7fee27a68e')
    ledger=js(repo+'lean/.lake/kernel-replay-ok.json')
    ck('final ledger exactly old25 plus new2',set(ledger)==set(oldkeys)|set(f['new_modules']) and len(ledger)==27)
    for m,k in oldkeys.items():ck(m+' original accepted key unchanged',ledger[m]==k==before['inherited_product_sets'][m]['canonical_replay_key'])
    ck('compiled-only original8 retained before after',before['compiled_only_inputs']==after['compiled_only_inputs'])
    partial=after['compiled_only_inputs'];manifest=js(packet+'partial-compile-products-manifest.json')
    ck('exact8 partial product records',len(partial['products'])==len(manifest)==8)
    restore=js('_temp/r10-prior17-seven-partial-reuse/restore-receipt.json')
    ck('genuine compiled-only restore status',restore['status']=='ORIGINAL_COMPILED_ONLY_EIGHT_RESTORED_NOT_ACCEPTED' and restore['new_acceptance_keys']==0 and restore['native_commands']==0 and not restore['ledger_modified'])
    ck('genuine restore realad223 carrier',restore['carrier_commit']=='ad223229fe7729ecac7c1926bda7a65e8e5e3118' and restore['original_artifact_sha256']=='6b511d103b6ee6e467a6605b578db5564a878ded4f0124e1203ed93dfe83695b')
    ck('genuine restored8 match',restore['products']==partial['products'])
    for path,pin in manifest.items():
        b=raw(repo+path)
        ck(path+' original8 direct bytes',len(b)==pin['bytes']==partial['products'][path]['bytes'] and sha(b)==pin['sha256']==partial['products'][path]['sha256'])
    new={}
    for m,row in f['new_modules'].items():
        stem=m.replace('.','/')
        source=raw(repo+'lean/'+stem+'.lean')
        obj=raw(repo+'lean/.lake/build/lib/lean/'+stem+'.olean')
        trace=raw(repo+'lean/.lake/build/lib/lean/'+stem+'.trace')
        ck(m+' active snapshot original source',source==raw(repo+row['snapshot']) and sha(source)==row['source_sha256'])
        ck(m+' source/object/trace match genuine after record',sha(source)==after['new_modules'][m]['source_sha256'] and sha(obj)==after['new_modules'][m]['object_sha256'] and sha(trace)==after['new_modules'][m]['trace_sha256'])
        key=sha(b'leanprover/lean4:v4.19.0'+obj+trace)
        ck(m+' exact fresh key in report and actual ledger',key==ledger[m]==replay['accepted_module_keys'][m]==after['new_modules'][m]['canonical_replay_key'])
        new[m]={'source_sha256':sha(source),'source_bytes':len(source),'object_sha256':sha(obj),'object_bytes':len(obj),'trace_sha256':sha(trace),'trace_bytes':len(trace),'canonical_replay_key':key,'endpoints':[e for e in f['new_endpoints'] if e.startswith(m+'.')]}
    audit=raw(ev+'ImportedTypes.lean.txt')
    ck('original complete7 audit exactf430',sha(audit)==types['source_sha256']==f['intended_audit']['source_sha256']=='f4300ee9d2234dbdad7110d44df50c65a72358674e237b866db09d5773df1dc7')
    ck('audit snapshot same actual source',audit==raw(repo+f['intended_audit']['snapshot']))
    ck('actual strict full7 audit exit0',types['status']=='passed' and types['returncode']==0 and types['exact_seven_intended_types_compiled'])
    ck('all three strict flags',all(a in types['command'] for a in ['-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true']))
    ck('nine intended examples',len(re.findall(r'^example\b',audit.decode(),re.M))==9)
    log=raw(ev+'original.log').decode()
    axioms={n:[v.strip() for v in a.split(',')] for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",log,re.S)}
    ck('seven actual queried endpoint names',set(axioms)==set(f['new_endpoints']) and len(axioms)==7)
    ck('actual standard axioms only',all(a==['propext','Classical.choice','Quot.sound'] for a in axioms.values()) and axioms==types['observed_axioms'])
    ck('canonical endpoint audit agrees',all(report['endpoint_audits']['Actual196NongrowthAdjacency']['observed_axioms'][e]==a for e,a in axioms.items()))
    lake=raw('_temp/r17-full-lake-build.log').decode()
    lines=[l for l in lake.splitlines() if 'PriorSeventeenThird' in l or 'SevenHeadPredecessors' in l]
    ck('actual cached PriorThird compiler result replayed',any('Replayed P196.Actual196NongrowthAdjacency.PriorSeventeenThird' in l for l in lines))
    ck('no duplicate PriorThird source build',not any('Built P196.Actual196NongrowthAdjacency.PriorSeventeenThird' in l or 'Building P196.Actual196NongrowthAdjacency.PriorSeventeenThird' in l for l in lines))
    ck('only new SevenHead source built',any('Built P196.Actual196NongrowthAdjacency.SevenHeadPredecessors' in l for l in lines))
    v_log=raw(ev+'verification-original.log').decode()
    ck('both actual fresh official replays logged','1/2 re-checked' in v_log and '2/2 re-checked' in v_log and '2 module(s) re-checked by lean4checker' in v_log)
    for name,digest in f['controller_sha256'].items():ck(name+' actual controlled source',sha(raw(packet+name))==digest)
    ck('actual after record binds report hash',after['report_sha256']==sha(raw(ev+'verification.json')))
    receipt={'status':'INDEPENDENT_ORIGINAL_TWO_MODULE_SEVEN_ENDPOINT_ACCEPTANCE_BINDING_PASS','reviewer':18,'source_commit':report['source_commit'],'workflow_run':51678468664,'job':159747794761,'original_artifact':{'sha256':sha(zpath.read_bytes()),'bytes':zpath.stat().st_size,'members':88},'original_report_sha256':sha(raw(ev+'verification.json')),'assertions':len(checks),'checks':checks,'new_modules':new,'original40_checker_records_unchanged':True,'old40_binding_basis':'Compared genuine executed before/after binder records and pinned checker; compact artifact does not duplicate all old binaries.','original8_partial_products_directly_rehashed':True,'prior_third_duplicate_source_compilations_observed':0,'actual_lake_target_status_lines':[l for l in lines if 'Replayed ' in l or 'Built ' in l],'fresh_official_replays':2,'unchanged_replay_keys':25,'selected_modules':27,'canonical_endpoint_audits':159,'original_full_type_audit':types,'actual_native_command':'timeout 1200 python3 tools/verify.py --changed "$BASE_COMMIT" --report-json "$RUNNER_TEMP/r10-prior17-seven-evidence/verification.json"','new_native_processes_by_reviewer':0,'original196':'UNRESOLVED'}
out=root/'independent-r18-seven-acceptance.json'
out.write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({'assertions':len(checks),'receipt_sha256':sha(out.read_bytes()),'receipt_bytes':out.stat().st_size,'new_modules':new,'source_commit':report['source_commit'],'reviewer_native':0}))
