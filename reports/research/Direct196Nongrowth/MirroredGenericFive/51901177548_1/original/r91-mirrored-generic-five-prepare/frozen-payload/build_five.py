"""Freeze five reviewed generic targets using data-only control construction."""
import ast, hashlib, importlib.util, json, re, sys
from pathlib import Path
sys.dont_write_bytecode=True
ROOT=Path(__file__).parent
data=json.loads((ROOT/'INPUTS.json').read_text())
model_path=ROOT/'history/two_module_control_model.json'
if not model_path.exists():model_path=Path(data['model_path'])
model_raw=model_path.read_text(); model=json.loads(model_raw); old=model['files']
targets=data['targets']; checks=[]
def check(name,value):
    if not value: raise AssertionError(name)
    checks.append(name)
def dump(value): return json.dumps(value,ensure_ascii=False,indent=2)+'\n'
def pin(raw):
    b=raw.encode() if isinstance(raw,str) else raw
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def item(raw): return dict(content=raw,**pin(raw))
def p3(row): return {k:row[k] for k in ('bytes','sha256','git_blob')}
def body(row): return row if isinstance(row,str) else row['content']
def git_tree(files):
    root={}; records=[]
    for path,row in files.items():
        node=root; parts=path.split('/')
        for component in parts[:-1]: node=node.setdefault(component,{})
        node[parts[-1]]=row['git_blob']
    def walk(node,path):
        entries=[]
        for name,value in node.items():
            directory=isinstance(value,dict); sha=walk(value,path+name+'/') if directory else value
            entries.append((name+('/' if directory else ''),(b'40000' if directory else b'100644')+b' '+name.encode()+b'\0'+bytes.fromhex(sha)))
        raw=b''.join(v for _,v in sorted(entries,key=lambda x:x[0].encode())); sha=hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
        records.append(dict(path=path.rstrip('/'),git_tree=sha,entry_count=len(entries))); return sha
    return walk(root,''),records
FOUNDATION='P196.Foundations.LychrelDigitSums'
MODULES=[t['metadata']['module'] for t in targets]
COUNTS=[len(t['metadata']['endpoints']) for t in targets]
DIRECTORY='research/checkpoints/serotine91-mirrored-generic-five-verification-20261224'
BRANCH='research/serotine91-mirrored-generic-five-verify-20261224'
WORKFLOW='.github/workflows/serotine91-mirrored-generic-five.yml'
DRIVER='mirrored_generic_five_gate.py'
SCOPE=dict(new_module_count=5,new_endpoint_count=8,new_native_processes=15,old_module_count=1,old_native_processes=0,project_import_closure_count=6)
check('exact prior Root-reviewed two-module control model',pin(model_raw)==data['model_pin'])
check('exact prior model payload tree',git_tree(old)[0]==model['computed_payload_tree'])
check('five exact source labels',[t['label'] for t in targets]==['upper','no_twelve','fourteen','repeat','p13'])
check('complete endpoint vector',COUNTS==[1,1,2,2,2])
check('P13 source approval arrived before freeze',data['source_inventory_received_before_freeze'])
files={}; rows=[]; origins={}; review_expectations={}
for t in targets:
    md=t['metadata']; module=md['module']; short=module.split('.')[-1]
    source_packet=json.loads(t['packet_raw']); review=json.loads(t['review_raw'])
    for kind in ('source','audit','packet','review'):check(short+' immutable '+kind,pin(t[kind+'_raw'])==t[kind])
    check(short+' source packet exact source',body(source_packet['files'][short+'.lean.txt'])==t['source_raw'])
    check(short+' source packet exact audit',body(source_packet['files']['ImportedAudit.lean.txt'])==t['audit_raw'])
    check(short+' exact source-review packet binding',review['packet']==t['packet'])
    for kind in ('source','audit'):check(short+' independent reviewed '+kind,all(review[kind][key]==t[kind][key] for key in ('bytes','sha256','git_blob')))
    count=len(md['endpoints']); expected_status='PASS_SOURCE_API_FULL'+str(count)+'_NO_NATIVE'
    examples=review['full_imported_examples'] if t['review_examples_field']=='full_imported_examples' else [review['full_imported_type']]
    check(short+' full independent endpoint scope',review['status']==expected_status and review['module']==module and review['endpoints']==md['endpoints'] and examples==md['type_examples'])
    check(short+' exact complete printed audit',t['audit_raw']==md['audit_header']+'\n'.join(md['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in md['audit_print_names']))
    check(short+' exact endpoint and example cardinality',len(md['endpoints'])==len(md['type_examples'])==len(md['audit_print_names'])==count)
    check(short+' full print names retained',md['audit_print_names']==md['endpoints'])
    check(short+' literal source imports',re.findall(r'^import\s+(\S+)$',t['source_raw'],re.M)==md['imports'])
    check(short+' new target native zero',source_packet.get('native_runs',source_packet.get('new_native_runs',source_packet.get('executions',{}).get('native')))==0)
    check(short+' independent review native zero',review['execution']['new_native']==0 and review['execution']['old_native']==0)
    if t['original_metadata_raw'] is not None:
        original_meta=json.loads(t['original_metadata_raw'])
        check(short+' raw metadata body preserved',body(source_packet['files']['ENDPOINTS.json'])==t['original_metadata_raw'])
    else:original_meta={key:source_packet[key] for key in ('module','endpoints','audit_header','type_examples')}
    check(short+' original full type metadata unchanged',all(md[key]==original_meta[key] for key in ('module','endpoints','audit_header','type_examples')))
    origin=dict(kind='EXACT_NEW_SOURCE_PACKET_WITH_INDEPENDENT_FULL_TYPE_REVIEW',packet_blob=t['packet']['git_blob'],packet_bytes=t['packet']['bytes'],packet_sha256=t['packet']['sha256'],review_blob=t['review']['git_blob'],review_bytes=t['review']['bytes'],review_sha256=t['review']['sha256'],source_blob=t['source']['git_blob'],audit_blob=t['audit']['git_blob'],source_owner_commit=None)
    origins[module]=origin
    review_expectations[module]=dict(status=review['status'],check_count=review['check_count'],mathematical_finding_count=review['mathematical_finding_count'],examples_field=t['review_examples_field'],source_author=review['source_author'])
    row=dict(module=module,source_sha256=t['source']['sha256'],source_bytes=t['source']['bytes'],original_source_commit=None,source_origin=origin,imports=md['imports'],endpoints=md['endpoints'],audit_print_names=md['audit_print_names'],audit_path='audits/'+short+'.lean.txt',type_examples=md['type_examples'],audit_header=md['audit_header'],audit_layout='batched',audit_bytes=t['audit']['bytes'],audit_sha256=t['audit']['sha256'])
    rows.append(row);files['sources/'+short+'.lean.txt']=item(t['source_raw']);files[row['audit_path']]=item(t['audit_raw'])
    for name,key in (('SOURCE_PACKET.json','packet_raw'),('ENDPOINTS.json','metadata_raw'),('support_source_review.json','review_raw')):files['targets/'+short+'/'+name]=item(t[key])
    if t['original_metadata_raw'] is not None:files['targets/'+short+'/ORIGINAL_ENDPOINTS.json']=item(t['original_metadata_raw'])
available={FOUNDATION}
for row in rows:
    check(row['module']+' topological imports',set(row['imports'])<=available);available.add(row['module'])
check('sole old import is Foundation',len(available)==6 and all('QNineCarryLocalControl' not in r['imports'] for r in rows))
check('NoTwelve imports same-run Upper object only',rows[1]['imports']==[rows[0]['module']])
check('p-column omitted without source modification',data['excluded_candidates'][0]['literal_imports']==['P196.Direct196Nongrowth.QNineCarryLocalControl'])
base_input=json.loads(old['input.json']['content'])
spec=dict(schema='p196-r91-mirrored-generic-five-input-v1',status='READY_WITH_EXACT_ACCEPTED_FOUNDATION',expected_branch=BRANCH,modules=rows,dependencies={FOUNDATION:base_input['dependencies'][FOUNDATION]},source_origins=origins,toolchain=base_input['toolchain'],checker_commit=base_input['checker_commit'],runtime=base_input['runtime'],scope=SCOPE)
files['input.json']=item(dump(spec));files['FOUNDATION_ORIGIN.json']=old['FOUNDATION_ORIGIN.json']
for name in ('successor_gate.py','consumer_runtime_hydrate.py','lean_source.py'):files[name]=old[name]
files['history/two_module_control_model.json']=item(model_raw)
AUTHORITIES={m:(o['packet_blob'],o['review_blob']) for m,o in origins.items()}
PRINT_NAMES=[r['audit_print_names'] for r in rows]

# Pure helper functions stay exact; main validates the new frozen inventory.
preparer=old['prepare_rows.py']['content']; prep_recipe=[]
def pr(before,after,count=1):
    global preparer
    check('preparer replacement '+str(len(prep_recipe)),preparer.count(before)==count)
    preparer=preparer.replace(before,after);prep_recipe.append(dict(before=before,after=after,count=count))
pr('stage two new reviewed sources','stage five new reviewed sources')
pr(model['directory'],DIRECTORY);pr(model['branch'],BRANCH)
pr(next(x for x in preparer.splitlines() if x.startswith('MODULES=')),'MODULES='+repr(MODULES)+'\nCOUNTS='+repr(COUNTS))
pr(next(x for x in preparer.splitlines() if x.startswith('AUTHORITIES=')),'AUTHORITIES='+repr(AUTHORITIES)+'\nREVIEW_EXPECTATIONS='+repr(review_expectations))
pr(next(x for x in preparer.splitlines() if x.startswith('AUDIT_PRINT_NAMES=')),'AUDIT_PRINT_NAMES='+repr(PRINT_NAMES))
pr('p196-q5-nine-rows-payload-v1','p196-mirrored-generic-five-payload-v1')
pr('p196-r91-q5-nine-rows-input-v1','p196-r91-mirrored-generic-five-input-v1')
pr("            require(review['status']=='PASS_SOURCE_API_FULL1_NO_NATIVE' and review['check_count']==[52,72][index] and review['full_imported_type']==row['type_examples'][0],'Exact review scope differs')", "            expectation=REVIEW_EXPECTATIONS[row['module']]\n            examples=review[expectation['examples_field']]\n            if expectation['examples_field']=='full_imported_type': examples=[examples]\n            require(all(review[key]==expectation[key] for key in ('status','check_count','mathematical_finding_count','source_author')) and examples==row['type_examples'],'Exact full independent review differs')\n            require(review['module']==row['module'] and review['endpoints']==row['endpoints'],'Exact reviewed module and endpoints differ')\n            require(review['packet']==pin(raw_packet),'Independent review packet identity differs')\n            original_metadata=json.loads(file_body(packet['files']['ENDPOINTS.json'])) if 'ENDPOINTS.json' in packet['files'] else packet\n            require(all(original_metadata[key]==row[key] for key in ('module','endpoints','audit_header','type_examples')),'Original packet full type differs')")
pr("len(row['endpoints'])==len(row['type_examples'])==1 and row['audit_layout']=='batched','Each target requires full1 audit'", "len(row['endpoints'])==len(row['type_examples'])==len(row['audit_print_names'])==COUNTS[index] and row['audit_layout']=='batched','Exact per-module full endpoint vector required'")
pr("            printed=row['audit_print_names'][0]; endpoint=row['endpoints'][0]\n            require(printed==endpoint or (endpoint=='P196.Direct196Nongrowth.'+printed and '\\nopen P196.Direct196Nongrowth\\n' in row['audit_header']),'Exact namespace-resolved endpoint differs')", "            require(row['audit_print_names']==row['endpoints'],'Every audit print must use its exact full endpoint name')")
pr('q5_nine_rows_gate.py',DRIVER)
pr('p196-r91-q5-nine-rows-control-v1','p196-r91-mirrored-generic-five-control-v1')
pr('EXACT_TWO_TARGET_Q5_NINE_ROWS_PREPARED_NO_NATIVE','EXACT_FIVE_TARGET_EIGHT_ENDPOINTS_PREPARED_NO_NATIVE')
files['prepare_generic.py']=item(preparer)

driver=old['q5_nine_rows_gate.py']['content']; driver_recipe=[]
def dr(before,after,count=1):
    global driver
    check('driver replacement '+str(len(driver_recipe)),driver.count(before)==count)
    driver=driver.replace(before,after);driver_recipe.append(dict(before=before,after=after,count=count))
dr('Verify two new Q5 nine-row modules','Verify five new source-reviewed generic modules')
for key,value in [('MODULES',MODULES),('COUNTS',COUNTS),('AUDIT_PRINT_NAMES',PRINT_NAMES)]:dr(next(x for x in driver.splitlines() if x.startswith(key+' = ')),key+' = '+repr(value))
dr(model['branch'],BRANCH)
dr(next(x for x in driver.splitlines() if x.startswith('SOURCE_AUTHORITIES = ')),'SOURCE_AUTHORITIES = '+repr({m:{k:o[k] for k in ('packet_blob','review_blob')} for m,o in origins.items()}))
groups=['five_four_mirrored_upper_sixteen1','five_four_mirrored_twelve_exclusion1','five_four_mirrored_fourteen_advance2','five_four_five_repeat_zero2','five_four_mirrored_thirteen_advance2']
dr(next(x for x in driver.splitlines() if x.startswith('GROUPS = ')),'GROUPS = '+repr(groups))
scopes=['New '+row['module'].split('.')[-1]+' full'+str(count)+', fixed original-run order, exact accepted Foundation copied with zero old native; only previously accepted same-run objects may satisfy its declared imports.' for row,count in zip(rows,COUNTS)]
dr(next(x for x in driver.splitlines() if x.startswith('SCOPES = ')),'SCOPES = '+repr(scopes))
dr('q5_nine_rows_gate.py',DRIVER)
dr('Exactly the two new Q5 nine-row modules required','Exactly the five source-reviewed generic modules required')
dr('["batched"] * 2','["batched"] * 5')
dr('p196-r91-q5-nine-rows-control-v1','p196-r91-mirrored-generic-five-control-v1')
dr('Both immutable source authorities required','All five immutable source authorities required')
dr('Exact immutable source packet and independent full1 review required','Exact immutable source packet and complete independent endpoint review required')
dr('len(endpoints) == len(set(endpoints)) == 2, "Exactly two distinct endpoints required"','len(endpoints) == len(set(endpoints)) == 8, "Exactly eight distinct full endpoints required"')
dr('and len(closure) == 3, "Exact two-new/one-old reachable closure differs"','and len(closure) == 6, "Exact five-new/one-old reachable closure differs"')
dr('h.NATIVE_PROCESSES == 6, "Exactly six new native proof stages required"','h.NATIVE_PROCESSES == 15, "Exactly fifteen new native proof stages required"')
dr('TWO_MODULES_TWO_ENDPOINTS_PASS','FIVE_MODULES_EIGHT_ENDPOINTS_PASS',2)
dr('"native_processes": 6','"native_processes": 15')
dr('Two new source-reviewed Q5 nine-row modules in fixed order, two complete endpoint audits and six new proof stages. Only exact accepted Foundation is copied with zero old native. The physical target is blocked unless the scalar target passes; complete original partial outcomes remain preserved.','Five new source-reviewed generic modules in fixed order, eight complete endpoint audits and fifteen new proof stages. Only exact accepted Foundation is copied with zero old native. NoTwelve uses the exact UpperSixteen object from this original run. Each later target is blocked if any prior stage fails, preserving every original partial outcome.')
files[DRIVER]=item(driver)

template=old['workflow.template.yml']['content']; workflow_recipe=[]
def wr(before,after,count=None):
    global template
    found=template.count(before)
    check('workflow replacement '+str(len(workflow_recipe)),found>0 and (count is None or found==count))
    template=template.replace(before,after);workflow_recipe.append(dict(before=before,after=after,count=found))
wr('Serotine91 Q5 Nine Row Scalar and Physical','Serotine91 Five Reviewed Mirrored Generic Modules',1)
wr(model['directory'],DIRECTORY);wr(model['branch'],BRANCH);wr(model['workflow_path'],WORKFLOW)
wr('serotine91-q5-nine-rows','serotine91-mirrored-generic-five')
wr('prepare_rows.py','prepare_generic.py');wr('q5_nine_rows_gate.py',DRIVER)
wr('r91-q5-nine-rows','r91-mirrored-generic-five')
wr('Copy only pinned Foundation Git blobs and prepare two new full1 targets','Copy only pinned Foundation Git blobs and prepare five new targets with eight full endpoints',1)
wr('Compile scalar then physical replay each same object and audit both complete types','Compile five targets in order replay each same object and audit all eight complete types',1)
files['workflow.template.yml']=item(template)
files['save_job_outcomes.py']=item(old['save_job_outcomes.py']['content'].replace('p196-q5-nine-rows-original-job-outcomes-v1','p196-mirrored-generic-five-original-job-outcomes-v1'))
exporter=old['export_console_evidence.py']['content']; begin=exporter.index('ALLOWLIST = (');end=exporter.index('\n\n\ndef sha256',begin)
prefix='r91-mirrored-generic-five'
allow=[(prefix+'-prepare/preparation.json',131072),(prefix+'-prepare/packet/control.json',262144),(prefix+'-prepare/packet/provenance/input.json',262144),(prefix+'-prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json',65536),(prefix+'-prepare/packet/provenance/FOUNDATION_ORIGIN.json',65536),(prefix+'-preflight/control.json',262144),(prefix+'-preflight/result.json',131072),(prefix+'-runtime-receipt.json',262144),(prefix+'-run/control.json',262144),(prefix+'-run/result.json',1048576),(prefix+'-run/progress.json',1048576)]
for index,row in enumerate(rows):
    short=row['module'].split('.')[-1];rel=row['module'].replace('.','/')
    allow += [(prefix+'-prepare/packet/work/'+rel+'.lean',131072),(prefix+'-prepare/packet/'+row['audit_path'],65536)]
    allow += [(prefix+'-run/work/'+rel+suffix,limit) for suffix,limit in (('.lean',131072),('.olean',16777216),('.trace',1048576))]
    module=prefix+'-run/modules/'+str(index).zfill(2)+'-'+short
    allow += [(module+'/ImportedAudit.lean',65536),(module+'/result.json',524288),(module+'/evidence/control.json',131072),(module+'/evidence/dependency-reuse.json',131072)]
    for stage in ('compile','replay','audit'):allow += [(module+'/evidence/'+stage+'.json',131072),(module+'/evidence/'+stage+'.log',1048576)]
allow += [(prefix+'-'+name+'.log',1048576) for name in ('prepare','preflight','runtime','gate')]+[(prefix+'-job-outcomes.json',65536)]
literal='ALLOWLIST = (\n'+''.join('    ('+json.dumps(name)+', '+str(limit)+'),\n' for name,limit in allow)+')'
exporter=exporter[:begin]+literal+exporter[end:]
exporter=exporter.replace('P196_R91_Q5_NINE_ROWS_BYTES_V1','P196_R91_GENERIC_FIVE_BYTES_V1').replace('literal two-new-module evidence allowlist','literal five-new-module evidence allowlist')
files['export_console_evidence.py']=item(exporter)
check('unique literal exporter paths',len(allow)==len(set(n for n,_ in allow)))
check('only five new object bodies exportable',len([n for n,_ in allow if n.endswith('.olean')])==5)
check('old dependency bodies excluded from console',not any(FOUNDATION.replace('.','/') in n or 'QNineCarryLocalControl' in n for n,_ in allow))

def reconstruct(original,recipe):
    value=original
    for index,edit in enumerate(recipe):
        check('recipe occurrence '+str(index)+' '+edit['before'][:36],value.count(edit['before'])==edit['count'])
        value=value.replace(edit['before'],edit['after'])
    return value
check('entire preparer reconstructed',reconstruct(old['prepare_rows.py']['content'],prep_recipe)==preparer)
check('entire driver reconstructed',reconstruct(old['q5_nine_rows_gate.py']['content'],driver_recipe)==driver)
check('entire workflow template reconstructed',reconstruct(old['workflow.template.yml']['content'],workflow_recipe)==template)
def functions(text):return {n.name:ast.get_source_segment(text,n) for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)}
for label,previous,current,changed in [('preparer',old['prepare_rows.py']['content'],preparer,{'main'}),('driver',old['q5_nine_rows_gate.py']['content'],driver,{'main'}),('exporter',old['export_console_evidence.py']['content'],exporter,set())]:
    a=functions(previous);b=functions(current)
    check(label+' exact function inventory',set(a)==set(b))
    for name in a:
        if name not in changed:check(label+' unchanged whole function '+name,a[name]==b[name])
for name in ('successor_gate.py','consumer_runtime_hydrate.py','lean_source.py'):check('unchanged whole helper '+name,files[name]==old[name])
native_start=driver.index('            before = h.NATIVE_PROCESSES');native=driver[native_start:native_start+1015]
check('native call block 1015 exact',pin(native)['bytes']==1015 and pin(native)['sha256']=='8d6af0750b0ff715a9b51babe27bb7e08f6d2d6941f49318d124b8004b802224')
engine=files['successor_gate.py']['content'];run=functions(engine)['run_stage']+'\n'
check('run_stage2118 exact',pin(run)['bytes']==2118 and pin(run)['sha256']=='a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2')
check('whole successor29007 exact',pin(engine)['bytes']==29007 and pin(engine)['sha256']=='a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6')
for name,record in files.items():
    if name.endswith('.py'):check('actual Python AST '+name,isinstance(ast.parse(record['content']),ast.Module))
check('no extra old-copy adapter','accepted_inlet' not in preparer and 'cohort_binding' not in preparer and 'accepted_inlet' not in driver)
check('exact caps and runtime input',all(spec[k]==base_input[k] for k in ('runtime','toolchain','checker_commit')))
check('fixed original runtime artifact','/actions/artifacts/17786433755/zip' in template)
check('explicit bash retained','defaults:\n  run:\n    shell: bash\n' in template)
check('read-only workflow permissions retained','permissions:\n  contents: read\n  actions: read\n' in template and 'contents: write' not in template)
check('same 210-minute job budget','timeout-minutes: 210' in template)
check('same narrow runtime setup','sudo mkdir -p /workspace/scratch/ffba608bf883\n          sudo chown "$USER" /workspace/scratch/ffba608bf883' in template)
check('outcome capture and full artifact always retained',template.count('if: always()')==3 and 'actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02' in template)
check('new object absence and prefix stop preserved','New target object must be absent' in driver and 'accepted_prior_targets' in driver and 'Only separately completed module results retain acceptance' in driver)

inventory=dict(schema='p196-five-reviewed-generic-inventory-v1',included=[dict(order=i,module=t['metadata']['module'],source=t['source'],audit=t['audit'],source_packet=t['packet'],independent_review=t['review'],endpoint_count=COUNTS[i],literal_imports=t['metadata']['imports'],source_author=t['source_author'],native_status=t['native_status']) for i,t in enumerate(targets)],deferred=data['excluded_candidates'],only_old_module=FOUNDATION,new_target_order=MODULES,scope=SCOPE,root_scope_confirmation='Five targets Upper/NoTwelve/Fourteen/RepeatZero/P13; p-column is deferred with its unchanged QNineCarryLocalControl import. P13 independent98+22 approval arrived before this freeze.',native_claim_limit='Zero prior native execution is reported by source packets/authors and independent source reviews; this author makes no provider-run query or original acceptance claim.',controller_model=dict(packet=data['model_pin'],status='ROOT_REVIEWED_CONTROL_MODEL_WITH_SEPARATE_ORIGINAL_SOURCE_FAILURE_REPORTED',source_targets_excluded_from_this_inventory=True),accepted_runtime_lineage=dict(inlet_proposal='66931999a92c98df0c6bc1732ded3edf78777c51',original_inlet_acceptance='52364b279ba8eef70240cef5fd325932b71b4fa3'))
files['TARGET_INVENTORY.json']=item(dump(inventory))
files['CONTROL_MODEL_OUTCOME_NOTE.json']=item(dump(dict(schema='p196-control-model-original-outcome-note-v1',authority='ROOT_REPORTED_ORIGINAL_CUSTODY_NO_REACQUISITION_BY_THIS_AUTHOR',control_model=data['model_pin'],workflow_run='51898797312',job='160457141190',original_raw_log_blob='26261b033f1edfc0fb94c680682c067883844cb8',native_processes=1,accepted_modules=0,scalar_compile_exit=1,scalar_compile_seconds=417.927899204,reported_diagnostic='Deterministic 4000000-heartbeat timeout at scalar declaration line98:38',physical_started=False,provider_archive_acquired=False,current_generic_sources_are_distinct=True,no_controller_correction_inferred=True,no_original_native_repetition=True)))
files['ENDPOINT_PRINT_BINDING.json']=item(dump(dict(schema='p196-five-generic-full-endpoint-binding-v1',modules=[dict(module=r['module'],endpoints=r['endpoints'],audit_print_names=r['audit_print_names'],type_examples=r['type_examples'],audit_header=r['audit_header']) for r in rows],source_audit_bytes_changed=False)))
files['CONTROLLER_DERIVATION.json']=item(dump(dict(schema='p196-five-generic-controller-derivation-v1',control_model=data['model_pin'],model_status=inventory['controller_model']['status'],preparer_replacements=prep_recipe,driver_replacements=driver_recipe,workflow_replacements=workflow_recipe,scope=SCOPE,native_call_block=pin(native),run_stage=pin(run),whole_engine=pin(engine),whole_hydrator=p3(files['consumer_runtime_hydrate.py']),source_review_independence='Direct authored Upper/NoTwelve/Fourteen/P13; Root authored RepeatZero; Support independently reviewed all five exact sources. Verifier authors this controller and Root independently reviews it.',generated_preparer_main=False,generated_driver_main=False,native_processes=0,provider_requests=0)))
files['README.md']=item('''# Five source-reviewed generic modules

This inactive proposal contains UpperSixteen, NoTwelve, FourteenAdvance, RepeatZero and ThirteenAdvance, in that fixed order. Their complete endpoint vector is [1,1,2,2,2]: eight full imported type audits and fifteen new native stages. Only the exact accepted Foundation source, object and trace are copied. NoTwelve imports the very same UpperSixteen object that must first compile, replay and pass its full audit in this original run. The project closure has six modules and zero old native stages.

The separately reviewed p-column source is deferred because its literal import is QNineCarryLocalControl. Its exact packet/review pins and the reason are recorded without changing the source. P13 was included only after its independent98+22 full2 source review arrived. All five source and audit bodies are unchanged; immutable source packets and complete raw independent reviews are included. Source-only author-time status fields remain historical, with current approval bound separately.

The prior two-module scalar/physical proposal is a Root-reviewed control model. Its separate original scalar heartbeat failure is recorded as Root-reported custody and is not rerun by this proposal. The accepted engine, runtime hydrator, source policy, 1,015-byte native-call block and 2,118-byte run_stage remain byte-identical to the actual InletCore route. Every native stage retains one thread, 8 GiB, 1,200 CPU and wall seconds and warningAsError. The workflow preserves its 210-minute budget, explicit bash, narrow runtime destination setup and read-only permissions.

The bounded console exporter has a literal allowlist of current evidence and the five NEW objects. It excludes old Foundation bodies, credentials and environment dumps. Its original total byte budgets are unchanged; the complete original artifact is uploaded even if a partial failure or console budget prevents a full text export. No automatic acceptance publisher is installed.

Prepared control bytes are derived from exact file identities without executing the generated preparer/driver main, fetching provider archives or running proofs. Source-policy and audit-renderer functions are checked with data only. The proposal remains inactive. Root independently reviews final controls and exclusively owns activation, genuine original collection and acceptance publication. Original failures and the interrupted U4 remain untouched.
''')

prepared={}
def staged(name,raw):
    check('unique staged path '+name,name not in prepared)
    prepared[name]={k:pin(raw)[k] for k in ('bytes','sha256')}
for name in (DRIVER,'successor_gate.py','consumer_runtime_hydrate.py','lean_source.py'):staged(name,files[name]['content'])
for row in rows:
    short=row['module'].split('.')[-1]
    staged('work/'+row['module'].replace('.','/')+'.lean',files['sources/'+short+'.lean.txt']['content'])
    staged(row['audit_path'],files[row['audit_path']]['content'])
    for name in ('SOURCE_PACKET.json','ENDPOINTS.json','support_source_review.json'):
        rel='targets/'+short+'/'+name;staged('provenance/'+rel,files[rel]['content'])
origin=json.loads(files['FOUNDATION_ORIGIN.json']['content']);copied=[]
check('sole original Foundation identity',origin['accepted_identity']==spec['dependencies'][FOUNDATION])
for suffix,key in (('.lean','source_sha256'),('.olean','object_sha256'),('.trace','trace_sha256')):
    descriptor=origin['material'][suffix]
    check('exact original Foundation authority '+suffix,descriptor['commit']=='17b2cf7b36f12dc5536cda75ca7510ac842755c3' and descriptor['path'].endswith('P196/Foundations/LychrelDigitSums'+suffix) and descriptor['sha256']==origin['accepted_identity'][key])
    prepared['work/'+FOUNDATION.replace('.','/')+suffix]={k:descriptor[k] for k in ('bytes','sha256')};copied.append(dict(suffix=suffix,**p3(descriptor)))
for name in ('input.json','FOUNDATION_ORIGIN.json'):staged('provenance/'+name,files[name]['content'])
foundation_receipt=dict(status='EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE',carrier=origin['carrier'],files=copied,native_processes=0,dependency_compilations=0,dependency_replays=0,provider_proof_archives_downloaded=0)
staged('provenance/FOUNDATION_COPY_RECEIPT.json',dump(foundation_receipt))
control=dict(schema='p196-r91-mirrored-generic-five-control-v1',status=spec['status'],modules=rows,dependencies=spec['dependencies'],toolchain=spec['toolchain'],checker_commit=spec['checker_commit'],runtime=spec['runtime'],source_origins=origins,dependency_compilations=0,dependency_replays=0,files=dict(sorted(prepared.items())))
control_raw=dump(control);control_pin=pin(control_raw)
check('no unresolved executable input','PENDING' not in repr(control))
check('exact six-source staged inventory',set(n[5:-5].replace('/','.') for n in prepared if n.startswith('work/') and n.endswith('.lean'))==available)
check('new objects absent from staging',[n for n in prepared if n.endswith('.olean')]==['work/'+FOUNDATION.replace('.','/')+'.olean'])
files['PREPARED_CONTROL_REPRODUCED.json']=item(control_raw)
files['PREPARATION_FILE_MAP.json']=item(dump(dict(status='DATA_ONLY_EXACT_PIN_RECONSTRUCTION',files=control['files'],original_foundation_bytes_reacquired=False,generated_preparer_main=False,generated_driver_main=False,native_processes=0,provider_requests=0)))

function_dir=ROOT/'data_functions';function_dir.mkdir(exist_ok=True)
for name in ('successor_gate.py','lean_source.py',DRIVER):(function_dir/name).write_text(files[name]['content'])
def load_module(name,path):
    spec=importlib.util.spec_from_file_location(name,path); module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module
h=load_module('generic_five_existing_data_engine',function_dir/'successor_gate.py')
policy=load_module('generic_five_existing_data_policy',function_dir/'lean_source.py')
renderer=load_module('generic_five_pure_audit_renderer',function_dir/DRIVER)
for row in rows:
    short=row['module'].split('.')[-1]
    h.validate_source(files['sources/'+short+'.lean.txt']['content'].encode(),policy,row['imports'])
    h.validate_source(files[row['audit_path']]['content'].encode(),policy,[row['module']])
    check(short+' pure protected source and import guard',True)
    check(short+' actual driver full audit renderer exact',renderer.expected_audit(row)==files[row['audit_path']]['content'])
check('actual renderer endpoint vector',renderer.MODULES==MODULES and renderer.COUNTS==COUNTS and renderer.AUDIT_PRINT_NAMES==PRINT_NAMES)
check('native counter untouched',h.NATIVE_PROCESSES==0)
program=Path(__file__).read_text();check('builder AST',isinstance(ast.parse(program),ast.Module))
files['build_five.py']=item(program);files['INPUTS.json']=item((ROOT/'INPUTS.json').read_text())
report=dict(schema='p196-five-generic-author-controller-checks-v1',status='PASS_FIVE_MODULE_INACTIVE_CONTROLLER',check_count=len(checks),checks=checks.copy(),program=pin(program),control_model=data['model_pin'],scope=SCOPE,source_bindings=inventory['included'],deferred=inventory['deferred'],prepared_control=control_pin,source_audit_changes=False,python_ast=True,pure_source_validation=True,pure_audit_rendering=True,generated_preparer_main=False,generated_driver_main=False,runtime_hydration=False,new_native_processes=0,old_native_processes=0,provider_requests=0,ref_changes=0,remaining=['Root independent complete controller review','Inactive publication and candidate binding','Root sole fresh activation and original collection'])
files['AUTHOR_STATIC_CHECKS.json']=item(dump(report))
manifest=dict(schema='p196-mirrored-generic-five-payload-v1',files={n:{k:r[k] for k in ('bytes','sha256')} for n,r in sorted(files.items())})
files['payload_manifest.json']=item(dump(manifest))
workflow=template.replace('__PAYLOAD_MANIFEST_SHA256__',files['payload_manifest.json']['sha256']).replace('__PREPARED_CONTROL_SHA256__',control_pin['sha256'])
final_checks=[]
for name,record in files.items():
    if pin(record['content'])!=p3(record):raise AssertionError('Final raw member '+name)
    final_checks.append('Final raw member '+name)
if set(manifest['files'])|{'payload_manifest.json'}!=set(files):raise AssertionError('Final manifest membership')
final_checks.append('Final manifest membership')
for name,record in manifest['files'].items():
    if record!={k:pin(files[name]['content'])[k] for k in ('bytes','sha256')}:raise AssertionError('Final manifest pin '+name)
    final_checks.append('Final manifest pin '+name)
if '__PAYLOAD_' in workflow or '__PREPARED_' in workflow:raise AssertionError('Unrendered workflow')
final_checks.append('Rendered immutable workflow pins')
payload_tree,trees=git_tree(files)
packet=dict(schema='p196-five-reviewed-generic-inactive-proposal-v1',status='READY_FOR_INDEPENDENT_CONTROLLER_REVIEW',repository='taco-jpg/p196-algorithm',directory=DIRECTORY,branch=BRANCH,workflow_path=WORKFLOW,driver=DRIVER,scope=SCOPE,files=files,payload_file_count=len(files),computed_payload_tree=payload_tree,computed_trees=trees,manifest=pin(files['payload_manifest.json']['content']),expected_prepared_control=control_pin,workflow=item(workflow),candidate=None,proposed_primary_parent=data['latest_genuine_primary'],proposed_additional_commit_parents=[],branch_created=False,workflow_installed=False,activated=False,source_authorities=origins,source_inventory=inventory,author_checks=report,final_file_checks=dict(status='PASS',check_count=len(final_checks),checks=final_checks),roles=dict(controller_author='/root/verification_route',independent_controller_reviewer='/root',source_authors={t['metadata']['module']:t['source_author'] for t in targets},independent_source_reviewer='/root/support_witness_lean',activation_and_original_collection='/root'),native_executions=0,old_native_executions=0,provider_proof_archives_acquired=0,limitations=report['remaining'])
out=ROOT/'completed';out.mkdir(exist_ok=False)
for name,record in files.items():
    path=out/'payload'/name;path.parent.mkdir(parents=True,exist_ok=True);path.write_text(record['content'])
raw=dump(packet);(out/'FINAL_PROPOSAL.json').write_text(raw);(out/'AUTHOR_REPORT.json').write_text(dump(report));(out/'workflow.yml').write_text(workflow)
summary=dict(status=packet['status'],executed_checks=len(checks)+len(final_checks),author_checks=len(checks),final_file_bindings=len(final_checks),packet=pin(raw),payload_files=len(files),payload_tree=payload_tree,prepared_control=control_pin,manifest=packet['manifest'],workflow=pin(workflow),scope=SCOPE,recipe_counts=dict(preparer=len(prep_recipe),driver=len(driver_recipe),workflow=len(workflow_recipe)),native_processes=0,provider_requests=0,ref_changes=0)
(out/'FREEZE.json').write_text(dump(summary));print(dump(summary))
