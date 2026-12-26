"""Build the new Foundation-only Q5 scalar/physical route without proof execution."""
import ast, copy, hashlib, importlib.util, json, re, sys
from pathlib import Path
sys.dont_write_bytecode=True
ROOT=Path(__file__).parent
data=json.loads((ROOT/'INPUTS.json').read_text()); baseline=data['baseline_packet']; old=baseline['files']; targets=data['targets']
checks=[]
def check(name,value):
    if not value: raise AssertionError(name)
    checks.append(name)
def dump(value): return json.dumps(value,ensure_ascii=False,indent=2)+'\n'
def pin(raw):
    b=raw.encode() if isinstance(raw,str) else raw
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def item(raw): return dict(content=raw,**pin(raw))
def p3(row): return {k:row[k] for k in ('bytes','sha256','git_blob')}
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
        records.append(dict(path=path.rstrip('/'),git_tree=sha,entry_count=len(entries)));return sha
    return walk(root,''),records
FOUNDATION='P196.Foundations.LychrelDigitSums'
INLET='P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore'
MODULES=[t['metadata']['module'] for t in targets]
DIRECTORY='research/checkpoints/serotine91-q5-nine-rows-verification-20261224'
BRANCH='research/serotine91-q5-nine-rows-verify-20261224'
WORKFLOW='.github/workflows/serotine91-q5-nine-rows.yml'
DRIVER='q5_nine_rows_gate.py'
SCOPE=dict(new_module_count=2,new_endpoint_count=2,new_native_processes=6,old_module_count=1,old_native_processes=0,project_import_closure_count=3)
files={};rows=[];origins={}
for t in targets:
    md=t['metadata']; module=md['module']; short=module.split('.')[-1]; review=json.loads(t['review_raw'])
    for kind in ('source','audit','packet','review'):
        check(short+' immutable '+kind,pin(t[kind+'_raw'])==t[kind])
    for kind in ('source','audit'):
        check(short+' independent exact '+kind,all(review[kind][k]==t[kind][k] for k in ('bytes','sha256','git_blob')))
    check(short+' exact independent full1',review['module']==module and review['endpoints']==md['endpoints'] and review['full_imported_type']==md['type_examples'][0] and review['status']=='PASS_SOURCE_API_FULL1_NO_NATIVE')
    check(short+' exact literal full1 audit',t['audit_raw']==md['audit_header']+'\n'.join(md['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in md['audit_print_names']))
    check(short+' one exact endpoint and print spelling',len(md['endpoints'])==len(md['type_examples'])==len(md['audit_print_names'])==1)
    name=md['audit_print_names'][0]; endpoint=md['endpoints'][0]
    check(short+' namespace-resolved print endpoint',name==endpoint or (endpoint=='P196.Direct196Nongrowth.'+name and '\nopen P196.Direct196Nongrowth\n' in md['audit_header']))
    check(short+' exact source import list',re.findall(r'^import\s+(\S+)$',t['source_raw'],re.M)==md['imports'])
    origin=dict(kind='EXACT_NEW_SOURCE_PACKET_WITH_INDEPENDENT_FULL1_REVIEW',packet_blob=t['packet']['git_blob'],packet_bytes=t['packet']['bytes'],packet_sha256=t['packet']['sha256'],review_blob=t['review']['git_blob'],review_bytes=t['review']['bytes'],review_sha256=t['review']['sha256'],source_blob=t['source']['git_blob'],audit_blob=t['audit']['git_blob'],source_owner_commit=None)
    origins[module]=origin
    row=dict(module=module,source_sha256=t['source']['sha256'],source_bytes=t['source']['bytes'],original_source_commit=None,source_origin=origin,imports=md['imports'],endpoints=md['endpoints'],audit_print_names=md['audit_print_names'],audit_path='audits/'+short+'.lean.txt',type_examples=md['type_examples'],audit_header=md['audit_header'],audit_layout='batched',audit_bytes=t['audit']['bytes'],audit_sha256=t['audit']['sha256'])
    rows.append(row);files['sources/'+short+'.lean.txt']=item(t['source_raw']);files[row['audit_path']]=item(t['audit_raw'])
    for name,key in (('SOURCE_PACKET.json','packet_raw'),('ENDPOINTS.json','metadata_raw'),('support_source_review.json','review_raw')): files['targets/'+short+'/'+name]=item(t[key])
available={FOUNDATION}
for row in rows:
    check(row['module']+' exact topological imports',set(row['imports'])<=available);available.add(row['module'])
check('exact two-new one-old reachable inventory',len(available)==3 and INLET not in available)
base_input=json.loads(old['input.json']['content'])
spec=dict(schema='p196-r91-q5-nine-rows-input-v1',status='READY_WITH_EXACT_ACCEPTED_FOUNDATION',expected_branch=BRANCH,modules=rows,dependencies={FOUNDATION:base_input['dependencies'][FOUNDATION]},source_origins=origins,toolchain=base_input['toolchain'],checker_commit=base_input['checker_commit'],runtime=base_input['runtime'],scope=SCOPE)
files['input.json']=item(dump(spec));files['FOUNDATION_ORIGIN.json']=old['FOUNDATION_ORIGIN.json']
for name in ('successor_gate.py','consumer_runtime_hydrate.py','lean_source.py'):files[name]=old[name]
files['history/inlet_r1_controller_proposal.json']=item(dump(baseline))
check('exact preserved baseline raw packet',pin(files['history/inlet_r1_controller_proposal.json']['content'])==data['baseline_pin'])
files['history/three_cohort_prepare.py']=item(data['preparer_model']['content'])
check('exact preparer model pin',pin(data['preparer_model']['content'])==p3(data['preparer_model']))
AUTHORITIES={m:(o['packet_blob'],o['review_blob']) for m,o in origins.items()}
PRINT_NAMES=[r['audit_print_names'] for r in rows]

# Every source-independent helper function in the preparer is copied byte-for-byte.
preparer=data['preparer_model']['content']; prep_recipe=[]
def pr(before,after,count=1):
    global preparer
    check('preparer substitution '+str(len(prep_recipe)),preparer.count(before)==count)
    preparer=preparer.replace(before,after);prep_recipe.append(dict(before=before,after=after,count=count))
pr('Copy exact accepted objects and stage three new reviewed sources, without proof execution.','Copy exact accepted Foundation and stage two new reviewed sources, without proof execution.')
pr('serotine91-q5-nine-reviewed-cohort-verification-20261224',DIRECTORY.split('/')[-1])
pr('research/serotine91-q5-nine-reviewed-cohort-verify-20261224',BRANCH)
pr("INLET='P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore'\n",'')
old_modules="MODULES=['P196.Direct196Nongrowth.ElevenFiveFourFiveIncomingCore','P196.Direct196Nongrowth.ElevenFiveFourFiveCenterGap','P196.Direct196Nongrowth.ElevenFiveFourMirroredNineAdvance']"
pr(old_modules,'MODULES='+repr(MODULES))
authorities_line=next(line for line in preparer.splitlines() if line.startswith('AUTHORITIES='))
pr(authorities_line,'AUTHORITIES='+repr(AUTHORITIES)+'\nAUDIT_PRINT_NAMES='+repr(PRINT_NAMES))
pr('p196-q5-nine-cohort-payload-v1','p196-q5-nine-rows-payload-v1')
pr('p196-r91-q5-nine-cohort-input-v1','p196-r91-q5-nine-rows-input-v1')
pr("        adapter=load('r91_cohort_original_binding',directory/'cohort_binding.py')\n        binding=adapter.require_ready(spec)\n        require(set(spec['dependencies'])=={FOUNDATION,INLET} and spec['dependencies'][INLET]==binding['identity'],'Exact two original dependencies required')", "        require(spec['status']=='READY_WITH_EXACT_ACCEPTED_FOUNDATION' and set(spec['dependencies'])=={FOUNDATION},'Exact accepted Foundation-only scope required')\n        require([r['audit_print_names'] for r in spec['modules']]==AUDIT_PRINT_NAMES,'Exact original audit print spellings required')")
pr("review['status'] in ('PASS_STATIC_FULL1_R1_CENTER_ARGUMENT_CONDITIONAL_ONLY','PASS_SOURCE_API_MATH_NATIVE_PENDING') and review['check_count']==[58,85,91][index]", "review['status']=='PASS_SOURCE_API_FULL1_NO_NATIVE' and review['check_count']==[52,72][index] and review['full_imported_type']==row['type_examples'][0]")
pr("('module','endpoints','audit_header','type_examples','audit_layout')", "('module','endpoints','audit_print_names','audit_header','type_examples','audit_layout')")
pr("for n in row['endpoints']),'Expanded audit differs')", "for n in row['audit_print_names']),'Expanded audit differs')\n            printed=row['audit_print_names'][0]; endpoint=row['endpoints'][0]\n            require(printed==endpoint or (endpoint=='P196.Direct196Nongrowth.'+printed and '\\nopen P196.Direct196Nongrowth\\n' in row['audit_header']),'Exact namespace-resolved endpoint differs')")
pr("        expected_inlet=json.loads(payload['inlet/EXPECTED_ROW.json'])\n        originals={role:fetch(descriptor) for role,descriptor in binding['files'].items()}\n        inlet_receipt=adapter.validate_inlet(spec,originals,expected_inlet,engine.parse_axioms)\n",'')
pr("('q5_nine_cohort_gate.py','successor_gate.py','consumer_runtime_hydrate.py','lean_source.py','cohort_binding.py')", "('q5_nine_rows_gate.py','successor_gate.py','consumer_runtime_hydrate.py','lean_source.py')")
pr("        for role,suffix in [('source','.lean'),('object','.olean')]: install(packet/('work/'+INLET.replace('.','/')+suffix),originals[role])\n        for role,raw in originals.items():\n            if role not in ('source','object'): install(packet/'provenance/inlet'/role,raw)\n",'')
pr("('input.json','FOUNDATION_ORIGIN.json','inlet/EXPECTED_ROW.json')", "('input.json','FOUNDATION_ORIGIN.json')")
pr("        save(packet/'provenance/INLET_COPY_RECEIPT.json',inlet_receipt)\n",'')
pr("schema='p196-r91-q5-nine-cohort-control-v1'", "schema='p196-r91-q5-nine-rows-control-v1'")
pr("dependencies=spec['dependencies'],accepted_inlet=binding,", "dependencies=spec['dependencies'],")
pr('EXACT_THREE_TARGET_COHORT_PREPARED_NO_NATIVE','EXACT_TWO_TARGET_Q5_NINE_ROWS_PREPARED_NO_NATIVE')
files['prepare_rows.py']=item(preparer)

# The accepted one-target driver already supports ordered target arrays.
driver=old['mirrored_inlet_core_gate.py']['content'];driver_recipe=[]
def dr(before,after,count=1):
    global driver
    check('driver substitution '+str(len(driver_recipe)),driver.count(before)==count)
    driver=driver.replace(before,after);driver_recipe.append(dict(before=before,after=after,count=count))
dr('Verify one new physical core with exact accepted Foundation and no old proof execution.','Verify two new Q5 nine-row modules with exact accepted Foundation and no old proof execution.')
dr('MODULES = ["'+INLET+'"]','MODULES = '+json.dumps(MODULES))
dr('COUNTS = [2]','COUNTS = [1, 1]\nAUDIT_PRINT_NAMES = '+repr(PRINT_NAMES))
dr('BRANCH = "'+baseline['branch']+'"','BRANCH = "'+BRANCH+'"')
dr('SOURCE_PACKET = "377e30c65a956d64fcc6db3d93454d0e8b3a7d91"\nSOURCE_REVIEW = "7f52d3624c9c85e3f84ca5c0182809b433afc97d"','SOURCE_AUTHORITIES = '+repr({m:{'packet_blob':o['packet_blob'],'review_blob':o['review_blob']} for m,o in origins.items()}))
dr('GROUPS = ["five_four_mirrored_inlet_core2"]','GROUPS = ["five_four_five_next_scalar1", "five_four_five_next_physical1"]')
old_scope='One new Foundation-only physical core, two complete imported endpoint types and three new proof stages. The exact accepted Foundation source/object/trace are copied from original carrier17b2cf with zero old compilation or replay. Root alone collects and publishes original outcomes.'
scopes=['New Q5 nine-row scalar full1, with only the exact accepted Foundation copied; zero old native.','New Q5 nine-row physical full1, using the SAME scalar object accepted earlier in this original run; zero old native.']
dr('SCOPES = ["'+old_scope+'"]','SCOPES = '+json.dumps(scopes))
dr('"mirrored_inlet_core_gate.py"','"'+DRIVER+'"')
dr('Exactly one new mirrored-inlet core required','Exactly the two new Q5 nine-row modules required')
dr('["batched"] * 1','["batched"] * 2')
dr('p196-r91-five-four-mirrored-inlet-core-control-v1','p196-r91-q5-nine-rows-control-v1')
dr('''    h.require(control["source_origin"]["packet_blob"] == SOURCE_PACKET
              and control["source_origin"]["review_blob"] == SOURCE_REVIEW,
              "Exact source packet and independent full2 review required")''','''    h.require(control["status"] == "READY_WITH_EXACT_ACCEPTED_FOUNDATION", "Exact ready scope required")
    h.require(set(control["source_origins"]) == set(MODULES), "Both immutable source authorities required")
    h.require([row["audit_print_names"] for row in rows] == AUDIT_PRINT_NAMES,
              "Exact source-reviewed audit print spellings required")
    for name in MODULES:
        h.require(all(control["source_origins"][name][key] == value
                      for key, value in SOURCE_AUTHORITIES[name].items()),
                  "Exact immutable source packet and independent full1 review required")''')
dr('row["source_origin"] == control["source_origin"]','row["source_origin"] == control["source_origins"][name]')
dr('''    h.require(closure == set(sources) == set(MODULES) | {FOUNDATION}
              and len(closure) == 2, "Exact one-new/one-old reachable closure differs")''','''    h.require(closure == set(sources) == set(MODULES) | {FOUNDATION}
              and len(closure) == 3, "Exact two-new/one-old reachable closure differs")''')
dr('h.NATIVE_PROCESSES == 3, "Exactly three new native proof stages required"','h.NATIVE_PROCESSES == 6, "Exactly six new native proof stages required"')
dr('"ONE_MODULE_TWO_ENDPOINTS_PASS"','"TWO_MODULES_TWO_ENDPOINTS_PASS"',2)
dr('"native_processes": 3','"native_processes": 6')
dr(old_scope,'Two new source-reviewed Q5 nine-row modules in fixed order, two complete endpoint audits and six new proof stages. Only exact accepted Foundation is copied with zero old native. The physical target is blocked unless the scalar target passes; complete original partial outcomes remain preserved.')
dr('''        "".join("#print axioms " + name + "\\n" for name in row["endpoints"])''','''        "".join("#print axioms " + name + "\\n" for name in row["audit_print_names"])''')
dr('''        h.require(len(row["endpoints"]) == count, "Module endpoint scope differs")''','''        h.require(len(row["endpoints"]) == count, "Module endpoint scope differs")
        for printed, endpoint in zip(row["audit_print_names"], row["endpoints"]):
            h.require(printed == endpoint or
                      (endpoint == "P196.Direct196Nongrowth." + printed and
                       "\\nopen P196.Direct196Nongrowth\\n" in row["audit_header"]),
                      "Original audit print name resolves to a different endpoint")''')
files[DRIVER]=item(driver)

template=old['workflow.template.yml']['content']; workflow_recipe=[]
def wr(before,after,count=None):
    global template
    found=template.count(before)
    check('workflow substitution '+str(len(workflow_recipe)),found>0 and (count is None or count==found))
    template=template.replace(before,after);workflow_recipe.append(dict(before=before,after=after,count=found))
wr('Serotine91 Five Four Mirrored Inlet Core','Serotine91 Q5 Nine Row Scalar and Physical',1)
wr(baseline['directory'],DIRECTORY);wr(baseline['branch'],BRANCH);wr(baseline['workflow_path'],WORKFLOW)
wr('serotine91-five-four-mirrored-inlet-core','serotine91-q5-nine-rows')
wr('prepare_packet.py','prepare_rows.py');wr('mirrored_inlet_core_gate.py',DRIVER)
wr('r91-mirrored-inlet','r91-q5-nine-rows')
wr('Copy only pinned Foundation Git blobs and prepare the new full2 core','Copy only pinned Foundation Git blobs and prepare two new full1 targets',1)
wr('Compile the new core replay the same object and audit both complete types','Compile scalar then physical replay each same object and audit both complete types',1)
files['workflow.template.yml']=item(template)
outcomes=old['save_job_outcomes.py']['content'].replace('p196-mirrored-inlet-original-job-outcomes-v1','p196-q5-nine-rows-original-job-outcomes-v1')
files['save_job_outcomes.py']=item(outcomes)
exporter=old['export_console_evidence.py']['content'];begin=exporter.index('ALLOWLIST = (');end=exporter.index('\n\n\ndef sha256',begin)
p='r91-q5-nine-rows';allow=[(p+'-prepare/preparation.json',131072),(p+'-prepare/packet/control.json',262144),(p+'-prepare/packet/provenance/input.json',262144),(p+'-prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json',65536),(p+'-prepare/packet/provenance/FOUNDATION_ORIGIN.json',65536),(p+'-preflight/control.json',262144),(p+'-preflight/result.json',131072),(p+'-runtime-receipt.json',262144),(p+'-run/control.json',262144),(p+'-run/result.json',1048576),(p+'-run/progress.json',1048576)]
for index,row in enumerate(rows):
    short=row['module'].split('.')[-1];rel=row['module'].replace('.','/')
    allow += [(p+'-prepare/packet/work/'+rel+'.lean',131072),(p+'-prepare/packet/'+row['audit_path'],65536)]
    allow += [(p+'-run/work/'+rel+suffix,limit) for suffix,limit in (('.lean',131072),('.olean',16777216),('.trace',1048576))]
    module=p+'-run/modules/'+str(index).zfill(2)+'-'+short
    allow += [(module+'/ImportedAudit.lean',65536),(module+'/result.json',524288),(module+'/evidence/control.json',131072),(module+'/evidence/dependency-reuse.json',131072)]
    for stage in ('compile','replay','audit'):allow += [(module+'/evidence/'+stage+'.json',131072),(module+'/evidence/'+stage+'.log',1048576)]
allow += [(p+'-'+name+'.log',1048576) for name in ('prepare','preflight','runtime','gate')]+[(p+'-job-outcomes.json',65536)]
literal='ALLOWLIST = (\n'+''.join('    ('+json.dumps(name)+', '+str(limit)+'),\n' for name,limit in allow)+')'
exporter=exporter[:begin]+literal+exporter[end:]
exporter=exporter.replace('P196_R91_INLET_BYTES_V1','P196_R91_Q5_NINE_ROWS_BYTES_V1').replace('literal new-inlet evidence allowlist','literal two-new-module evidence allowlist')
files['export_console_evidence.py']=item(exporter)
check('all new exporter paths unique',len(allow)==len(set(n for n,_ in allow)))
check('only two new object bodies exportable',len([n for n,_ in allow if n.endswith('.olean')])==2)
check('no accepted dependency source/object bodies exported',not any(FOUNDATION.replace('.','/') in n or INLET.replace('.','/') in n for n,_ in allow))

# Prove exact derivation and untouched helpers before constructing the pin-only control.
def reconstruct(original,recipe):
    s=original
    for edit in recipe:
        check('recipe current occurrence '+str(len(s))+' '+edit['before'][:30],s.count(edit['before'])==edit['count'])
        s=s.replace(edit['before'],edit['after'])
    return s
check('complete preparer recipe reconstructs bytes',reconstruct(data['preparer_model']['content'],prep_recipe)==preparer)
check('complete driver recipe reconstructs bytes',reconstruct(old['mirrored_inlet_core_gate.py']['content'],driver_recipe)==driver)
check('complete workflow recipe reconstructs bytes',reconstruct(old['workflow.template.yml']['content'],workflow_recipe)==template)
def functions(text):
    return {n.name:ast.get_source_segment(text,n) for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)}
for label,previous,current,changed in (
    ('preparer',data['preparer_model']['content'],preparer,{'main'}),
    ('driver',old['mirrored_inlet_core_gate.py']['content'],driver,{'main','expected_audit'}),
    ('exporter',old['export_console_evidence.py']['content'],exporter,set())):
    a=functions(previous);b=functions(current)
    check(label+' exact function inventory',set(a)==set(b))
    for name in a:
        if name not in changed:check(label+' unchanged whole function '+name,a[name]==b[name])
for name in ('successor_gate.py','consumer_runtime_hydrate.py','lean_source.py'):
    check('unchanged whole helper '+name,files[name]==old[name])
native_start=driver.index('            before = h.NATIVE_PROCESSES');native=driver[native_start:native_start+1015]
check('exact native call block1015',pin(native)['sha256']=='8d6af0750b0ff715a9b51babe27bb7e08f6d2d6941f49318d124b8004b802224')
engine=old['successor_gate.py']['content'];run=functions(engine)['run_stage']+'\n'
check('exact run_stage2118',len(run.encode())==2118 and pin(run)['sha256']=='a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2')
check('whole engine29007',len(engine.encode())==29007 and pin(engine)['sha256']=='a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6')
for name,record in files.items():
    if name.endswith('.py'):check('actual Python AST '+name,isinstance(ast.parse(record['content']),ast.Module))
check('Foundation only no Inlet copy adapter','accepted_inlet' not in preparer and 'cohort_binding' not in preparer and 'accepted_inlet' not in driver and 'cohort_binding' not in driver)
check('complete baseline tree reproduced',git_tree(old)[0]==baseline['computed_payload_tree'])

files['ENDPOINT_PRINT_BINDING.json']=item(dump(dict(schema='p196-q5-nine-rows-literal-audit-name-binding-v1',modules=[dict(module=r['module'],full_endpoints=r['endpoints'],literal_print_names=r['audit_print_names'],audit_header=r['audit_header'],full_type_examples=r['type_examples'],source_packet=origins[r['module']]['packet_blob'],source_review=origins[r['module']]['review_blob']) for r in rows],source_audit_bytes_changed=False,reason='The physical audit uses the existing open P196.Direct196Nongrowth and a shorter qualified print name. The renderer preserves that exact reviewed spelling while receipt parsing requires the actual fully qualified theorem name.')))
files['BASELINE_METADATA_NOTE.json']=item(dump(dict(schema='p196-q5-nine-rows-baseline-history-v1',baseline_proposal=data['baseline_pin'],historical_bad_parent_reference=dict(kind='git_blob',sha='8b614f9374b8d41ec8998bad52a8afe2d48c1a2c',not_a_commit=True),proposed_primary_actual_commit=data['latest_genuine_primary'],semantic_old_modules=[FOUNDATION],inlet_only_control_model_not_imported=True,current_sources_are_separate_unexecuted_targets=True)))
files['README.md']=item('''# Q5 nine-row scalar and physical cohort

This is a separate inactive route for two new modules: ElevenFiveFourFiveNextScalar followed by ElevenFiveFourFiveNextPhysical. Both exact source packets and independent full1 reviews are included. The physical module uses the very same scalar object produced, replayed and audited earlier in this original run.

Only the accepted Foundation source, object and trace are copied from the immutable original carrier. The new scope is two modules, two full endpoint audits and six native stages; old scope is one module with zero native work, giving closure three. InletCore is a controller model and is not an imported proof dependency here. The earlier three-target incoming/center/advance cohort is separate.

The source and audit bodies are unchanged. The physical audit's shorter qualified print name is preserved under its existing namespace opening, explicitly mapped to the full endpoint identity. The unchanged parse_axioms function still requires exactly the actual full theorem names and only standard logical axioms.

The whole native engine, runtime hydrator, source policy, 1,015-byte native-call block and 2,118-byte run_stage are unchanged. Each stage retains one thread, 8 GiB, 1,200 CPU and wall seconds, and warningAsError. The isolated workflow uses explicit bash and read-only GitHub permissions, copies only pinned Foundation Git blobs, preserves partial outcomes and uploads the complete original artifact. Its bounded read-only console exporter emits only current source/audit/control/log files and the two NEW objects. There is no acceptance publisher.

The prepared control is reproduced through a data-only file-pin calculation; no generated preparer/driver main, runtime hydration or proof process was run by this author. The proposal has no candidate or activated branch. Root independently reviews the controller and exclusively owns activation and original receipt collection. Original failures and the interrupted U4 are not retried.
''')
files['CONTROLLER_DERIVATION.json']=item(dump(dict(schema='p196-q5-nine-rows-exact-controller-derivation-v1',baseline=data['baseline_pin'],preparer_model={k:v for k,v in data['preparer_model'].items() if k!='content'},preparer_replacements=prep_recipe,driver_replacements=driver_recipe,workflow_replacements=workflow_recipe,old_foundation_only=True,scope=SCOPE,native_call_block=pin(native),run_stage=pin(run),source_review_independence='Root authored both sources; Support independently reviewed both full1 interfaces. Verifier authors this controller; Root independently reviews its controls.',generated_preparer_executed=False,generated_driver_executed=False,native_processes=0,provider_acquisitions=0)))

prepared={}
def staged(name,raw):
    check('unique prepared path '+name,name not in prepared)
    prepared[name]={k:pin(raw)[k] for k in ('bytes','sha256')}
for name in (DRIVER,'successor_gate.py','consumer_runtime_hydrate.py','lean_source.py'):staged(name,files[name]['content'])
for row in rows:
    short=row['module'].split('.')[-1]
    staged('work/'+row['module'].replace('.','/')+'.lean',files['sources/'+short+'.lean.txt']['content'])
    staged(row['audit_path'],files[row['audit_path']]['content'])
    for name in ('SOURCE_PACKET.json','ENDPOINTS.json','support_source_review.json'):
        rel='targets/'+short+'/'+name;staged('provenance/'+rel,files[rel]['content'])
origin=json.loads(files['FOUNDATION_ORIGIN.json']['content']);copied=[]
check('sole unchanged Foundation identity',origin['accepted_identity']==spec['dependencies'][FOUNDATION])
for suffix,key in (('.lean','source_sha256'),('.olean','object_sha256'),('.trace','trace_sha256')):
    descriptor=origin['material'][suffix]
    check('original Foundation authority '+suffix,descriptor['commit']=='17b2cf7b36f12dc5536cda75ca7510ac842755c3' and descriptor['path'].endswith('P196/Foundations/LychrelDigitSums'+suffix) and descriptor['sha256']==origin['accepted_identity'][key])
    prepared['work/'+FOUNDATION.replace('.','/')+suffix]={k:descriptor[k] for k in ('bytes','sha256')}
    copied.append(dict(suffix=suffix,**p3(descriptor)))
for name in ('input.json','FOUNDATION_ORIGIN.json'):staged('provenance/'+name,files[name]['content'])
foundation_receipt=dict(status='EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE',carrier=origin['carrier'],files=copied,native_processes=0,dependency_compilations=0,dependency_replays=0,provider_proof_archives_downloaded=0)
staged('provenance/FOUNDATION_COPY_RECEIPT.json',dump(foundation_receipt))
control=dict(schema='p196-r91-q5-nine-rows-control-v1',status=spec['status'],modules=rows,dependencies=spec['dependencies'],toolchain=spec['toolchain'],checker_commit=spec['checker_commit'],runtime=spec['runtime'],source_origins=origins,dependency_compilations=0,dependency_replays=0,files=dict(sorted(prepared.items())))
control_raw=dump(control); control_pin=pin(control_raw)
check('complete ready control without unresolved input','PENDING' not in repr(control))
check('control source artifacts only three closure modules',set(n[:-5].replace('/','.') for n in prepared if n.startswith('work/') and n.endswith('.lean'))=={'work.'+m for m in available})
check('all current object files are absent',not any(n.endswith('.olean') and not n.endswith('P196/Foundations/LychrelDigitSums.olean') for n in prepared))
files['PREPARED_CONTROL_REPRODUCED.json']=item(control_raw)
files['PREPARATION_FILE_MAP.json']=item(dump(dict(status='DATA_ONLY_DETERMINISTIC_PIN_RECONSTRUCTION',files=control['files'],original_foundation_bytes_reacquired=False,generated_preparer_executed=False,generated_driver_executed=False,provider_requests=0,native_processes=0)))

# Pure validation only, loaded without executing any generated main or native stage.
functions_dir=ROOT/'data_functions';functions_dir.mkdir(exist_ok=True)
for name in ('successor_gate.py','lean_source.py'):(functions_dir/name).write_text(files[name]['content'])
def load(name,path):
    ms=importlib.util.spec_from_file_location(name,path);obj=importlib.util.module_from_spec(ms);ms.loader.exec_module(obj);return obj
h=load('q5_rows_existing_pure_engine',functions_dir/'successor_gate.py');policy=load('q5_rows_existing_pure_policy',functions_dir/'lean_source.py')
for row in rows:
    short=row['module'].split('.')[-1]
    h.validate_source(files['sources/'+short+'.lean.txt']['content'].encode(),policy,row['imports'])
    h.validate_source(files[row['audit_path']]['content'].encode(),policy,[row['module']])
    check('pure source/import guard '+short,True)
check('native counter untouched',h.NATIVE_PROCESSES==0)
check('expected workflow immutable runtime artifact','/actions/artifacts/17786433755/zip' in template)
check('expected explicit bash','defaults:\n  run:\n    shell: bash\n' in template)
check('expected read-only workflow permissions','permissions:\n  contents: read\n  actions: read\n' in template and 'contents: write' not in template)
program=Path(__file__).read_text();files['build_two.py']=item(program)
report=dict(schema='p196-q5-nine-rows-author-controller-checks-v1',status='PASS_SOURCE_BOUND_TWO_MODULE_INACTIVE_CONTROLLER',check_count=len(checks),checks=checks.copy(),program=pin(program),baseline=data['baseline_pin'],sources={t['metadata']['module']:dict(source=t['source'],audit=t['audit'],source_packet=t['packet'],independent_review=t['review']) for t in targets},scope=SCOPE,prepared_control=control_pin,source_audit_changes=False,python_ast=True,pure_source_validation=True,generated_preparer_main=False,generated_driver_main=False,runtime_hydration=False,native_processes=0,old_native_processes=0,provider_requests=0,ref_changes=0,remaining=['Independent full controller review','Inactive publication and exact candidate binding','Root sole activation and original collection'])
files['AUTHOR_STATIC_CHECKS.json']=item(dump(report))
manifest=dict(schema='p196-q5-nine-rows-payload-v1',files={n:{k:r[k] for k in ('bytes','sha256')} for n,r in sorted(files.items())})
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
payload_tree,trees=git_tree(files)
packet=dict(schema='p196-q5-nine-rows-two-module-inactive-proposal-v1',status='READY_FOR_INDEPENDENT_CONTROLLER_REVIEW',repository='taco-jpg/p196-algorithm',directory=DIRECTORY,branch=BRANCH,workflow_path=WORKFLOW,driver=DRIVER,scope=SCOPE,files=files,payload_file_count=len(files),computed_payload_tree=payload_tree,computed_trees=trees,manifest=pin(files['payload_manifest.json']['content']),expected_prepared_control=control_pin,workflow=item(workflow),candidate=None,proposed_primary_parent=data['latest_genuine_primary'],proposed_additional_commit_parents=[],branch_created=False,workflow_installed=False,activated=False,source_authorities=origins,author_checks=report,final_file_checks=dict(status='PASS',check_count=len(final_checks),checks=final_checks),roles=dict(controller_author='/root/verification_route',independent_controller_reviewer='/root',source_authorship='/root',independent_source_reviewer='/root/support_witness_lean',activation_and_original_collection='/root'),native_executions=0,old_native_executions=0,provider_proof_archives_acquired=0,limitations=report['remaining'])
out=ROOT/'completed';out.mkdir(exist_ok=False)
for name,record in files.items():
    p=out/'payload'/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(record['content'])
raw=dump(packet);(out/'FINAL_PROPOSAL.json').write_text(raw);(out/'AUTHOR_REPORT.json').write_text(dump(report));(out/'workflow.yml').write_text(workflow)
summary=dict(status=packet['status'],current_executed_checks=len(checks)+len(final_checks),author_checks=len(checks),final_file_bindings=len(final_checks),packet=pin(raw),payload_files=len(files),payload_tree=payload_tree,prepared_control=control_pin,manifest=packet['manifest'],workflow=pin(workflow),scope=SCOPE,recipe_counts=dict(preparer=len(prep_recipe),driver=len(driver_recipe),workflow=len(workflow_recipe)),native_processes=0,provider_requests=0)
(out/'FREEZE.json').write_text(dump(summary));print(dump(summary))
