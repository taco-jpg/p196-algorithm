from pathlib import Path,PurePosixPath
import hashlib,json,re,zipfile
root=Path('/tmp/p196-root10-forward4-accepted')
artifact=root/'original.zip'
sha=lambda b:hashlib.sha256(b).hexdigest()
checks=[]
def check(v,label):
 if not v:raise AssertionError(label)
 checks.append(label)
b=artifact.read_bytes()
check(len(b)==756464 and sha(b)=='b1ac4e1a31df5293a56a5abeb77622e4d355119047eadd4a8e04422fe85dfb69','actual original provider artifact size/hash')
provider=json.loads((root/'provider-source-binding-r18.json').read_text())
check(provider['run']['status']=='completed' and provider['run']['conclusion']=='success','original provider run completed successfully')
check(provider['run']['head_sha']=='d778ada7e587574e3da8f5d5f5486536941523aa','original provider source')
check(provider['artifact']['id']==17805439503 and provider['artifact']['size_in_bytes']==len(b) and provider['artifact']['digest']=='sha256:'+sha(b),'actual provider artifact binding')
with zipfile.ZipFile(artifact) as z:
 check(z.testzip() is None and len(z.namelist())==65,'original sixty-five member CRC')
 check(all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts for n in z.namelist()),'original archive safe paths')
 prefix='p196-algorithm/p196-algorithm/'
 packet=prefix+'research/checkpoints/serotine10-forward-four-native-20261224/'
 evidence='_temp/r10-forward-four-evidence/'
 read=lambda n:z.read(n)
 js=lambda n:json.loads(read(n))
 fraw=read(packet+'frozen-gate.json');f=json.loads(fraw)
 check(sha(fraw)=='1aba3abc4558a822c9b0718c5fce53281f6c9d6582afc127445cece7c2bcfc2e','exact final frozen contract')
 check(f['base_commit']=='cdd4ad43f56881510f3ae89f1a3ac06354bfc7c5','unchanged accepted base')
 check(f['module_count']==29 and f['endpoint_count']==163 and len(f['new_endpoints'])==4,'frozen exact29/163/four scope')
 for name,pin in f['controller_sha256'].items():check(sha(read(packet+name))==pin,'original executed controller '+name)
 check(f['controller_sha256']['check-bound-products.py']=='4dec764b9d7c497004430c2b76dbe3cbbbe4e83ce890156bbe1709bae1819a62','reviewed original42 failure-preserving checker')
 rr=read(evidence+'verification.json');report=json.loads(rr)
 check(report['status']=='passed' and not report['errors'],'canonical original report passed')
 check(report['source_commit']==provider['run']['head_sha'] and report['base']==f['base_commit'],'report actual source/base')
 check(report['toolchain']=='leanprover/lean4:v4.19.0' and 'version 4.19.0' in report['compiler_version'],'actual Lean4.19 runtime')
 check(report['verification_script_sha256']==f['unchanged_verifier_sha256']=='825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9','unchanged canonical verifier')
 check(report['phases']['build']=={'returncode':0,'selected_module_count':29,'status':'passed'},'actual selected build exit0/29')
 replay=report['phases']['kernel_replay']
 check(replay['status']=='passed' and not replay['errors'] and replay['incomplete_count']==0,'official replay completed without error')
 check(replay['module_count']==29 and replay['requested_replay_count']==2 and replay['accepted_unchanged_count']==27 and replay['batch_size']==1,'exact two fresh official replays/twenty-seven reused')
 check(report['phases']['axioms']['status']=='passed' and report['phases']['axioms']['endpoint_entries_checked']==163,'actual canonical163 audits')
 before=js(evidence+'before.json');after=js(evidence+'after.json');oldafter=js(evidence+'after-original-inputs.json')
 check(before['status']==after['status']==oldafter['status']=='passed','all actual before/after input checks passed')
 check(before['source_commit']==after['source_commit']==oldafter['source_commit']==report['source_commit'],'all input checks same source')
 old=before['inherited_product_sets']
 check(len(old)==42 and old==after['inherited_product_sets']==oldafter['inherited_product_sets'],'all forty-two original source/object/trace/key sets unchanged')
 check(all(x['native_commands_by_checker']==0 and x['ledger_modified_by_checker']==False for x in [before,after,oldafter]),'input binders did not run proofs or rewrite ledger')
 oldledger=read(packet+'original-kernel-replay-ok.json')
 check(len(oldledger)==3264 and sha(oldledger)==f['original_ledger_sha256']=='6be770d1bdc64df10d65b5925bff5014f46e8e2cb25a43f2de23dc1029888a44','genuine original27-key bytes')
 ol=json.loads(oldledger);ledger=js(prefix+'lean/.lake/kernel-replay-ok.json')
 check(len(ol)==27 and set(ol)==set(f['old_selected_modules']),'exact original27 key names')
 check(len(ledger)==29 and set(ledger)==set(ol)|set(f['new_modules']),'actual exact29-key ledger')
 for module,key in ol.items():
  check(ledger[module]==key==old[module]['canonical_replay_key']==replay['accepted_module_keys'][module],'unchanged actual accepted key '+module)
 restore=js('_temp/r10-forward-four-reuse/restore-receipt.json')
 check(restore['status']=='EXACT_ORIGINAL_PRODUCTS_RESTORED' and len(restore['source_checks'])==42 and len(restore['restored_products'])==294,'actual complete42 source/294 companion restoration')
 check(restore['ledger_sha256']==sha(oldledger) and restore['ledger_synthesized']==False and restore['native_commands']==0,'restoration genuine ledger/no native')
 for module,row in old.items():
  path='lean/'+module.replace('.','/')+'.lean'
  check(restore['source_checks'][path]==row['source_sha256'],'restored original source pin '+module)
 dep=js('_temp/r17-original-dependency-bindings.json')
 check(dep['status']=='passed' and not dep['unaccepted_modules'] and dep['ledger_modified']==False and dep['native_commands_performed_by_this_check']==0,'original dependency closure passed without native or modification')
 check(len(dep['records'])==14,'exact fourteen original dependency records')

 types=js(evidence+'types-receipt.json');full=read(evidence+'ImportedTypes.lean.txt')
 check(full==read(packet+'ImportedTypes.lean.txt'),'actual imported audit identical to frozen snapshot')
 check(sha(full)==f['intended_audit']['source_sha256']==types['source_sha256']=='1b7071bed5440f44ac7e67e24c4a22a86c07f9689e908ac46726a46a3a761be9','all four full-type source bindings')
 check(types['status']=='passed' and types['returncode']==0 and types['exact_four_intended_types_compiled']==True,'actual full-type command exited0')
 check(types['command'][0:6]==['lake','env','lean','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true'],'actual strict imported command flags')
 check(len(re.findall(r'^example\b',full.decode(),re.M))==4 and len(re.findall(r'^#print axioms ',full.decode(),re.M))==4,'actual four complete examples/four queries')
 imps=[];bodies=[]
 for short,expected in [('Incoming10176Fourth','02664551356a5595c7ff3fb2f429b8a4dd2602af865b8276ce9c9b4352a4ceab'),('Incoming10176FourthCuts','242b16b84377808c9971a6314cfac6933514e81d747f626624059c7bc306f0ed')]:
  a=read(packet+'audits/'+short+'.lean.txt');check(sha(a)==expected,'original author full-type audit '+short)
  s=a.decode();imports=re.findall(r'^import [^\n]+\n',s,re.M);check(len(imports)==1,'one original audit import '+short);imps+=imports;bodies.append(s[len(imports[0]):])
 check(full.decode()==''.join(dict.fromkeys(imps))+'\n'+''.join(bodies),'both original full audit bodies preserved byte-for-byte')
 rawaxioms=read(evidence+'original.log').decode().replace('\n ',' ')
 observed={name:[] if not axioms else [a.strip() for a in axioms.split(',')] for name,axioms in re.findall(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",rawaxioms,re.M)}
 check(set(observed)==set(f['new_endpoints'])==set(types['observed_axioms']),'actual exact four imported theorem names')
 canonical=report['endpoint_audits']['Actual196NongrowthAdjacency']['observed_axioms']
 for endpoint,axs in observed.items():
  check(axs==types['observed_axioms'][endpoint]==canonical[endpoint],'raw/imported/canonical axiom maps '+endpoint)
  check(set(axs)<={'propext','Classical.choice','Quot.sound'},'allowed axioms '+endpoint)
 modules={};products={}
 for module,row in f['new_modules'].items():
  stem=module.replace('.','/');short=module.rsplit('.',1)[1]
  source=read(prefix+'lean/'+stem+'.lean');obj=read(prefix+'lean/.lake/build/lib/lean/'+stem+'.olean');trace=read(prefix+'lean/.lake/build/lib/lean/'+stem+'.trace')
  check(source==read(prefix+row['snapshot']) and sha(source)==row['source_sha256'],'exact original source/snapshot '+module)
  check(report['source_modules_sha256'][module]==sha(source),'canonical report source pin '+module)
  key=sha(report['toolchain'].encode()+obj+trace)
  computed={'source_sha256':sha(source),'object_sha256':sha(obj),'trace_sha256':sha(trace),'canonical_replay_key':key}
  check(computed==after['new_modules'][module],'actual source/object/trace/key after binding '+module)
  check(ledger[module]==key==replay['accepted_module_keys'][module],'same-object official accepted key '+module)
  names=[n for n in z.namelist() if n.startswith(prefix+'lean/') and Path(n).name.split('.')[0]==short]
  check(len(names)==8,'exact eight original source/compiled companions '+module)
  for n in names:
   data=read(n);products[n[len(prefix):]]={'bytes':len(data),'sha256':sha(data)}
  modules[module]={**computed,'object_bytes':len(obj),'trace_bytes':len(trace),'source_bytes':len(source)}
 check(len(products)==16,'exact sixteen new original products')
 check(sha(rr)==after['report_sha256'] and after['four_intended_types']=='passed','final actual acceptance binds report/full types')
 reg=js(prefix+'lean/registry.d/Actual196NongrowthAdjacency.json')['Actual196NongrowthAdjacency']
 check(len(reg['modules'])==29 and len(reg['endpoints'])==163,'original actual registry counts')
 build=read('_temp/r17-full-lake-build.log').decode()
 built=set(re.findall(r'Built (P196[\w.]+)',build))
 check(built==set(f['new_modules']),'only the two new mathematical sources actually compiled')
 inv=[json.loads(x) for x in read('_temp/r17-lake-build-invocations.jsonl').decode().splitlines()]
 check(len(inv)==3 and all(x['returncode']==0 and x['extra_native_invocations']==0 for x in inv),'actual one math build and two checker-tool builds exit0')
 check(set(inv[0]['command'][2:])==set(f['modules']),'original math build requested exact twenty-nine modules')
 stream=read(evidence+'verification-original.log').decode()
 check('[kernel replay] 29 module(s); 27 unchanged since lean4checker last accepted them; 2 to re-check' in stream,'original official replay selection log')
 check('[kernel replay] 2/2 re-checked' in stream and '[axioms] 163 endpoints checked' in stream and 'ALL CHECKS PASSED' in stream,'actual official completion and audit stream')
 result={'status':'PASSED_ORIGINAL_FOUR_ENDPOINT_ACCEPTANCE_INDEPENDENT_R18','assertions':len(checks),'checks':checks,
 'source_commit':report['source_commit'],'base_commit':report['base'],'run_id':51680939676,'artifact_id':17805439503,
 'original_zip_bytes':len(b),'original_zip_sha256':sha(b),'original_zip_members':65,
 'new_modules':modules,'new_endpoints':f['new_endpoints'],'original_new_products':products,
 'original_report_sha256':sha(rr),'original_before_sha256':sha(read(evidence+'before.json')),
 'original_after_sha256':sha(read(evidence+'after.json')),'original42_unchanged':True,'old_accepted_keys_unchanged':27,
 'selected_modules':29,'canonical_audits':163,'fresh_official_replays':2,'full_four_type_receipt':types,
 'native_commands_by_this_reader':0,
 'limits':'Both new source/object/trace/key sets and all16 new products were directly rehashed from the original artifact. All42 original inherited sets were verified through the actual before/after records of the exact reviewed hash checker; their full old binaries are intentionally not duplicated in this compact artifact.'}
(root/'independent-r18-forward-four-acceptance.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ['checks','original_new_products']},indent=2))
