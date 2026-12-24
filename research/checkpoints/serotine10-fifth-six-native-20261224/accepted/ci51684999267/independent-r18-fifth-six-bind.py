from pathlib import Path,PurePosixPath
import hashlib,json,re,zipfile,io
R=Path('/tmp/p196-root10-fifth6-accepted')
H=lambda b:hashlib.sha256(b).hexdigest()
checks=[]
def ck(v,s):
 if not v:raise AssertionError(s)
 checks.append(s)
b=(R/'original.zip').read_bytes();p=json.loads((R/'provider-source-binding-r18.json').read_text())
ck(len(b)==1707207 and H(b)=='869fed396a9a720ca5f2abe026d3cd16740a2de2bd51bda940b4ebd06b507174','exact original artifact')
ck(p['run']['id']==51684999267 and p['run']['conclusion']=='success' and p['run']['status']=='completed' and p['run']['head_sha']=='72de2bd1e79e081a64a8371b3c1f9bd6b2061bdc','actual successful original run/source')
ck(p['artifact']['id']==17808656172 and p['artifact']['size_in_bytes']==len(b) and p['artifact']['digest']=='sha256:'+H(b),'actual provider artifact binding')
with zipfile.ZipFile(io.BytesIO(b)) as z:
 ck(len(z.namelist())==122 and z.testzip() is None,'original122 member CRC')
 ck(all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts for n in z.namelist()),'safe original archive paths')
 rd=z.read;J=lambda n:json.loads(rd(n));P='p196-algorithm/p196-algorithm/';K=P+'research/checkpoints/serotine10-fifth-six-native-20261224/';E='_temp/r10-fifth-six-evidence/'
 f=J(K+'frozen-gate.json');r=J(E+'verification.json');before=J(E+'before.json');after=J(E+'after.json');oa=J(E+'after-original-inputs.json');t=J(E+'types-receipt.json')
 ck(H(rd(K+'frozen-gate.json'))=='592049fe7e7be9cb1ec0bb43c97f86a07a1ecd48a1b4927a8c73efd8f7853706','frozen5920 exact')
 ck((f['module_count'],f['endpoint_count'],len(f['new_modules']),len(f['new_endpoints']))==(31,169,2,6),'exact frozen31/169 and2/6')
 for n,h in f['controller_sha256'].items():ck(H(rd(K+n))==h,'exact executed controller '+n)
 ck(r['status']=='passed' and not r['errors'] and r['source_commit']==p['run']['head_sha'] and r['base']==f['base_commit']=='d778ada7e587574e3da8f5d5f5486536941523aa','original canonical acceptance/source/base')
 ck(r['toolchain']=='leanprover/lean4:v4.19.0' and 'version 4.19.0' in r['compiler_version'],'actual compiler4.19')
 ck(r['verification_script_sha256']==f['unchanged_verifier_sha256']=='825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9','unchanged official verifier')
 ck(r['phases']['build']=={'returncode':0,'selected_module_count':31,'status':'passed'},'actual31 build passed')
 kr=r['phases']['kernel_replay']
 ck(kr['status']=='passed' and not kr['errors'] and kr['incomplete_count']==0 and (kr['module_count'],kr['requested_replay_count'],kr['accepted_unchanged_count'],kr['batch_size'])==(31,2,29,1),'actual2 fresh SAME-object replays/29 accepted reused')
 ck(r['phases']['axioms']['status']=='passed' and r['phases']['axioms']['endpoint_entries_checked']==169,'actual169 canonical audits')
 old=before['inherited_product_sets']
 ck(len(old)==44 and old==after['inherited_product_sets']==oa['inherited_product_sets'],'all44 original source/object/trace/key sets unchanged')
 ck(all(d['status']=='passed' and d['source_commit']==r['source_commit'] and d['native_commands_by_checker']==0 and not d['ledger_modified_by_checker'] for d in [before,after,oa]),'all before/after receipts actual/read-only')
 olraw=rd(K+'original-kernel-replay-ok.json');ol=json.loads(olraw);ledger=J(P+'lean/.lake/kernel-replay-ok.json')
 ck(H(olraw)==f['original_ledger_sha256']=='7e35bdbef9ff31cf0b9b0ea90f9143e1e365c4ec2b5de573a447b7f78f1ccf68' and len(olraw)==3516 and len(ol)==29,'genuine unchanged original29 ledger')
 ck(len(ledger)==31 and set(ledger)==set(ol)|set(f['new_modules']),'exact successful31 accepted ledger names')
 for m,key in ol.items():ck(ledger[m]==key==old[m]['canonical_replay_key']==kr['accepted_module_keys'][m],'original accepted key '+m)
 restore=J('_temp/r10-fifth-six-reuse/restore-receipt.json')
 ck(restore['status']=='EXACT_ORIGINAL_PRODUCTS_RESTORED' and len(restore['source_checks'])==44 and len(restore['restored_products'])==308 and restore['ledger_sha256']==H(olraw) and not restore['ledger_synthesized'] and restore['native_commands']==0,'actual complete44 original restoration/no keys synthesized')
 ck(all(restore['source_checks']['lean/'+m.replace('.','/')+'.lean']==v['source_sha256'] for m,v in old.items()),'all44 original restored source pins')
 dep=J('_temp/r17-original-dependency-bindings.json')
 ck(dep['status']=='passed' and len(dep['records'])==14 and not dep['unaccepted_modules'] and not dep['ledger_modified'] and dep['native_commands_performed_by_this_check']==0,'original14 dependency closure check')
 pm=J(K+'partial-compile-manifest.json');pr=J('_temp/r10-fifth-six-partial-compile/restore-receipt.json')
 ck(H(rd(K+'partial-compile-manifest.json'))==f['partial_compile_reuse']['manifest_sha256']=='abc4ff710518ebf97153b575aac288b73e11d7005d4edfcdaf0466e913cb73c8','compiled-only manifest exact')
 ck(pr['new_acceptance_keys']==0 and not pr['ledger_modified'] and pr['native_commands']==0 and pr['official_replays_still_required']==2 and pr['full_imported_types_still_required']==6,'compiled-only reuse retained two fresh replays/full6')
 pb=rd(K+'attempts/ci51683585321/original.zip')
 ck(len(pb)==525532 and H(pb)==pm['artifact_sha256']=='9c3cff0ab8b710dbe19ac2b1dd2a3fc0cde9bdd7a5e3d1a6833977f8f17ca195','complete original failure58 preserved')
 with zipfile.ZipFile(io.BytesIO(pb)) as pz:
  ck(len(pz.namelist())==58 and pz.testzip() is None,'original failure58 CRC')
  for path,v in pm['files'].items():
   val=rd(P+path);pin={'bytes':len(val),'sha256':H(val)}
   ck(val==pz.read(v['archive_member']) and pin=={'bytes':v['bytes'],'sha256':v['sha256']}==before['compiled_only_original_q17_products'][path]==after['compiled_only_original_q17_products'][path],'original Q17 product unchanged '+path)
 full=rd(E+'ImportedTypes.lean.txt')
 ck(full==rd(K+'ImportedTypes.lean.txt') and H(full)==f['intended_audit']['source_sha256']==t['source_sha256']=='0cb96d416cf150d36b4a13db733b1dd32d3e9f51d2389f48c2a842e8ffeb17e9','actual full6 exact frozen source')
 ck(t['status']=='passed' and t['returncode']==0 and t['exact_six_intended_types_compiled'] and t['command'][:6]==['lake','env','lean','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true'],'actual strict full6 command exit0')
 ck(len(re.findall(r'^example\b',full.decode(),re.M))==6 and len(re.findall(r'^#print axioms ',full.decode(),re.M))==6,'six complete types/six axiom queries')
 imps=[];bodies=[]
 for short,pin in [('Incoming10176NineFifth','69cf41117959e49faea7feffab4e9e46f8dce012c4dabedd42c4ac8351c0b01e'),('Incoming10176SeventeenFifth','987eead7a2b6ea71220d3a95578086b9b7b26f52d756efbf2e78064b7d3f0ec9')]:
  a=rd(K+'audits/'+short+'.lean.txt');ck(H(a)==pin,'entire original3 audit '+short)
  s=a.decode();i=re.findall(r'^import [^\n]+\n',s,re.M);ck(len(i)==1,'original one import '+short);imps+=i;bodies.append(s[len(i[0]):])
 ck(full.decode()==''.join(dict.fromkeys(imps))+'\n'+''.join(bodies),'full6 assembled from entire unchanged original3 bodies')
 axs={n:[a.strip() for a in aa.split(',')] for n,aa in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",rd(E+'original.log').decode(),re.S)}
 ck(set(axs)==set(f['new_endpoints'])==set(t['observed_axioms']),'exact6 names in original raw audit stream')
 for n,a in axs.items():ck(a==t['observed_axioms'][n]==r['endpoint_audits']['Actual196NongrowthAdjacency']['observed_axioms'][n] and set(a)=={'propext','Classical.choice','Quot.sound'},'actual standard3 axioms '+n)
 modules={};products={}
 for m,v in f['new_modules'].items():
  stem=m.replace('.','/');short=m.rsplit('.',1)[1];s=rd(P+'lean/'+stem+'.lean');o=rd(P+'lean/.lake/build/lib/lean/'+stem+'.olean');tr=rd(P+'lean/.lake/build/lib/lean/'+stem+'.trace')
  ck(s==rd(P+v['snapshot']) and H(s)==v['source_sha256']==r['source_modules_sha256'][m],'actual source/snapshot/canonical identity '+m)
  key=H(r['toolchain'].encode()+o+tr);row={'source_sha256':H(s),'object_sha256':H(o),'trace_sha256':H(tr),'canonical_replay_key':key}
  ck(row==after['new_modules'][m] and key==ledger[m]==kr['accepted_module_keys'][m],'actual SAME-object/trace/replay key '+m)
  ns=[n for n in z.namelist() if n.startswith(P+'lean/') and Path(n).name.split('.')[0]==short];ck(len(ns)==8,'all8 original products '+m)
  for n in ns:products[n[len(P):]]={'bytes':len(rd(n)),'sha256':H(rd(n))}
  modules[m]={**row,'source_bytes':len(s),'object_bytes':len(o),'trace_bytes':len(tr)}
 ck(len(products)==16 and H(rd(E+'verification.json'))==after['report_sha256'] and after['six_intended_types']=='passed','original16 products/final report/type receipt')
 build=rd('_temp/r17-full-lake-build.log').decode()
 ck(set(re.findall(r'Built (P196[\w.]+)',build))=={'P196.Actual196NongrowthAdjacency.Incoming10176NineFifth'} and not re.search(r'Build(?:ing|t) P196\.Actual196NongrowthAdjacency\.Incoming10176SeventeenFifth(?:\W|$)',build),'only Q9 fresh compilation; Q17 original8 reused')
 ck(after['compiled_only_q17_originals_unchanged'] and not after['q17_source_recompiled'],'actual final partial reuse confirmation')
 inv=[json.loads(l) for l in rd('_temp/r17-lake-build-invocations.jsonl').decode().splitlines()]
 ck(len(inv)==3 and all(x['returncode']==0 and x['extra_native_invocations']==0 for x in inv) and set(inv[0]['command'][2:])==set(f['modules']),'actual exact31 selected build and checker-build commands successful')
 stream=rd(E+'verification-original.log').decode()
 ck('[kernel replay] 31 module(s); 29 unchanged since lean4checker last accepted them; 2 to re-check' in stream and '[kernel replay] 2/2 re-checked' in stream and '[axioms] 169 endpoints checked' in stream and 'ALL CHECKS PASSED' in stream,'original official selection/completion stream')
 result={'status':'PASSED_ORIGINAL_SIX_ENDPOINT_ACCEPTANCE_INDEPENDENT_R18','assertions':len(checks),'checks':checks,'source_commit':r['source_commit'],'base_commit':r['base'],'run_id':51684999267,'job_id':159769285097,'artifact_id':17808656172,'original_zip_bytes':len(b),'original_zip_sha256':H(b),'original_zip_members':122,'new_modules':modules,'new_endpoints':f['new_endpoints'],'original_new_products':products,'original_report_sha256':H(rd(E+'verification.json')),'original_after_sha256':H(rd(E+'after.json')),'original44_unchanged':True,'old_accepted_keys_unchanged':29,'selected_modules':31,'canonical_audits':169,'fresh_official_replays':2,'only_q9_fresh_source_compilation':True,'q17_original_eight_unchanged':True,'full_six_type_receipt':t,'native_commands_by_this_reader':0,'limits':'All16 new products and original Q17 compiled8 directly rehashed from genuine archives. Old44 full binaries are not duplicated in compact success ZIP; unchanged identities are bound through actual before/after reviewed hash checker records and original source restoration pins.'}
 (R/'independent-r18-fifth-six-acceptance.json').write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps({'status':result['status'],'assertions':len(checks),'new_modules':modules,'audit_seconds':t['wall_seconds'],'receipt_sha256':H((R/'independent-r18-fifth-six-acceptance.json').read_bytes()),'native_invocations':0},indent=2))
