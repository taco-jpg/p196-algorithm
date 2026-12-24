from pathlib import Path
import hashlib,json,re,shutil,zipfile
p=Path('/tmp/p196-root10-fifth6-accepted')
x=p/'extracted'
e=x/'_temp/r10-fifth-six-evidence'
out=p/'publication'
out.mkdir(exist_ok=True)
(out/'original').mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
checks=[]
def ck(name,ok):
 checks.append({'check':name,'passed':bool(ok)})
 assert ok,name
zraw=(p/'original.zip').read_bytes()
ck('exact_provider_archive',len(zraw)==1707207 and sha(zraw)=='869fed396a9a720ca5f2abe026d3cd16740a2de2bd51bda940b4ebd06b507174')
r=json.loads((e/'verification.json').read_text())
a=json.loads((e/'after.json').read_text())
b=json.loads((e/'before.json').read_text())
t=json.loads((e/'types-receipt.json').read_text())
ck('original_source_and_base',r['source_commit']==a['source_commit']=='72de2bd1e79e081a64a8371b3c1f9bd6b2061bdc' and r['base']=='d778ada7e587574e3da8f5d5f5486536941523aa')
ck('canonical31and169passed',r['status']=='passed' and not r['errors'] and len(r['requested_build_modules'])==31 and r['phases']['build']=={'returncode':0,'selected_module_count':31,'status':'passed'} and r['phases']['axioms']['endpoint_entries_checked']==169)
k=r['phases']['kernel_replay']
ck('two_first_official_replays29genuine_reuse',k['status']=='passed' and k['requested_replay_count']==2 and k['accepted_unchanged_count']==29 and k['incomplete_count']==0 and not k['errors'])
ck('all44originalsetsunchanged',len(a['inherited_product_sets'])==44 and a['inherited_product_sets']==b['inherited_product_sets'])
ck('all8originalq17productsunchanged',a['compiled_only_original_q17_products']==b['compiled_only_original_q17_products'] and a['compiled_only_q17_originals_unchanged'] and not a['q17_source_recompiled'])
ck('strict_full6types',t['returncode']==0 and t['status']=='passed' and t['exact_six_intended_types_compiled'] and len(t['observed_axioms'])==6 and '-DwarningAsError=true' in t['command'] and '-DautoImplicit=false' in t['command'])
allowed={'propext','Classical.choice','Quot.sound'}
ck('exact_allowed_new_axioms',all(set(v)==allowed for v in t['observed_axioms'].values()))
ck('all169axioms_allowed',len(r['endpoint_audits']['Actual196NongrowthAdjacency']['observed_axioms'])==169 and all(set(v)<=allowed for v in r['endpoint_audits']['Actual196NongrowthAdjacency']['observed_axioms'].values()))
ck('actual_report_and_fulltype_digests',sha((e/'verification.json').read_bytes())==a['report_sha256'] and sha((e/'ImportedTypes.lean.txt').read_bytes())==t['source_sha256']=='0cb96d416cf150d36b4a13db733b1dd32d3e9f51d2389f48c2a842e8ffeb17e9')
actual_audit=(e/'ImportedTypes.lean.txt').read_text()
ck('full6importedpropositions_present',len(re.findall(r'^example',actual_audit,re.M))==6 and len(re.findall(r'^#print axioms',actual_audit,re.M))==6)
lake=(x/'_temp/r17-full-lake-build.log').read_text()
built=re.findall(r'\]\s+(?:Built|Building)\s+(P196\.[\w.]+)',lake)
ck('q9onlyfreshmathcompile',built==['P196.Actual196NongrowthAdjacency.Incoming10176NineFifth'])
ck('no_failed_axioms_in_current_lake','sorryAx' not in lake)
manifest={}
inv=[]
with zipfile.ZipFile(p/'original.zip') as z:
 ck('original122members_crc',len(z.infolist())==122 and z.testzip() is None)
 for info in z.infolist():
  bb=z.read(info.filename)
  inv.append({'path':info.filename,'bytes':len(bb),'sha256':sha(bb)})
 targets=['Incoming10176NineFifth','Incoming10176SeventeenFifth']
 with zipfile.ZipFile(out/'accepted-fifth-six-products.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as dz:
  for module in targets:
   selected=[n for n in z.namelist() if n.startswith('p196-algorithm/p196-algorithm/lean/') and Path(n).name.split('.')[0]==module]
   ck('exact8products:'+module,len(selected)==8)
   for n in selected:
    path=n.removeprefix('p196-algorithm/p196-algorithm/')
    raw=z.read(n)
    manifest[path]={'bytes':len(raw),'sha256':sha(raw)}
    zi=zipfile.ZipInfo(path,date_time=(2026,12,24,0,0,0));zi.compress_type=zipfile.ZIP_DEFLATED;dz.writestr(zi,raw)
    ck('acceptedobjectsource:'+path,not path.endswith(('.lean','.olean','.trace')) or sha(raw)==a['new_modules']['P196.Actual196NongrowthAdjacency.'+module][{'.lean':'source_sha256','.olean':'object_sha256','.trace':'trace_sha256'}[Path(path).suffix]])
 ledger_name='p196-algorithm/p196-algorithm/lean/.lake/kernel-replay-ok.json'
 ledgerraw=z.read(ledger_name)
 ledger=json.loads(ledgerraw)
 ck('actual31keyledger',ledger==k['accepted_module_keys'] and len(ledger)==31)
 for module,meta in a['new_modules'].items():ck('genuine_new_replay_key:'+module,ledger[module]==meta['canonical_replay_key'])
 (out/'accepted-kernel-replay-ok.json').write_bytes(ledgerraw)
 ck('exact29selectedoldkeys',len(set(b['inherited_product_sets']) & set(ledger))==29)
 for key,meta in b['inherited_product_sets'].items():
  if key in ledger:ck('unchanged_old_key:'+key,ledger[key]==meta['canonical_replay_key'])
 for path,pin in b['compiled_only_original_q17_products'].items():ck('originalq17stillbyteexact:'+path,manifest[path]==pin)
(out/'accepted-fifth-six-products-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
(out/'original-artifact-members.json').write_text(json.dumps(inv,indent=2)+'\n')
for f in e.iterdir():
 if f.is_file():shutil.copyfile(f,out/'original'/f.name)
for source,dest in [('r17-full-lake-build.log','full-lake-build.log'),('r17-lake-build-invocations.jsonl','lake-build-invocations.jsonl'),('r17-original-dependency-bindings.json','original-dependency-bindings.json')]:
 f=x/'_temp'/source
 if f.exists():shutil.copyfile(f,out/'original'/dest)
for source,dest in [('r10-fifth-six-native-start.json','native-start.json'),('r10-fifth-six-reuse/restore-receipt.json','accepted44-restore-receipt.json'),('r10-fifth-six-partial-compile/restore-receipt.json','original-q17-restore-receipt.json')]:
 f=x/'_temp'/source
 if f.exists():shutil.copyfile(f,out/'original'/dest)
shutil.copyfile(p/'original-job.log',out/'original-job.log')
parts=[]
for i,offset in enumerate(range(0,len(zraw),196608)):
 raw=zraw[offset:offset+196608];name=f'original-zip-part-{i:02d}.bin';(out/name).write_bytes(raw)
 parts.append({'path':name,'offset':offset,'bytes':len(raw),'sha256':sha(raw)})
(out/'original-zip-parts.json').write_text(json.dumps({'artifact':17808656172,'run':51684999267,'bytes':len(zraw),'sha256':sha(zraw),'parts':parts},indent=2)+'\n')
receipt={'status':'ACCEPTED_ORIGINAL_SIX_ENDPOINTS','source_commit':r['source_commit'],'run':51684999267,'job':159769285097,'artifact':17808656172,'artifact_sha256':sha(zraw),'artifact_bytes':len(zraw),'artifact_members':122,'native_acceptance_basis':'original canonical verifier and strict full intended types, no new commands in this binder','original_command':'timeout 1200 python3 tools/verify.py --changed d778ada7e587574e3da8f5d5f5486536941523aa --report-json $RUNNER_TEMP/r10-fifth-six-evidence/verification.json','full_types_command':t['command'],'full_types_wall_seconds':t['wall_seconds'],'new_modules':a['new_modules'],'endpoints':t['observed_axioms'],'full_verification_sha256':sha((e/'verification.json').read_bytes()),'old44_unchanged':True,'q17_original_compile_reused':True,'new_ledger_sha256':sha(ledgerraw),'portable_zip_sha256':sha((out/'accepted-fifth-six-products.zip').read_bytes()),'portable_zip_bytes':(out/'accepted-fifth-six-products.zip').stat().st_size,'portable_members':len(manifest),'native_commands_by_this_script':0,'assertions':len(checks),'checks':checks}
(out/'root-original-acceptance.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({k:v for k,v in receipt.items() if k not in ['checks','endpoints','new_modules','full_types_command']}))

