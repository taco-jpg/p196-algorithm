from pathlib import Path
import ast,copy,hashlib,json,zipfile
P=Path("/tmp/p196-r25-recovery/repo/research/checkpoints/serotine25-7114-caller-gate-20261224");A=P/'attempts/ci51686431727-locator-failure';F=Path('/tmp/p196-root10-raw7114-failed')
checks=[]
def ok(n,v):
    if not v:raise AssertionError(n)
    checks.append(n)
def sha(b):return hashlib.sha256(b).hexdigest()
def pin(n,b,d):ok(n,len(b)==d['bytes'] and sha(b)==d['sha256'])
repair=json.loads((A/'locator-repair.json').read_bytes())
ob=(A/'original-bootstrap_runtime.py').read_bytes();oc=(A/'original-control.json').read_bytes();ow=(A/'original-workflow.candidate.yml').read_bytes()
nb=(P/'bootstrap_runtime.py').read_bytes();nc=(P/'control.json').read_bytes();nw=(P/'workflow.candidate.yml').read_bytes()
for n in ['bootstrap_runtime.py','control.json','workflow.candidate.yml']:pin('frozen repaired '+n,(P/n).read_bytes(),repair['changed_files'][n])
ok('original bootstrap',sha(ob)=='cc4afb42fbf65e3adb005e89c91eaff9a7c28f409cce93abf57e0a8ddf3c80ca')
ok('original control',sha(oc)=='f59b209b891a922a03e49fe21d5b54a28778483a3eb23568b936d5dc29b309de')
ok('original workflow',sha(ow)=='4b85f8eba76baa4c62f506c4c67c7d9040806d870f7568c7f57f707c93e74903')
old="    compiler=Path(command('locate-compiler',['elan','which','--toolchain',c['toolchain'],'lean'],a.repo)).resolve()\n"
new="    locator_env=dict(os.environ,ELAN_TOOLCHAIN=c['toolchain'])\n    compiler=Path(command('locate-compiler',['elan','which','lean'],a.repo,locator_env)).resolve()\n"
ok('only exact locator substitution',ob.decode().count(old)==1 and ob.decode().replace(old,new)==nb.decode())
ast.parse(nb.decode());ok('Python syntax',True)
oldc=json.loads(oc);newc=json.loads(nc);back=copy.deepcopy(newc);back['files']['bootstrap_runtime.py']=oldc['files']['bootstrap_runtime.py']
ok('all other control fields unchanged',back==oldc)
ok('workflow only control digest change',nw==ow.replace(sha(oc).encode(),sha(nc).encode()))
ok('helper uses supplied locator environment','subprocess.run(args,cwd=cwd,env=env,' in nb.decode())
ok('subprocess local copy not global mutation',"locator_env=dict(os.environ,ELAN_TOOLCHAIN=c['toolchain'])" in nb.decode() and "os.environ['ELAN_TOOLCHAIN']=" not in nb.decode())
for n,meta in newc['files'].items():pin('unchanged source/runtime pin '+n,(P/n).read_bytes(),meta)
ok('same1module2endpoints3stages27imports',(newc['new_modules'],newc['new_endpoints'],newc['new_native_stages'],newc['accepted_import_count'],len(newc['imports']))==(1,2,3,27,27))
ok('same1CPU8GiB1200s',newc['cpu_count']==1 and newc['memory_bytes']==8589934592 and newc['combined_native_budget_seconds']==1200)
ok('same592c target79d9 audit',newc['target']['source_sha256']=='592c39be6f0c2b41ba94677fca68772a72d5075a3d0de87e84a10d74527cfb25' and newc['target']['audit_sha256']=='79d9dded5734ed2197639e43a8bb1cb7f50f6f2cce014778e2814c1a893d2724')
ok('same Lean4.19 selector',newc['toolchain']=='leanprover/lean4:v4.19.0')
raw=(F/'original.zip').read_bytes()
ok('actual whole failure archive',len(raw)==878305 and sha(raw)=='d228e0cdc4b18fc49fac50e88fcd1497280043b8c8ec214806e41e21f7ed00ed')
with zipfile.ZipFile(F/'original.zip') as z:
    names=z.namelist();ok('actual84 members CRC',len(names)==84 and z.testzip() is None)
    def one(suffix):
        ns=[n for n in names if n.endswith(suffix)];ok('unique original '+suffix,len(ns)==1);return z.read(ns[0])
    for n,b in {'bootstrap_runtime.py':ob,'control.json':oc,'workflow.candidate.yml':ow}.items():ok('failed source actual '+n,one('research/checkpoints/serotine25-7114-caller-gate-20261224/'+n)==b)
    r={}
    for n in ['install-toolchain.json','install-toolchain.log','locate-compiler.json','locate-compiler.log']:
        b=one('_temp/r25-raw7114-evidence/runtime/'+n)
        ok('original tooling copies '+n,b==(A/n).read_bytes()==(F/'extracted/_temp/r25-raw7114-evidence/runtime'/n).read_bytes())
        r[n]=json.loads(b) if n.endswith('.json') else b.decode()
    ok('actual install0 locator1',r['install-toolchain.json']['returncode']==0 and r['locate-compiler.json']['returncode']==1)
    ok('actual rejected invocation',r['locate-compiler.json']['command']==['elan','which','--toolchain','leanprover/lean4:v4.19.0','lean'])
    ok('actual supported usage','elan which <command>' in r['locate-compiler.log'] and '--toolchain' in r['locate-compiler.log'])
    for n in ['install-toolchain','locate-compiler']:ok('original raw log digest '+n,r[n+'.json']['log_sha256']==sha(r[n+'.log'].encode()))
    before=json.loads(one('_temp/r25-raw7114-evidence/before.json'))
    ok('original27 staged inputs exact failed source',len(before['dependencies'])==27 and before['source_commit']=='e9070c611cc3c861d1876147d9b155e67833fecc' and before['native_invocations']==0)
    ok('no target native receipts',not any('/target/evidence/'+k+'.' in n for n in names for k in ['compile','replay','audit']))
    ok('failure before runtime identity',not any(n.endswith('/runtime/runtime-identity.json') for n in names))
binding=json.loads((A/'review-r17-official-elan-source-binding.json').read_text())
ok('pinned official release source',binding['repository']=='leanprover/elan' and binding['tag']=='v4.1.2' and binding['commit']=='58e8d545e33641f66dbcbd22c4283109e71757be')
texts={}
for path,meta in binding['sources'].items():
    b=Path(meta['local_cache']).read_bytes();pin('official source '+path,b,meta);texts[path]=b.decode()
cfg=texts['src/elan/config.rs'];cli=texts['src/elan-cli/elan_mode.rs'];common=texts['src/elan-cli/common.rs']
ok('official selector environment read','env::var("ELAN_TOOLCHAIN")' in cfg)
start=cfg.index('pub fn find_override(')
ok('environment priority before directory',cfg.index('if let Some(ref name) = self.env_override',start)<cfg.index('.settings_file',start))
ok('which uses common config and binary resolver','common::set_globals' in cli and 'which(cfg, m)' in cli and '.which_binary(&utils::current_dir()?, binary)?' in cli)
ok('common loads environment config','pub fn set_globals' in common and 'Cfg::from_env' in common)
ok('binary resolver follows override','find_override_toolchain_or_default' in cfg and 'self.find_override(path)?' in cfg)
out={'status':'MINIMAL_ELAN_LOCATOR_REPAIR_REVIEW_PASS','failed_source_commit':'e9070c611cc3c861d1876147d9b155e67833fecc','failed_run':51686431727,'failed_job':159774050177,'failed_zip_sha256':sha(raw),'actual_assertions':len(checks),'checks':checks,'changed_files':repair['changed_files'],'unchanged_scope':{'new_modules':1,'new_endpoints':2,'old_imports':27,'proof_stages':3,'cpu_count':1,'memory_bytes':8589934592,'combined_native_budget_seconds':1200},'original_native_target_stages':0,'native_invocations':0,'base370_review_reused_without_rerun':True,'official_Elan_source_commit':binding['commit'],'original_installed_Elan_version_claimed':False,'new_runtime_result':'PENDING_ROOT_SAME_ROUTE_RETRY','new_proof_acceptance':False}
(A/'review-r17-locator-repair.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='checks'}))
