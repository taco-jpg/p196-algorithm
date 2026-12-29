from pathlib import Path
import ast,base64,hashlib,json,re,shutil,tempfile,zlib

R=Path(__file__).resolve().parent
source=(R.parent/'frontier-d6-restore-cache01/controller.cache-candidate02.py').read_text()
assert hashlib.sha1(b'blob '+str(len(source.encode())).encode()+b'\0'+source.encode()).hexdigest()=='d5ab6d62f4e8a7c3d14a81453f842ae930eeef33'
names={'digest','git_hash','pin','save','blob','restore_physical_pins','prepare_restore_cache'}
nodes=[n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef) and n.name in names]
assert {n.name for n in nodes}==names
indexraw=(R/'cache99/CACHE_INDEX.json').read_bytes();index=json.loads(indexraw)
restore_raw=(R/'restore99.json').read_bytes();restore=json.loads(restore_raw)
paths=json.loads((R/'cache99/CARRIER_PATHS.json').read_text())
scratch_parent=Path('/tmp')
assert shutil.disk_usage(scratch_parent).free>index['cached_bytes']+67108864
mem_available=int(next(l.split()[1] for l in Path('/proc/meminfo').read_text().splitlines() if l.startswith('MemAvailable:')))*1024
assert mem_available>index['cached_bytes']+268435456
root=Path(tempfile.mkdtemp(prefix='p196-frontier-root99-cache-validation-',dir=scratch_parent))
ns={'Path':Path,'json':json,'hashlib':hashlib,'re':re,'base64':base64,'zlib':zlib,'MAX_BLOB':67108864,'ROOT':root,
    'RESTORE_PHYSICAL_BLOB_CACHE':{},'RESTORE_REQUIRED_CACHE_PINS':{},'RESTORE_CACHE_BLOCK_BYTES':8388608,'RESTORE_CACHE_CARRIER_BYTES':3500000}
exec(compile(ast.fix_missing_locations(ast.Module(body=nodes,type_ignores=[])),'<exact-controller-functions>','exec'),ns)
indexpin=ns['pin'](indexraw);ns['PLAN']={'restore_plan':ns['pin'](restore_raw),'restore_cache':indexpin}
requests=[];verified={};logical=[]

def api(path):
 assert path.startswith('/git/blobs/')
 sha=path.rsplit('/',1)[1];requests.append(sha)
 if sha==indexpin['git_blob']:b=indexraw
 else:
  assert sha in paths,'Unexpected uncovered provider request during offline validation'
  b=Path(paths[sha]).read_bytes()
 return {'sha':sha,'encoding':'base64','content':base64.b64encode(b).decode()}

ns['api']=api
ns['prepare_restore_cache'](restore_raw,restore['files'])
underlying=ns['blob']

def audited_blob(p):
 b=underlying(p)
 sha=p.get('git_blob',p.get('git_blob_sha'))
 verified[sha]={'git_blob':sha,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
 return b

ns['blob']=audited_blob
covered={p['git_blob'] for p in index['cached_physical_blobs']}
for row in restore['files']:
 required=ns['restore_physical_pins']([row])
 if all(p['git_blob'] in covered for p in required):
  b=audited_blob(row)
  logical.append({'module':row['module'],'kind':row['kind'],'pin':ns['pin'](b)})
for p in index['cached_physical_blobs']:
 if p['git_blob'] not in verified:audited_blob(p)
assert len(covered)==198 and len(logical)==198 and len(restore['files'])==198
assert not index['uncached_physical_blobs'] and index['uncached_bytes']==0
assert covered.issubset(verified)
assert all(verified[p['git_blob']]==p for p in index['cached_physical_blobs'])
assert requests==[indexpin['git_blob']]+[b['packed_transport']['git_blob'] for b in index['bundles']]
report={'schema':'p196.frontier.actual-cache-exact-controller-validation.v1','status':'PASS_ALL198_ORIGINAL_FILES_AND_CURRENT99_MANIFEST_NO_PROOF_ACCEPTANCE',
        'source':ns['pin'](Path(__file__).read_bytes()),'controller':ns['pin'](source.encode()),'cache_index':indexpin,
        'restore_plan':ns['pin'](restore_raw),'actual_mocked_API_requests':requests,'actual_network_requests':0,
        'covered_physical_blobs_verified':len(covered),'original_complete_logical_files_verified':len(logical),
        'logical_files':logical,'verified_blob_pins':list(verified.values()),
        'complete_cache_receipt':json.loads((root/'RESTORE_CACHE_RECEIPT.json').read_text()),
        'accepted_compile':0,'accepted_replay':0,'native_calls':0,'provider_acquisitions_in_this_fixture':0,
        'derived_cache_scratch':str(root),'scratch_removed_after_success':False}
out=R/'ACTUAL_CACHE_VALIDATION.json';out.write_text(json.dumps(report,indent=2)+'\n')
assert root.parent==scratch_parent and root.name.startswith('p196-frontier-root99-cache-validation-')
shutil.rmtree(root)
report['scratch_removed_after_success']=True;out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ('status','cache_index','restore_plan','covered_physical_blobs_verified','original_complete_logical_files_verified','actual_network_requests','native_calls','scratch_removed_after_success')}))
