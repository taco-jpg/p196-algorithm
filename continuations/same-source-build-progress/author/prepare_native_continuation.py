import ast, concurrent.futures, json, pathlib, subprocess, sys
sys.path.insert(0, '/workspace/p196-root301-work')
from p196_io import ROOT, identity, exact, blob, save, encode

base=ROOT/'native-continuation'
source=json.loads((base/'SOURCE.json').read_bytes())
records={r['role']:r for r in source['records']}
for role,r in records.items():
    body=r['body'].encode('utf-8')
    assert exact(identity(body),r['identity']),role
    save('native-continuation/materialized/'+role,body)
    if role.startswith('controls/') and role.endswith('.py'):
        ast.parse(body, filename=role)
manifest=json.loads(records['source-manifest.json']['body'])
recipe=json.loads(records['recipe.json']['body'])
parts=json.loads(records['evidence/donor-binding-parts.json']['body'])
jobs=[(r, 'native-continuation/donor-binding-parts/'+r['filename']) for r in parts['parts']]
jobs += [(r, 'native-continuation/materialized/controls/'+r['path']) for r in recipe['input_materialization']['input_data_files'] if r['path']!='inputs/compilation-progress/final-binding.json']
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    futures={pool.submit(blob,pin,dest):(pin,dest) for pin,dest in jobs}
    for f in concurrent.futures.as_completed(futures):
        pin,dest=futures[f]; data=f.result()
        print(json.dumps({'complete':dest,'bytes':len(data)}),flush=True)
whole=b''.join((ROOT/'native-continuation/donor-binding-parts'/r['filename']).read_bytes() for r in parts['parts'])
assert exact(identity(whole),parts['compact_runtime_binding'])
save('native-continuation/donor-binding.json',whole)
save('native-continuation/materialized/controls/inputs/compilation-progress/final-binding.json',whole)
derived=base/'derived-binding.json'
if not derived.exists():
    cmd=[sys.executable,'-I','-B',str(base/'materialized/author/derive_binding.py'),'--controls',str(base/'materialized/controls'),'--manifest',str(base/'materialized/source-manifest.json'),'--manifest-sha256',records['source-manifest.json']['identity']['sha256'],'--donor-binding',str(base/'donor-binding.json'),'--output',str(derived)]
    run=subprocess.run(cmd,capture_output=True,timeout=60)
    save('native-continuation/derive-stdout.txt',run.stdout)
    save('native-continuation/derive-stderr.txt',run.stderr)
    assert run.returncode==0,run.stderr.decode(errors='replace')
new=json.loads(derived.read_bytes()); old=json.loads(whole)
assert {k for k in set(old)|set(new) if old.get(k)!=new.get(k)}=={'control_files','compiler_policy_execution'}
assert new['source']==old['source'] and new['runtime_contract']==old['runtime_contract']
assert new['candidate_commit']=='00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1'
assert new['candidate_tree']=='cf93856c95ce7cdbc468fee77003b0610adbdadd'
assert new['compiler_policy_execution']['fresh_official_replays_required']==7492
assert new['compiler_policy_execution']['accepted_unchanged_count_required']==0
out={'schema':'p196.root301.native-continuation.binding-derivation.v1','source':identity((base/'SOURCE.json').read_bytes()),'before':identity(whole),'after':identity(derived.read_bytes()),'complete_part_count':len(parts['parts']),'input_file_count':len(recipe['input_materialization']['input_data_files']),'controls_count':len(manifest['files']),'unchanged_source':True,'unchanged_runtime':True,'all_fresh_replays':7492,'accepted_unchanged':0,'actual_native':None,'actual_authority':None,'actual_controller':None}
save('native-continuation/Root-binding-derivation.json',encode(out))
print(json.dumps(out,sort_keys=True),flush=True)
