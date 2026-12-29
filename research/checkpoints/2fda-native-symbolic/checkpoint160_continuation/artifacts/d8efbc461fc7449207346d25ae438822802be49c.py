from pathlib import Path
import fcntl, json, hashlib

BASE = Path(__file__).resolve().parent
def pin(data):
    return {'blob': hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(), 'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data)}
def save(name, value):
    data = (json.dumps(value, ensure_ascii=False, indent=2)+'\n').encode()
    (BASE/name).write_bytes(data); return pin(data)

configuration = json.loads((BASE/'configuration.json').read_text())
first = json.loads((BASE/'metadata-attempt002/receipt.json').read_text())
assert first['status'] == 'PASS'
helpers = {'schema':'p196.orbit.eighteen-nongrowing.complete-standalone-author-helpers.v1',
           'author':'/root/orbit_route', 'language':'python3',
           'source':(BASE/'build.py').read_text(), 'configuration':configuration,
           'entrypoint':'build(complete_raw_text_dictionary, configuration)',
           'expected_whole_outputs':first['output_pins'],
           'returns':'Eight complete serialized JSON objects: API, closure, contract, history, mathematical dispositions, scope, DATA audit and full bindings.',
           'preserved_prior_execution':'Original failed001 and native002 receipts are read as immutable text; no Python/Lean driver, object codec, finite lookup or parent helper is invoked.',
           'full_reversible_directions':8}
save('helpers.json',helpers)
namespace={};exec(helpers['source'],namespace)
rows=json.loads((BASE/'input-map.json').read_text())['inputs']
raw={row['role']:Path(row['path']).read_text() if row['inline'] is None else row['inline'] for row in rows}
checks=[]
for role,expected in configuration['inputs'].items():checks.append({'kind':'whole_input','role':role,'pass':pin(raw[role].encode())==expected})
with open('/dev/shm/p196_2fda_native149/native-heavy.lock','a') as lock:
    fcntl.flock(lock,fcntl.LOCK_EX)
    generated=namespace['build'](raw,helpers['configuration'])
for role,body in generated.items():
    checks.append({'kind':'whole_output','role':role,'pass':body.encode()==(BASE/'metadata-attempt002'/role).read_bytes() and pin(body.encode())==helpers['expected_whole_outputs'][role]})
assert all(c['pass'] for c in checks),[c for c in checks if not c['pass']]
audit=json.loads(generated['audit.json']);assert audit['failed']==0
receipt={'schema':'p196.orbit.eighteen-nongrowing.complete-standalone-reproduction.v1','status':'PASS',
         'helpers':pin((BASE/'helpers.json').read_bytes()),'inputs':len(raw),'whole_outputs':len(generated),'complete_returned_objects':len(generated),'directions':8,
         'checks':checks,'passed':len(checks),'failed':0,'output_pins':helpers['expected_whole_outputs'],
         'author_data':audit['passed'],'mathematical_dispositions':9,'scope_dispositions':16,
         'native_invocations':0,'codec_invocations':0,'finite_lookup_evaluations':0,'parent_reproductions':0}
save('reproduction.json',receipt)
artifacts={role:{'path':str(BASE/'metadata-attempt002'/role),'pin':p} for role,p in first['output_pins'].items()}
for name in ['build.py','run_author.py','seal_author.py','helpers.json','configuration.json','input-map.json','reproduction.json','metadata-attempt002/receipt.json','metadata-preparation-history.json','metadata-attempt001/helpers.json','metadata-attempt001/reproduction.json','metadata-attempt001/scope.json']:
    artifacts[name]={'path':str(BASE/name),'pin':pin((BASE/name).read_bytes())}
save('publication-plan.json',{'schema':'p196.orbit.eighteen-nongrowing.complete-author-publication-plan.v1','status':'LOCAL_AUTHOR268_REPRODUCTION53_COMPLETE_REMOTE_PENDING','artifacts':artifacts,'counts':{'data':audit['passed'],'declarations':9,'public_endpoints':4,'scope':16,'total_author':audit['passed']+25,'inputs':45,'outputs':8,'objects':8,'directions':8,'reproduction':len(checks)}})
print(json.dumps({'status':'PASS','inputs':len(raw),'outputs':len(generated),'checks':len(checks),'author_data':audit['passed'],'artifacts':len(artifacts)}))
