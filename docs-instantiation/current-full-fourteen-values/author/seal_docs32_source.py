from p196_io import *
import difflib

base=ROOT/'docs32/before/records/after'
current=ROOT/'docs32/current-source'
def put(name,value):
    return save('docs32/current-source/'+name,value if isinstance(value,bytes) else encode(value))
def linespans(a,b):
    aa=a.decode().splitlines(keepends=True); bb=b.decode().splitlines(keepends=True)
    offsets=[0]
    for line in aa: offsets.append(offsets[-1]+len(line.encode()))
    spans=[]
    for tag,i,j,k,l in difflib.SequenceMatcher(None,aa,bb,autojunk=False).get_opcodes():
        if tag!='equal': spans.append({'offset':offsets[i],'before':''.join(aa[i:j]),'after':''.join(bb[k:l])})
    return spans
def apply(a,spans):
    result=[]; cursor=0
    for s in spans:
        old=s['before'].encode(); replacement=s['after'].encode(); at=s['offset']
        assert at>=cursor and a[at:at+len(old)]==old
        result.extend((a[cursor:at],replacement));cursor=at+len(old)
    return b''.join(result+[a[cursor:]])
def inverse(spans):
    result=[]; delta=0
    for s in spans:
        result.append({'offset':s['offset']+delta,'before':s['after'],'after':s['before']})
        delta+=len(s['after'].encode())-len(s['before'].encode())
    return result

pairspec=[
 ('docs32_bind.js',base/'docs32_bind.js',current/'docs32_bind.js'),
 ('test_docs32_bind.js',base/'test_docs32_bind.js',current/'test_docs32_bind.js'),
 ('docs32-correspondence.json',base/'inputs/docs32-correspondence.before.json',current/'docs32-correspondence.template.json'),
 ('docs32-normalized.json',base/'inputs/docs32-normalized.before.json',current/'docs32-normalized.template.json'),
 ('native-value-contract.json',base/'inputs/existing-native-value-contract.json',current/'existing-native-value-contract.json'),
 ('partition.json',ROOT/'docs32/before/latest-partition.json',current/'existing-partition-contract.json'),
 ('native-values.template.json',base/'native-values.template.json',current/'native-values.template.json')]
records=[]; pairs=[]
for name,before,after in pairspec:
    a=before.read_bytes(); b=after.read_bytes(); forward=linespans(a,b); back=inverse(forward)
    assert apply(a,forward)==b and apply(b,back)==a
    oldname='before/'+name; newname='after/'+name
    records.extend([{'name':oldname,'identity':identity(a),'complete_utf8':a.decode()},
                    {'name':newname,'identity':identity(b),'complete_utf8':b.decode()}])
    pairs.append({'name':name,'before_record':oldname,'after_record':newname,'forward':forward,'inverse':back,'whole_forward_inverse':True})
extra=[('authoring.json',current/'authoring.json'),('fixtures/synthetic-values.json',current/'native-values.synthetic.json'),
 ('fixtures/result.json',current/'fixture-result.json'),('fixtures/process.json',current/'fixture-process.json'),
 ('fixtures/stdout',current/'fixture.stdout'),('fixtures/stderr',current/'fixture.stderr'),
 ('history/stale-fixture-observation.json',ROOT/'docs32/failed-fixture-observation.json'),
 ('history/premature-fixture-launch.json',ROOT/'docs32/draft-premature-fixture-launch/observation.json'),
 ('history/premature-fixture.stdout',ROOT/'docs32/draft-premature-fixture-launch/fixture.stdout'),
 ('history/premature-fixture.stderr',ROOT/'docs32/draft-premature-fixture-launch/fixture.stderr'),
 ('history/stale-tests.js',ROOT/'docs32/draft-stale-fixture/test_docs32_bind.js'),
 ('history/stale-authoring.json',ROOT/'docs32/draft-stale-fixture/authoring.json'),
 ('current-documents/observation.json',ROOT/'docs32/current-observation.json'),
 ('current-documents/OPEN_PROBLEMS.md',ROOT/'docs32/current/docs/OPEN_PROBLEMS.md'),
 ('current-documents/CURRENT_STATE.md',ROOT/'docs32/current/docs/CURRENT_STATE.md'),
 ('author/build.py',ROOT/'build_docs32_current.py'),('author/seal.py',ROOT/'seal_docs32_source.py'),
 ('author/run_fixtures.cjs',ROOT/'docs32/run_fixtures.cjs'),('author/run_fixture_process.py',ROOT/'docs32/run_fixture_process.py')]
for name,path in extra:
    b=path.read_bytes(); records.append({'name':name,'identity':identity(b),'complete_utf8':b.decode()})

new_docs=json.loads((current/'docs32-correspondence.template.json').read_bytes())
old_docs=json.loads((base/'inputs/docs32-correspondence.before.json').read_bytes())
new_norm=json.loads((current/'docs32-normalized.template.json').read_bytes())
old_norm=json.loads((base/'inputs/docs32-normalized.before.json').read_bytes())
validation=[]
def check(name,ok):
    validation.append({'name':name,'pass':bool(ok)}); assert ok,name
for i in range(16):
    if i!=3:
        check('literal preserved document row'+str(i),new_docs['files'][i]==old_docs['files'][i])
        check('literal preserved normalized row'+str(i),new_norm['components'][0]['entries'][i]==old_norm['components'][0]['entries'][i])
for i in range(1,28): check('literal historical link replacement'+str(i),new_docs['files'][3]['source_to_current'][i]==old_docs['files'][3]['source_to_current'][i])
values=json.loads((current/'native-values.template.json').read_bytes())
check('all fourteen actual values remain null',len(values['values'])==14 and all(x is None for x in values['values'].values()))
fixture=json.loads((current/'fixture-result.json').read_bytes())
check('all23 fixture cases pass',fixture['case_count']==23 and all(c['passed'] for c in fixture['cases']))
check('all213 fixture checks pass',fixture['check_count']==213 and all(c['pass'] for c in fixture['checks']))
check('same13 historical adoptions',sum(r['actual_adoption'] is not None for r in new_docs['files'])==13)
check('same3 pending paths',[r['path'] for r in new_docs['files'] if r['actual_adoption'] is None]==['docs/VERIFICATION.md','results/digit-carry/carry-profiles/MirroredSeventeenNineIncoming.md','reports/digit-carry/carry-profiles/mirrored-seventeen-nine-incoming/README.md'])
combined=(current/'combined-carrier.template.json').read_bytes()
old_index=(ROOT/'docs32/before/current-C30-index.json').read_bytes()
check('current C30 exact nested identity',encode(json.loads(combined)['archive139_source_index'])==old_index)
check('unchanged16MiB whole carrier bound',len(combined)<=16777216)
parts=[]
for i,start in enumerate(range(0,len(combined),1000000)):
    end=min(start+1000000,len(combined))
    # JSON text is ASCII except complete string content; split only at a UTF-8 boundary.
    while end<len(combined) and (combined[end]&0xc0)==0x80: end-=1
    if i and start!=parts[-1]['offset']+parts[-1]['identity']['bytes']:
        start=parts[-1]['offset']+parts[-1]['identity']['bytes']
    b=combined[start:end]
    parts.append({'path':'combined-parts/part-'+str(i).zfill(2)+'.utf8','offset':start,'identity':save('docs32/current-source/combined-parts/part-'+str(i).zfill(2)+'.utf8',b)})
assert b''.join((current/p['path']).read_bytes() for p in parts)==combined
source={'schema':'p196.docs32.current-full-scope.source.v2','status':'SOURCE_ONLY_UNINSTANTIATED_CURRENT_NATIVE_DOCUMENT_BINDER',
 'author_task':'/root','predecessor':identity((ROOT/'docs32/before/source-packet.json').read_bytes()),
 'canonical_context':{'commit':'519f1ffb5a9a4868c71b824c4a32bb43157fd259','tree':'018c02a9838fca4323db63120d76270a2e1e3cdc'},
 'frozen_native_source':{'commit':'00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1','tree':'cf93856c95ce7cdbc468fee77003b0610adbdadd'},
 'records':records,'complete_correspondence':pairs,'author_checks':validation,
 'combined_template':identity(combined),'combined_template_parts':parts,'unchanged_C30_index':identity(old_index),
 'scope':{'modules':7492,'mathematical_inputs':8181,'native_inputs':8185,'projects':685,'endpoint_entries':13362,'fresh_full_type_audits':5,'native_outputs':7,'real_native_values_bound':0},
 'fixture_result':identity((current/'fixture-result.json').read_bytes()),'fixture_process':identity((current/'fixture-process.json').read_bytes()),
 'current_producer_SOURCE':None,'current_consumer_SOURCE':None,'independent_review':None,
 'native_acceptance':None,'actual_instantiation':None,'canonical_mutation':False,'main_updated':False,
 'qualification':'This source replaces obsolete additive extension fields with five current audit bundles and preserves all other document rows and historical source pairs. The pure binder performs bounded DATA transformations only. Genuine current producer/consumer approvals and native originals remain required before filling values. The exact current C30 index is retained. Current OPEN_PROBLEMS and CURRENT_STATE bodies are preserved rather than overwritten by historical accounting outputs.'}
body=encode(source); pin=put('SOURCE.json',body)
source_parts=[]
text=body.decode(); start=0; number=0
while start<len(text):
    end=min(start+500000,len(text)); piece=text[start:end].encode()
    name='SOURCE-parts/part-'+str(number).zfill(2)+'.utf8'
    source_parts.append({'path':name,'identity':put(name,piece)})
    start=end;number+=1
index_record={'schema':'p196.docs32.current-source.index.v1','source':pin,'source_parts':source_parts,
 'complete_records':[{'name':r['name'],'identity':r['identity']} for r in records],
 'combined_template':identity(combined),'combined_template_parts':parts,
 'record_count':len(records),'complete_pairs':len(pairs),'author_checks':len(validation),'fixture_cases':23,'fixture_checks':213,
 'actual_native_values_bound':0,'remote_hosting_verified':False}
index_pin=put('INDEX.json',index_record)
print(json.dumps({'source':pin,'index':index_pin,'record_count':len(records),'pairs':len(pairs),'author_checks':len(validation),'source_parts':len(source_parts),'combined_parts':len(parts),'native_acceptance':False}),flush=True)
