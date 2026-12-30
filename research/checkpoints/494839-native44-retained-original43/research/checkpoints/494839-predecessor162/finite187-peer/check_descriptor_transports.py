#!/usr/bin/env python3
"""Hash only exact saved descriptor parts; no subject execution."""
import pathlib,json,hashlib
R=pathlib.Path('/workspace/scratch/494839441414/semantic_sparse_four_finite_review')
A=pathlib.Path('/workspace/scratch/494839441414/frontier_third_negative_certificate')
def pin(b):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
ctx=json.loads((R/'DESCRIPTOR_TRANSPORTS.json').read_text())
idx=json.loads((A/'FILE_INDEX.json').read_text())
paths={x['path']:x for x in idx['files']}
checks=[]
def ck(name,a,b=True):
    ok=a==b;checks.append({'name':name,'actual':a,'expected':b,'pass':ok})
    if not ok:raise AssertionError(name)
for key,file in [('declarations','DECLARATIONS.json'),('partitions','PARTITIONS.json')]:
    item=ctx[key];t=item['value'];raw=(A/'generated'/file).read_bytes()
    ck(key+' transport bytes',pin(item['text'].encode()),item['pin'])
    ck(key+' exact whole bytes',pin(raw),t['whole'])
    ck(key+' whole identity in packet',t['whole'],paths['generated/'+file]['pin'])
    ck(key+' preserved no-single-fetch qualification',t['whole_single_fetch_performed'],False)
    ck(key+' full parts readback retained',t['all_bytes_full_readback_via_parts'])
    offset=chars=0
    for i,p in enumerate(t['parts']):
        ck(key+' index '+str(i),p['index'],i)
        ck(key+' byte offset '+str(i),p['byte_offset'],offset)
        ck(key+' character offset '+str(i),p['character_offset'],chars)
        b=raw[offset:offset+p['pin']['bytes']]
        ck(key+' exact part '+str(i),pin(b),p['pin'])
        ck(key+' indexed part '+str(i),p['pin'],paths['generated/'+file[:-5]+'_parts/part%02d.txt'%i]['pin'])
        ck(key+' author readback '+str(i),p['full_readback'])
        offset+=len(b);chars+=len(b.decode('utf-8'))
    ck(key+' byte coverage',offset,len(raw))
    ck(key+' character coverage',chars,len(raw.decode('utf-8')))
out={'schema':'p196-sparse-four-descriptor-transport-check-v1','status':'PASS_EXACT_BYTES_ONLY','check_count':len(checks),'checks':checks,'invocations':{'Lean':0,'query':0,'model':0,'generator':0,'extractor':0},'qualification':'Full local descriptor bytes and all indexed remote part pins match. The author single-whole-fetch qualification is preserved.'}
(R/'DESCRIPTOR_TRANSPORT_COMPARISON.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'pin':pin((R/'DESCRIPTOR_TRANSPORT_COMPARISON.json').read_bytes())}))
