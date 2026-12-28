from pathlib import Path
import json, hashlib, zlib, base64, sys
root=Path(sys.argv[1])
def pin(data):
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}
result=json.loads((root/'RESULT.json').read_text())
files={}
for name in ['INPUT.json','MATERIALIZATION.json','PLAN.json','RESULT.json','NATIVE_ATTEMPT_STARTED.json','RUN.py']:
    p=root/name
    if p.exists(): files['native/'+name]=p.read_text()
for p in sorted((root/'logs').glob('*')):
    if p.is_file(): files['native/logs/'+p.name]=p.read_text()
for role in ['source','audit']:
    p=Path(result['selected'][role]['path'])
    expected=result['selected'][role]
    raw=p.read_bytes()
    assert pin(raw)['sha256']==expected['sha256']
    rel='sources/'+result['module'].replace('.','/')+'.lean' if role=='source' else 'audit/ImportedAudit.lean'
    files[rel]=raw.decode()
objects=[]
for kind,expected in result.get('outputs',{}).items():
    data=Path(expected['path']).read_bytes()
    for k,v in pin(data).items(): assert expected[k]==v
    compressed=zlib.compress(data,9)
    raw=base64.b64encode(compressed).decode()+'\n'
    rel='objects/'+result['module'].split('.')[-1]+'.'+kind+'.zlib.b64'
    files[rel]=raw
    objects.append({'path':rel,'codec':'zlib+base64','decoded':expected,'encoded':pin(raw.encode()),'compressed_bytes':len(compressed)})
index={'schema':'p196-exact-objects-zlib-base64-v1','module':result['module'],'source':result['selected']['source'],'native_status':result['status'],'objects':objects}
files['OBJECTS.json']=json.dumps(index,indent=2)+'\n'
transport=[]
for item in objects:
    rel=item['path']
    raw=files.pop(rel)
    if len(raw.encode())>196608:
        parts=[]
        for i in range(0,len(raw),196608):
            text=raw[i:i+196608]
            partrel=rel+'.part'+str(i//196608).zfill(3)
            target=root/'publication'/partrel
            target.parent.mkdir(parents=True,exist_ok=True)
            data=text.encode()
            if target.exists(): assert target.read_bytes()==data
            else: target.write_bytes(data)
            p={'path':partrel,'encoded':pin(data)}
            parts.append(p);transport.append({'path':partrel,'local':str(target),**pin(data)})
        item.pop('path')
        item['parts']=parts
    else:
        target=root/'publication'/rel
        target.parent.mkdir(parents=True,exist_ok=True)
        data=raw.encode()
        if target.exists(): assert target.read_bytes()==data
        else: target.write_bytes(data)
        transport.append({'path':rel,'local':str(target),**pin(data)})
files['OBJECTS.json']=json.dumps(index,indent=2)+'\n'
print(json.dumps({'result':result,'files':files,'objects':index,'transport':transport},ensure_ascii=False))
