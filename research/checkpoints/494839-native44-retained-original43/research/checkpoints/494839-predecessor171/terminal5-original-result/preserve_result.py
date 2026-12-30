from pathlib import Path
import base64,gzip,hashlib,json
P=Path(__file__).resolve().parent;D=P/'custody01';D.mkdir(exist_ok=False)
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(name,b):p=D/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b);return {'path':name,**pin(b)}
def js(v):return (json.dumps(v,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
raw=(P/'execution01/RESULT_DATA.json').read_bytes();rp=pin(raw)
assert rp=={'git_blob':'075fb3f5e81801a1af88cf861b8c3332ca43c11c','bytes':1660569,'sha256':'def1e8783dc5f42845f9c390f33408468b456c800ff65bf3e8e341de876feb09'}
data=json.loads(raw);proc=json.loads((P/'host01/PROCESS.json').read_text())
assert data['complete'] and proc['returncode']==0 and proc['result']==rp
compressed=gzip.compress(raw,mtime=0);encoded=base64.b64encode(compressed).decode();parts=[]
for i in range(0,len(encoded),200000):parts.append(save(f'parts/result-{i//200000:03}.b64',(encoded[i:i+200000]+'\n').encode()))
joined=''.join((D/x['path']).read_text().strip() for x in parts)
assert gzip.decompress(base64.b64decode(joined))==raw
files=list(parts)
for folder,names in [('host01',['STARTED.json','PROCESS.json','STDOUT.txt','STDERR.txt']),('execution01',['INPUT_AUTHENTICATION.json','INVOCATION_LOCK.json'])]:
 for n in names:files.append(save(f'original/{folder}/{n}',(P/folder/n).read_bytes()))
manifest={'schema':'p196-terminal-five-original-result-lossless-transport-v1','raw_original_result':rp,'compressed':pin(compressed),'encoding':'gzip mtime0, base64, concatenated in part order','parts':parts,'roundtrip':'FULL_BYTES_IDENTICAL','raw_git_blob_is_logical_not_physical_leaf':True}
files.append(save('RESULT_TRANSPORT.json',js(manifest)))
groups={}
for r in data['roots']:
 row=groups.setdefault(r['old_root_index'],{'old_index':r['old_root_index'],'prefix':r['prefix'][:-1],'positive_extras':[],'negative_extras':[]})
 row['positive_extras' if r['feasible'] else 'negative_extras'].append(r['extra'])
summary={'schema':'p196-terminal-five-result-summary-v1','status':'COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED','original_result':rp,'counts':data['counts'],'stats':data['stats'],'phase_live_counts':[sum(s['live'] for s in l['states']) for l in data['layers']],'all_45_old_positive_roots_still_have_extension':all(v['positive_extras'] for v in groups.values()),'old_root_exclusions':0,'unknown':0,'complete_all_alternatives':True,'native_invocations':0,'old_census_replays':0,'mathematical_scope':'A finite necessary-condition refinement. 517 of855 new five-prefix roots fail;338 have complete shared paths through the exact phase79 pair. Every one of45 old four-prefix roots retains some extension. No complete cap or P196 conclusion.','formalization':'Specification2356 and generic projectionbb10 are source-only; finite classification proof is outstanding.','original_process':proc,'source_peer':'b39f30b6c3d9adbbfb9dd276b4edb1b83bfc6254'}
files.append(save('SUMMARY.json',js(summary)))
files.append(save('ROOT_EXTENSION_DOMAINS.json',js(list(groups.values()))))
files.append(save('FIRST_WITNESS.json',js(data['witnesses'][0])))
files.append(save('preserve_result.py',Path(__file__).read_bytes()))
index={'schema':'p196-terminal-five-original-custody-index-v1','files':files,'logical_result':rp,'query_invocations':1,'query_replays':0,'old_census_replays':0,'new_native_invocations':0}
idx=save('INDEX.json',js(index));print(json.dumps({'index':idx,'files':len(files),'transport_parts':len(parts),'summary':next(f for f in files if f['path']=='SUMMARY.json')}))
