import hashlib, json, pathlib

AUTHOR = pathlib.Path('/dev/shm/p196_2fda_native149/orbit-eighteen-nongrowing-author160')
ROOT = pathlib.Path('/dev/shm/p196_2fda_native149/cap-eighteen-nongrowing-peer160')

def pin(s):
    b=s.encode('utf-8') if isinstance(s,str) else s
    return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}

def emit(x):
    return json.dumps(x,ensure_ascii=False,indent=2)+'\n'

def main():
    ROOT.mkdir(parents=True,exist_ok=True)
    h=json.loads((AUTHOR/'helpers.json').read_text())
    im=json.loads((AUTHOR/'input-map.json').read_text())
    raw={}; rows=[]
    for row in im['inputs']:
        s=row['inline'] if row.get('inline') is not None else pathlib.Path(row['path']).read_bytes().decode('utf-8')
        assert pin(s)==row['pin']==h['configuration']['inputs'][row['role']],row['role']
        raw[row['role']]=s
        rows.append({'role':row['role'],'path':row['path'],'pin':pin(s),'inline':row.get('inline')})
    for f in ['api','closure','contract','history','mathematics','scope','audit','bindings']:
        path=AUTHOR/'metadata-attempt002'/(f+'.json');s=path.read_bytes().decode('utf-8')
        assert pin(s)==h['expected_whole_outputs'][f+'.json'],f
        role='author-output:'+f+'.json';raw[role]=s;rows.append({'role':role,'path':str(path),'pin':pin(s)})
    for f in ['helpers.json','final-intake.json','final-index.json','reproduction.json','input-map.json']:
        path=AUTHOR/f;s=path.read_bytes().decode('utf-8');role='author:'+f
        raw[role]=s;rows.append({'role':role,'path':str(path),'pin':pin(s)})
    (ROOT/'complete-inputs.json').write_text(emit({'inputs':raw}),encoding='utf-8')
    (ROOT/'input-map.json').write_text(emit({'schema':'p196.cap.eighteen-nongrowing.peer-input-map.v1','reviewer':'/root/cap_analysis','inputs':rows}),encoding='utf-8')
    (ROOT/'configuration.json').write_text(emit({'schema':'p196.cap.eighteen-nongrowing.peer-configuration.v1','reviewer':'/root/cap_analysis','author':'/root/orbit_route','module':h['configuration']['module'],'inputs':{k:pin(v) for k,v in raw.items()},'author_inputs':list(h['configuration']['inputs']),'author_outputs':h['expected_whole_outputs'],'reused_closed_parent_peer':h['configuration']['inputs']['parent_current_peer'],'native_invocations':0,'codec_invocations':0,'parent_reproductions':0}),encoding='utf-8')
    print(emit({'status':'COMPLETE_INPUTS_FROZEN','roles':len(raw),'physical_identities':len({pin(v)['blob'] for v in raw.values()}),'total_role_bytes':sum(pin(v)['bytes'] for v in raw.values())}))

if __name__=='__main__': main()
