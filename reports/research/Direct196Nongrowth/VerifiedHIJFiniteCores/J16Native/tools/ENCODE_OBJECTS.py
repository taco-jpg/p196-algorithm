import base64,hashlib,json,pathlib,sys
root=pathlib.Path(sys.argv[1]).resolve()
def pin_bytes(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def exact_file(path,raw):
 b=raw.encode()
 path.parent.mkdir(parents=True,exist_ok=True)
 if path.exists():assert path.read_bytes()==b,str(path)
 else:path.write_bytes(b)
 return pin_bytes(b)
result=json.loads((root/'RESULT.json').read_text())
assert result['status']=='THREEPASS_EXACT_SELECTED_TARGET'
out=root/'encoded';out.mkdir(exist_ok=True)
objects=[]
for kind,p in result['outputs'].items():
 path=pathlib.Path(p['path']);b=path.read_bytes();whole=pin_bytes(b)
 assert all(whole[k]==p[k] for k in whole)
 n=(len(b)+131071)//131072;parts=[]
 for i in range(n):
  piece=b[i*131072:(i+1)*131072]
  e={'schema':'p196-387-native-object-part-v1','producer':387,'target_module':result['module'],'object_kind':kind,'object_pin':whole,'part_index':i,'part_count':n,'raw_offset':i*131072,'raw_part_pin':pin_bytes(piece),'encoding':'base64','data':base64.b64encode(piece).decode()}
  raw=json.dumps(e,separators=(',',':'),ensure_ascii=False)+'\n'
  assert len(raw.encode())<=196608
  name=f'SELECTED-{kind}-{i:03d}.json'
  parts.append({'path':name,**exact_file(out/name,raw),'part_index':i,'raw_offset':i*131072,'raw_bytes':len(piece)})
 objects.append({'kind':kind,'original_local_path':str(path),'object_pin':whole,'parts':parts,'raw_binary_blob_created':False,'status':'THREEPASS_SELECTED_OUTPUT'})
manifest={'schema':'p196-387-native-object-split-manifest-v1','producer':387,'module':result['module'],'result_pin':pin_bytes((root/'RESULT.json').read_bytes()),'encoding':'base64-json-parts','maximum_part_bytes':196608,'raw_chunk_bytes':131072,'object_count':len(objects),'part_count':sum(len(o['parts']) for o in objects),'objects':objects,'native_executions':0,'qualification':'Raw object Git IDs are computed identities. Exact binary bytes are carried by the listed JSON parts; no separate raw-binary create is claimed.'}
mp=exact_file(out/'MANIFEST.json',json.dumps(manifest,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'manifest':mp,'object_count':manifest['object_count'],'part_count':manifest['part_count'],'largest_part':max(p['bytes'] for o in objects for p in o['parts'])}))
