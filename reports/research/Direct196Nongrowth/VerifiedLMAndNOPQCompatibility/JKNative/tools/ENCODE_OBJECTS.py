import base64,hashlib,json,pathlib,sys
root=pathlib.Path(sys.argv[1]).resolve();selected=pathlib.Path(sys.argv[2]).resolve()
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def write(p,raw):
 p.parent.mkdir(parents=True,exist_ok=True);b=raw.encode()
 if p.exists():assert p.read_bytes()==b,str(p)
 else:p.write_bytes(b)
 return pin(b)
states=[('SELECTED',selected)]
if root!=selected:states.insert(0,('R0_FAILED',root))
objects=[];results=[];out=root/'encoded'
for tag,d in states:
 raw=(d/'RESULT.json').read_bytes();r=json.loads(raw)
 assert r['status']==('THREEPASS_EXACT_SELECTED_TARGET' if tag=='SELECTED' else 'FAILED_COMPILE')
 results.append({'tag':tag,'local_file':str(d/'RESULT.json'),'pin':pin(raw),'status':r['status']})
 for kind,p in r['outputs'].items():
  b=pathlib.Path(p['path']).read_bytes();whole=pin(b)
  assert all(whole[k]==p[k] for k in whole)
  n=(len(b)+131071)//131072;parts=[]
  for i in range(n):
   piece=b[i*131072:(i+1)*131072]
   x={'schema':'p196-387-native-history-object-part-v1','producer':387,'target_module':r['module'],'attempt':tag,'native_status':r['status'],'object_kind':kind,'object_pin':whole,'part_index':i,'part_count':n,'raw_offset':i*131072,'raw_part_pin':pin(piece),'encoding':'base64','data':base64.b64encode(piece).decode()}
   text=json.dumps(x,separators=(',',':'),ensure_ascii=False)+'\n';assert len(text.encode())<=196608
   name=f'{tag}-{kind}-{i:03d}.json'
   parts.append({'path':name,**write(out/name,text),'part_index':i,'raw_offset':i*131072,'raw_bytes':len(piece)})
  objects.append({'attempt':tag,'native_status':r['status'],'kind':kind,'original_local_path':p['path'],'object_pin':whole,'parts':parts,'raw_binary_blob_created':False})
m={'schema':'p196-387-native-history-object-manifest-v1','producer':387,'selected_root':str(selected),'results':results,'encoding':'base64-json-parts','maximum_part_bytes':196608,'raw_chunk_bytes':131072,'objects':objects,'part_count':sum(len(x['parts']) for x in objects),'native_executions':0,'qualification':'Raw binary Git IDs are computed identities. Only listed encoded JSON parts are created remotely; failed-attempt objects remain labelled FAILED.'}
mp=write(out/'MANIFEST.json',json.dumps(m,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'manifest':mp,'objects':len(objects),'parts':m['part_count'],'largest_part':max(p['bytes'] for o in objects for p in o['parts'])}))
