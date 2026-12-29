import pathlib,json,hashlib,os,sys
r=pathlib.Path(sys.argv[1]);d=json.loads((r/'INPUT.json').read_text())
def pin(p):
 n=p.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(('blob '+str(n)+'\0').encode())
 with p.open('rb') as f:
  for x in iter(lambda:f.read(1048576),b''):h.update(x);g.update(x)
 return dict(path=str(p),bytes=n,sha256=h.hexdigest(),git_blob=g.hexdigest())
out=[]
for row in d['rows']:
 rel=row['module'].replace('.','/');item=dict(module=row['module'],imports=row['imports'])
 for key,ext,base,subdir in [('source','.lean','source_root','sources'),('object','.olean','object_root','objects')]:
  src=pathlib.Path(d[base])/(rel+ext);v=pin(src)
  assert v['bytes']==row[key]['bytes'] and v['sha256']==row[key]['sha256'], (row['module'],key)
  dst=r/subdir/(rel+ext);dst.parent.mkdir(parents=True,exist_ok=True);os.link(src,dst)
  assert os.stat(src).st_ino==os.stat(dst).st_ino and os.stat(src).st_dev==os.stat(dst).st_dev
  item[key]={**v,'path':str(dst),'origin_path':str(src),'same_inode':True}
 out.append(item)
a=dict(schema='direct386-existing-outer-cone-materialization-result-v1',status='THIRTEEN_EXACT_ACCEPTED_PAIRS_HARDLINKED',input=pin(r/'INPUT.json'),code=pin(r/'MATERIALIZE.py'),authority=d['authority'],pairs=out,native_calls=0,source_changes=0,provider_rebuilds=0,charges=0)
with (r/'RESULT.json').open('x') as f:json.dump(a,f,indent=2);f.write('\n')
print(json.dumps({'status':a['status'],'result':pin(r/'RESULT.json'),'pairs':len(out),'native_calls':0}))
