import pathlib,json,hashlib,zlib,base64,sys
root=pathlib.Path(sys.argv[1]);result=json.loads((root/"RESULT.json").read_text());rr=(root/"RESULT.json").read_bytes()
rp=hashlib.sha1(b"blob "+str(len(rr)).encode()+b"\0"+rr).hexdigest()
items=[]
for kind,pin in result["outputs"].items():
    p=pathlib.Path(pin["path"]);sh=hashlib.sha256();co=zlib.compressobj(9);z=[]
    with p.open("rb") as f:
        while True:
            b=f.read(1024*1024)
            if not b:break
            sh.update(b);z.append(co.compress(b))
    z.append(co.flush());assert sh.hexdigest()==pin["sha256"]
    items.append({"kind":kind,"path":str(p.relative_to(root)),"bytes":pin["bytes"],"sha256":pin["sha256"],"git_blob_computed":pin["git_blob"],"encoding":"base64-zlib","data":base64.b64encode(b"".join(z)).decode()})
raw=json.dumps({"schema":"direct386-native-exact-object-transfer-v1","module":result["module"],"source":result["selected"]["source"],"audit":result["selected"]["audit"],"result_git_blob":rp,"objects":items},separators=(",",":"))+"\n"
p=root/"OBJECTS.base64-zlib.json"
with p.open("x") as f:f.write(raw)
b=raw.encode();n=48000;parts=[]
for i in range(0,len(raw),n):
    s=raw[i:i+n];q=root/f"OBJECTS.part-{i//n:02d}.txt"
    with q.open("x") as f:f.write(s)
    x=s.encode();parts.append({"index":i//n,"path":str(q),"bytes":len(x),"sha256":hashlib.sha256(x).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(x)).encode()+b"\0"+x).hexdigest()})
print(json.dumps({"path":str(p),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"computed_git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"whole_blob_created":False,"parts":parts}))
