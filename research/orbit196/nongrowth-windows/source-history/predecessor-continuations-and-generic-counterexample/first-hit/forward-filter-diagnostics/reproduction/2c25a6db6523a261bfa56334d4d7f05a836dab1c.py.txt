from pathlib import Path
import hashlib,json
B=Path(__file__).parent
c=json.loads((B/"configuration.json").read_text())
def pin(b):return dict(blob=hashlib.sha1(b"blob "+str(len(b)).encode()+bytes([0])+b).hexdigest(),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
def write(p,b):p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b);p.chmod(0o444)
root=Path(c["native"]);assert not root.exists()
source=Path(c["source_path"]).read_bytes();out=[]
for old in c["accepted_rows"]:
 n=old["module"];entry={"module":n,"imports":old["imports"]}
 for kind,folder,suffix in [("source","sources",".lean"),("object","lib",".olean")]:
  p=Path(c["backing"])/folder/(n.replace(".","/")+suffix);a=p.stat();b=p.read_bytes();z=p.stat()
  assert (a.st_size,a.st_mtime_ns,a.st_ino)==(z.st_size,z.st_mtime_ns,z.st_ino)
  assert pin(b)==old[kind],n
  dest=root/folder/(n.replace(".","/")+suffix);write(dest,b);entry[kind]=old[kind];entry[kind+"_path"]=str(dest)
 out.append(entry)
write(root/"sources"/(c["module"].replace(".","/")+".lean"),source)
(root/"lib"/"P196").mkdir(parents=True,exist_ok=True)
closure=dict(schema="p196.root.forward-diagnostic.exact-closure.v1",rows=out,compiler=c["compiler"],checker=c["checker"],limits=c["limits"],direct_import=c["direct_import"],native_invocations=0,object_codecs=0)
write(root/"reports/import-closure.json",(json.dumps(closure,indent=2)+"\n").encode())
write(root/"reports/current-endpoints.json",(json.dumps(c["endpoints"],indent=2)+"\n").encode())
driver=Path(c["driver_template"]).read_bytes();assert pin(driver)==c["driver_template_pin"]
driver=driver.decode().replace("P196.GenericLowGrowthFourthCounterexample",c["module"]).replace("p196.orbit.generic-fourth-counterexample","p196.root.forward-set-diagnostic")
write(root/"driver.py",driver.encode())
receipt=dict(status="EXACT_FRESH_INPUTS_PREPARED",source=pin(source),parents=len(out),closure=pin((root/"reports/import-closure.json").read_bytes()),driver=pin(driver.encode()),native_invocations=0,object_codecs=0)
(B/"preparation.json").write_text(json.dumps(receipt,indent=2)+"\n");print(json.dumps(receipt))

