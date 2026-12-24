from pathlib import Path
import hashlib,json,shutil,sys,zipfile
P=Path(__file__).resolve().parent
archive=Path(sys.argv[1]).resolve()
assert hashlib.sha256(archive.read_bytes()).hexdigest()=="f4d92dd9ed906bb01b78034dbcce610d0cbd3cb67893d6aba0cc5db97c499777"
if archive!=(P/"input.zip").resolve():shutil.copyfile(archive,P/"input.zip")
prefix="research/checkpoints/4363-w20-t240/"
wanted={"cdcl-model.json":"cdcl-model.json","sat-mapping.json":"sat-mapping.json",
"encoding-receipt.json":"encoding-receipt.json","cdcl_encoding.py":"reference_cdcl_encoding.py"}
with zipfile.ZipFile(archive) as z:
 manifest=json.loads(z.read(prefix+"CDCL_INPUT_MANIFEST.json"))
 for src,dst in wanted.items():
  b=z.read(prefix+src)
  assert hashlib.sha256(b).hexdigest()==manifest["files"][src]
  target=P/dst
  if target.exists():assert target.read_bytes()==b
  else:target.write_bytes(b)
print("Exact archived inputs recovered. No query builder or solver invoked.")
