import base64,hashlib,pathlib
base=pathlib.Path("/workspace/scratch/p196-388-NOPQ-compatibility-native-v111")
inp=base/"growing-B/preparation/NATIVE_INPUT.json"
runner=(base/"table/RUN.py").read_bytes()
assert hashlib.sha256(runner).hexdigest()=="49dd6e41329fcd5fc0e68157f98b597f0275ad8f17c9443b473ea55c50095314"
ns={}
exec(compile((base/"history/NATIVE_MATERIALIZER.py").read_text(),str(base/"history/NATIVE_MATERIALIZER.py"),"exec"),ns)
ns["materialize"](base64.b64encode(inp.read_bytes()).decode(),base64.b64encode(runner).decode())
