#!/usr/bin/env python3
"""Restore exact accepted carrier and raw original R91 files; execute no proofs."""
import argparse,hashlib,json,pathlib,re,subprocess

def need(ok,message):
    if not ok:raise ValueError(message)
def safe(name):
    need(isinstance(name,str) and bool(name) and "\x00" not in name,"Empty or NUL path")
    p=pathlib.PurePosixPath(name)
    need(not p.is_absolute() and ".." not in p.parts and "\\" not in name and str(p)==name,"Unsafe path")
    return name
def check(data,pin):
    need(type(pin["bytes"]) is int and len(data)==pin["bytes"] and len(data)<=256*1024**2,"Byte-length mismatch")
    need(hashlib.sha256(data).hexdigest()==pin["sha256"],"SHA256 mismatch")
def write_new(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as f:f.write(data)

p=argparse.ArgumentParser()
p.add_argument("--packet",required=True)
p.add_argument("--output",required=True)
a=p.parse_args()
packet=pathlib.Path(a.packet).resolve()
output=pathlib.Path(a.output).resolve()
output.mkdir(parents=True,exist_ok=True)
root=pathlib.Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],text=True).strip())
inputs=json.loads((packet/"inputs.json").read_text())
need(set(inputs["carriers"])=={"r93"},"Exact original carrier scope required")

def git_bytes(commit,path):
    need(re.fullmatch(r"[0-9a-f]{40}",commit) is not None,"Immutable commit required")
    path=safe(path)
    probe=subprocess.run(["git","cat-file","-e",commit+":"+path],cwd=root,capture_output=True)
    if probe.returncode:
        subprocess.run(["git","fetch","--no-tags","--depth=1","origin",commit],cwd=root,check=True,timeout=180)
    return subprocess.check_output(["git","show",commit+":"+path],cwd=root)

receipt={"schema":"r93-exact-carrier-restoration-v1","restored":[],"raw_original_files":[],
         "native_proof_runs":0,"accepted_dependency_builds":0,"accepted_dependency_replays":0}
carrier_commit="957028ac1713106d6300bcc89da95cad467df59d"
carrier_path="research/checkpoints/serotine93-ten-eight-ten-ancestry/evidence/run-51667098495-1/actual-evidence.tar.gz"
pin=inputs["carriers"]["r93"]
data=git_bytes(carrier_commit,carrier_path);check(data,pin)
write_new(output/safe(pin["path"]),data)
receipt["restored"].append({"carrier":"r93","original_commit":carrier_commit,"original_path":carrier_path,**pin})
support_commit="d73dd02ccedee7929d450b3683e6ece5d17a0a2b"
support_root="reports/research/Serotine91OuterOneSupport/51667802971_1/"
raw_files=json.loads(r'''[{"path":"modules/00-OuterOneSupportScalar/ImportedAudit.lean","bytes":855,"sha256":"3cbcfd38e589d6d295ff10a5803684b7f8e7f2c84fc3721f2f557640af1eb50a"},{"path":"modules/00-OuterOneSupportScalar/evidence/audit.json","bytes":1149,"sha256":"b3ce8dddea412d868946aa1a34b22218d92166d7f0884eb9176ff1609aa616ee"},{"path":"modules/00-OuterOneSupportScalar/evidence/audit.log","bytes":288,"sha256":"c6ce8e0d215e2fe8ab3413918cbd1240b7b2fd676428d92eccebcf33b77f5f92"},{"path":"modules/00-OuterOneSupportScalar/evidence/compile.json","bytes":1174,"sha256":"ca5ec4a82270e99520905d34d43c069afe2bf4e1ca8e9b2c07126f0fc9ad8db2"},{"path":"modules/00-OuterOneSupportScalar/evidence/compile.log","bytes":288,"sha256":"4732578125cde521c4be71c4ffbc7dd69ba4c35a32cf86769cefa3e1f6075084"},{"path":"modules/00-OuterOneSupportScalar/evidence/replay.json","bytes":1091,"sha256":"0ecffea438fb9c9b46e0611aa0fdbb33c1ae72a44a9d407bd38ca3475f174cea"},{"path":"modules/00-OuterOneSupportScalar/evidence/replay.log","bytes":56,"sha256":"57174778f471555d821f3cc9d90af3196c739f40694f63ed0f600bd59f19a60c"},{"path":"modules/00-OuterOneSupportScalar/result.json","bytes":8218,"sha256":"b6dc4eada57be5e375d9e6136e891f6c839fe3739e79e7bb7ffdc206c90a94b4"},{"path":"modules/01-OuterOneSupportWitness/ImportedAudit.lean","bytes":2195,"sha256":"ae12846818b8fa2abf87d3710dcea701b407e5ffb9db56e4d6e86c1a5dc303d1"},{"path":"modules/01-OuterOneSupportWitness/evidence/audit.json","bytes":1150,"sha256":"914113ed764650c9a58e59ac0b3143bf12da03671675aff0a805717802219a7b"},{"path":"modules/01-OuterOneSupportWitness/evidence/audit.log","bytes":512,"sha256":"fa8c28f86bf4fb3332bc249054fa49d3aca2062992e1284adac24be1adb379a9"},{"path":"modules/01-OuterOneSupportWitness/evidence/compile.json","bytes":1170,"sha256":"11e4507ce4a13752a78d02c86b3c27d5602d769206ec6078704d506c38659ea8"},{"path":"modules/01-OuterOneSupportWitness/evidence/compile.log","bytes":512,"sha256":"fa8c28f86bf4fb3332bc249054fa49d3aca2062992e1284adac24be1adb379a9"},{"path":"modules/01-OuterOneSupportWitness/evidence/replay.json","bytes":1092,"sha256":"96e368f6eb86b32c341295dc7e063268313939de2f5ac90ef24a280afea149ee"},{"path":"modules/01-OuterOneSupportWitness/evidence/replay.log","bytes":57,"sha256":"b38fbd9f79f8bd9538db1475de05762e5d12275c5e474b1d3620316031b5cabf"},{"path":"modules/01-OuterOneSupportWitness/result.json","bytes":8218,"sha256":"af00baf31b801c77d44cc288c4cf6c799458e909c734b3c349465c84afb05d8f"},{"path":"modules/02-OuterOneSupport/ImportedAudit.lean","bytes":2779,"sha256":"62909f441d92d23d90c996d7893aaa8f1c5f4643a69cdb562f3bb79559914034"},{"path":"modules/02-OuterOneSupport/evidence/audit.json","bytes":1142,"sha256":"89b66c3fe74eb6a3237062cd0ef75d813b2f24f3aace3d484141d7c12eeddf7c"},{"path":"modules/02-OuterOneSupport/evidence/audit.log","bytes":753,"sha256":"cee759e92c2097b5d0e6103bf3d4153b137adfca678566050d1336ccb268c524"},{"path":"modules/02-OuterOneSupport/evidence/compile.json","bytes":1163,"sha256":"900935e354d710c37d2bd50f96f8468b5c6cb371bc9a04b178623fe6a04a3f54"},{"path":"modules/02-OuterOneSupport/evidence/compile.log","bytes":753,"sha256":"76ad4f2db8584a13185a99b33dc6eb7e887499ee5e1ea93665d303c50348cf37"},{"path":"modules/02-OuterOneSupport/evidence/replay.json","bytes":1085,"sha256":"b7c3aa53820dd65830304c63fbd52a325b78c672501bb71708223baac02679c3"},{"path":"modules/02-OuterOneSupport/evidence/replay.log","bytes":50,"sha256":"a7afce8cf9ea34ddb54184ed3abdb2430aff80fbcb15628f769e6970f93a0690"},{"path":"modules/02-OuterOneSupport/result.json","bytes":9071,"sha256":"464866776de697757da581709db82d6b57b9cf2b3362976a692b58433f6e09a3"},{"path":"new-targets/P196/Direct196Nongrowth/OuterOneSupport.lean","bytes":6638,"sha256":"f335cfa1484f25fec2423bea2e6e7814a1928a885ad43a283dddbc9596ed2d78"},{"path":"new-targets/P196/Direct196Nongrowth/OuterOneSupport.olean","bytes":461304,"sha256":"8531ce0a65c054957643da735060fec6f2650e47c6e76e5f51b300591d806afa"},{"path":"new-targets/P196/Direct196Nongrowth/OuterOneSupportScalar.lean","bytes":2668,"sha256":"7f4a9f43714ce0559a52fadf97b80ae7f2726d43b4b5949abc3be4c64b70eb13"},{"path":"new-targets/P196/Direct196Nongrowth/OuterOneSupportScalar.olean","bytes":813912,"sha256":"d9296675753264a0611131356af9ecfe186be6b5a3c5203d09ad44d19575e29b"},{"path":"new-targets/P196/Direct196Nongrowth/OuterOneSupportWitness.lean","bytes":6565,"sha256":"9718b4f0fe8902ab627ce45c5b7c05d982ff0ecca1eac20be0de409a327d0310"},{"path":"new-targets/P196/Direct196Nongrowth/OuterOneSupportWitness.olean","bytes":785240,"sha256":"94210810d50d9c631c000cb4146e67d3a622f6b658011f1d01307300c6670db4"},{"path":"result.json","bytes":29545,"sha256":"b6240a27105cb69780c90da59f8053fdd499400d06f99b72ccc635cccd7351ad"},{"path":"runtime-receipt.json","bytes":1324,"sha256":"ccfc9b2ecd76dea8b67c473fda5ec4c62c484a050e9f63b2bcb4e1062da6ea0e"},{"path":"publication-manifest.json","bytes":30935,"sha256":"c97cd667bcf9bd739fe6f591879e19982a71a0ebedaf611aa48c8452bb4c2686"}]''')
need(len(raw_files)==33 and len({row["path"] for row in raw_files})==33,"Exact original support file scope required")
for row in raw_files:
    original_path=support_root+safe(row["path"])
    destination="imports/support-original/"+safe(row["path"])
    data=git_bytes(support_commit,original_path);check(data,row)
    write_new(packet/safe(destination),data)
    receipt["raw_original_files"].append({"original_commit":support_commit,"original_path":original_path,
                                         "packet_path":destination,"bytes":row["bytes"],"sha256":row["sha256"]})
write_new(output/"restoration.json",(json.dumps(receipt,indent=2,sort_keys=True)+"\n").encode())
print(json.dumps(receipt,sort_keys=True))
