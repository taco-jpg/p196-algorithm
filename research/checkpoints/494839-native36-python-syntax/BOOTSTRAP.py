import base64, hashlib, json, os, pathlib, subprocess, sys, urllib.request
assert os.environ["GITHUB_REPOSITORY"] == "taco-jpg/p196-algorithm"
assert os.environ["GITHUB_EVENT_NAME"] == "push"
assert os.environ["GITHUB_REF"] == "refs/heads/main"
assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
assert os.environ["GITHUB_RUN_NUMBER"] == "1"
checker_pin={"git_blob":"acf3e671a7eba1e591d1a571aa6bf213de9cd0e3","bytes":8533,"sha256":"c1373a076298b65350f90da5ea5c3369fe7ed39e847176f06b5485d00ce3545a"}
input_pin={"git_blob":"d5ea5b01c76e9b7f5004a36dfe98b7291d490b7e","bytes":3887,"sha256":"de3ae733da7bffcb484ca77b7f1fef3fa2a4487560809e7526cf72c58cdab389"}
root=pathlib.Path(os.environ["RUNNER_TEMP"])/"p196-native36-python-syntax"
root.mkdir(exist_ok=False)
docs=root/"documents"
docs.mkdir()
def fetch(pin):
    req=urllib.request.Request(
        "https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"+pin["git_blob"],
        headers={"Authorization":"Bearer "+os.environ["GITHUB_TOKEN"],
                 "Accept":"application/vnd.github+json","User-Agent":"p196-root494839-syntax-only"})
    with urllib.request.urlopen(req,timeout=60) as response:
        encoded=response.read(2097153)
    assert len(encoded)<=2097152
    doc=json.loads(encoded)
    assert doc["sha"]==pin["git_blob"] and doc["encoding"]=="base64"
    raw=base64.b64decode("".join(doc["content"].split()),validate=True)
    actual={"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            "bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}
    assert actual==pin
    return raw
(root/"SyntaxOnly.py").write_bytes(fetch(checker_pin))
(root/"INPUT.json").write_bytes(fetch(input_pin))
spec=json.loads((root/"INPUT.json").read_bytes())
for pin in spec["documents"].values():
    (docs/pin["git_blob"]).write_bytes(fetch(pin))
p=subprocess.run([sys.executable,str(root/"SyntaxOnly.py"),str(root/"INPUT.json"),str(docs),str(root/"RESULT.json")],
                 capture_output=True,text=True,timeout=60)
print(p.stdout,end="")
print(p.stderr,end="",file=sys.stderr)
result=json.loads((root/"RESULT.json").read_bytes())
envelope={"schema":"P196_ROOT_NATIVE36_SYNTAX_ORIGINAL_ENVELOPE_V1",
          "origin":{"run_id":int(os.environ["GITHUB_RUN_ID"]),"head":os.environ["GITHUB_SHA"],"attempt":1,"run_number":1},
          "checker":checker_pin,"input":input_pin,"exit_code":p.returncode,"result":result}
print("P196_NATIVE36_PYTHON_SYNTAX_RESULT "+json.dumps(envelope,separators=(",",":")),flush=True)
assert p.returncode==0 and result["findings"]==[]
