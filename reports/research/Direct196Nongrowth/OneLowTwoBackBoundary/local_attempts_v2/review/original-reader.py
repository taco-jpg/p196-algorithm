import pathlib,json,hashlib,sys
root=pathlib.Path("/workspace/scratch/ab208c869d0b/research_cache/one_low_two_back_native")
out=pathlib.Path("/workspace/scratch/ab208c869d0b/research_cache/one_low_two_back_independent_review")
out.mkdir(parents=True,exist_ok=True)
def pin(path):
    size=path.stat().st_size; sha=hashlib.sha256(); git=hashlib.sha1(b"blob "+str(size).encode()+b"\0")
    with path.open("rb") as f:
        for block in iter(lambda:f.read(1024*1024),b""):sha.update(block);git.update(block)
    return {"bytes":size,"sha256":sha.hexdigest(),"git_blob":git.hexdigest()}
rows={}
for path in sorted(root.rglob("*")):
    if path.is_file():
        if path.is_symlink():raise ValueError("symlink")
        name=path.relative_to(root).as_posix();row=pin(path)
        if path.suffix not in {".olean",".trace"} and "/Foundations/" not in name:row["content"]=path.read_text()
        else:row["whole_local_body_hashed"]=True
        rows[name]=row
rt=pathlib.Path("/workspace/scratch/ab208c869d0b/runtime_recovery/runtime36")
tools={name:{"path":str(rt/rel),**pin(rt/rel)} for name,rel in [("compiler","lean4/bin/lean"),("checker","checker/.lake/build/bin/lean4checker")]}
result={"schema":"p196-one-low-two-back-independent-original-input-v1","root":str(root),"files":rows,"runtime":tools,"native_processes_by_reader":0,"provider_original_requests":0,"old_binaries":"Only existing local copied Foundation files hashed; no provider acquisition or execution"}
raw=(json.dumps(result,indent=2,ensure_ascii=False)+"\n").encode();dest=out/"ORIGINAL_INPUTS.json";dest.write_bytes(raw)
print(json.dumps({"files":len(rows),"input":pin(dest),"result":rows["attempt2/RESULT.json"]["content"],"activation":rows["attempt2/ACTIVATION.json"]["content"],"runtime":tools}))
