#!/usr/bin/env python3
"""Preserve existing Std58 output bytes; never invoke a compiler."""
import base64, hashlib, json, os, pathlib, re, time, zlib
ROOT = pathlib.Path("/workspace/scratch/494839441414/runtime_std58_control_20261226")
RUN = ROOT / "local-native-01"
OUT = ROOT / "custody-local-01"
EXPECTED_RESULT = {"git_blob":"ab7bff7b7d968c6e54bbb95c45f82c918265b840","bytes":132404,"sha256":"32e79b4e3cdc5cf04d0b51dff516533d7a0e002ee296873b0a4e44ae134c0646"}
def pin(b):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def match(a,b):
    return all(a[k]==b[k] for k in ("git_blob","bytes","sha256"))
def dump(x):
    return (json.dumps(x,indent=2,sort_keys=True,ensure_ascii=True)+"\n").encode()
def write_exact(path,b):
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():
        if path.read_bytes()!=b: raise RuntimeError("conflicting capture: "+str(path))
    else:
        with path.open("xb") as f: f.write(b); f.flush(); os.fsync(f.fileno())
    if path.read_bytes()!=b: raise RuntimeError("capture readback: "+str(path))
    return pin(b)
started=time.monotonic()
result_bytes=(RUN/"RESULT.json").read_bytes()
if not match(pin(result_bytes),EXPECTED_RESULT): raise RuntimeError("original RESULT mismatch")
result=json.loads(result_bytes)
if result["status"]!="LOCAL_QUALIFIED_STD58_PASS" or len(result["subjects"])!=58 or result["local_source_invocations"]!=58 or result["completed_process_records"]!=58 or result["started_without_final_process_record"]: raise RuntimeError("not complete original58")
if result["official_hosted_acceptance"] or result["canonical_acceptance"] or result["old_source_compiles"] or result["old_proof_replays"]: raise RuntimeError("qualification/count mismatch")
index_bytes=(RUN/"OUTPUT_INDEX.json").read_bytes()
index=json.loads(index_bytes)
if len(index["files"])!=537: raise RuntimeError("unexpected original file count")
texts=[]
raw_paths={}
for row in index["files"]:
    rel=row["path"]; path=RUN/rel
    if not path.resolve().is_relative_to(RUN.resolve()) or not path.is_file(): raise RuntimeError("unconfined original path")
    b=path.read_bytes()
    if not match(pin(b),row): raise RuntimeError("original indexed bytes changed: "+rel)
    if rel.endswith(".olean") or rel.endswith(".olean.bin"): raw_paths[rel]=row
    else: texts.append({"path":rel,"pin":pin(b),"raw":b.decode("utf-8")})
if len(raw_paths)!=116 or len(texts)!=421: raise RuntimeError("original representation counts")
records=[]
for subject in result["subjects"]:
    module=subject["module"]
    if subject["status"]!="LOCAL_COMPILE_AND_PRINTED_AXIOMS_PASS" or subject["execution"]["returncode"]!=0: raise RuntimeError("subject not passed")
    base=RUN/"subjects"/module
    env_bytes=(base/"ORIGINAL_OBJECT.json").read_bytes(); env=json.loads(env_bytes)
    if env["module"]!=module or not match(env["original_object"],subject["object"]) or not match(env["source"],subject["source"]): raise RuntimeError("envelope metadata mismatch")
    gz=base64.b64decode(env["data"],validate=True)
    if len(gz)!=env["compressed_bytes"] or hashlib.sha256(gz).hexdigest()!=env["compressed_sha256"]: raise RuntimeError("compressed original mismatch")
    raw_size=subject["object"]["bytes"]
    if not 0<raw_size<=67108864 or len(gz)>67108864: raise RuntimeError("object bound")
    decoder=zlib.decompressobj(31); raw=decoder.decompress(gz,raw_size+1)
    if len(raw)!=raw_size or not decoder.eof or decoder.unused_data or decoder.unconsumed_tail or not match(pin(raw),subject["object"]): raise RuntimeError("bounded raw mismatch")
    for path in [base/"ORIGINAL.olean.bin",RUN/"work/new-lib"/(module.replace(".","/")+".olean")]:
        if path.read_bytes()!=raw: raise RuntimeError("original raw copy differs")
    stdout=(base/"STDOUT.txt").read_bytes(); stderr=(base/"STDERR.txt").read_bytes()
    if not match(pin(stdout),subject["execution"]["stdout"]) or not match(pin(stderr),subject["execution"]["stderr"]): raise RuntimeError("original stream mismatch")
    parsed=[]
    def record(m):
        parsed.append({"declaration":m.group(1),"axioms":[] if m.group(3) is None else [x.strip() for x in m.group(3).split(",") if x.strip()]})
        return ""
    remainder=re.sub(r"'([^']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[([\s\S]*?)\])",record,stdout.decode())
    if remainder.strip() or parsed!=subject["axioms"]: raise RuntimeError("complete original axiom stream")
    if any(a not in ("propext","Classical.choice","Quot.sound") for x in parsed for a in x["axioms"]): raise RuntimeError("unpermitted axiom")
    transport_path="transport/"+module+".olean.gz"; transport=write_exact(OUT/transport_path,gz)
    records.append({"module":module,"source":subject["source"],"object":subject["object"],"original_execution":subject["execution"],"axioms":subject["axioms"],"envelope":{"path":"subjects/"+module+"/ORIGINAL_OBJECT.json",**pin(env_bytes)},"transport":{"path":transport_path,**transport},"local_raw_path":str(base/"ORIGINAL.olean.bin"),"local_import_path":str(RUN/"work/new-lib"/(module.replace(".","/")+".olean")),"qualification":result["qualification"],"canonical_acceptance":False,"official_hosted_acceptance":False})
if sum(len(r["axioms"]) for r in records)!=59: raise RuntimeError("axiom count")
extra=[]
for rel in ["LOCAL_OUTER_PROCESS.json","LOCAL_OUTER_STDOUT.txt","LOCAL_OUTER_STDERR.txt","LOCAL_INVOCATION_LATCH.json","LOCAL_OUTER_RESERVATION.json","LOCAL_OUTER_STARTED.json","LOCAL_INPUTS.active.json","LOCAL_ACTIVATION.json","local_driver.py"]:
    b=(ROOT/rel).read_bytes(); extra.append({"path":rel,"pin":pin(b),"raw":b.decode("utf-8")})
bundle={"schema":"p196-std58-complete-original-text-records-v1","original_output_index":pin(index_bytes),"indexed_text_count":421,"records":texts,"outer_original_records":extra,"qualification":result["qualification"],"canonical_acceptance":False,"official_hosted_acceptance":False}
bundle_pin=write_exact(OUT/"ORIGINAL_TEXT_RECORDS.json",dump(bundle))
objects_pin=write_exact(OUT/"ORIGINAL_OBJECTS.json",dump({"schema":"p196-std58-complete-original-object-custody-v1","original_result":pin(result_bytes),"records":records,"raw_bytes":sum(r["object"]["bytes"] for r in records),"gzip_bytes":sum(r["transport"]["bytes"] for r in records),"qualified_prints":59,"canonical_acceptance":False,"official_hosted_acceptance":False}))
write_exact(OUT/"RESULT.json",result_bytes); write_exact(OUT/"OUTPUT_INDEX.json",index_bytes)
receipt={"schema":"p196-std58-existing-original-output-capture-v1","status":"ALL_58_ORIGINAL_OBJECTS_AND_537_INDEXED_FILES_EXACT","original_result":pin(result_bytes),"original_output_index":pin(index_bytes),"complete_original_text_records":bundle_pin,"complete_original_objects":objects_pin,"indexed_files":537,"indexed_text_files":421,"indexed_raw_paths":116,"original_objects":58,"raw_bytes":sum(r["object"]["bytes"] for r in records),"gzip_bytes":sum(r["transport"]["bytes"] for r in records),"printed_axioms":59,"complete_original_outer_records":len(extra),"compiler_invocations_during_capture":0,"original_actions_requests":0,"old_proof_replays":0,"bounded_gzip_raw_checks":58,"elapsed_seconds":time.monotonic()-started,"qualification":result["qualification"],"canonical_acceptance":False,"official_hosted_acceptance":False}
receipt_pin=write_exact(OUT/"CAPTURE.json",dump(receipt))
print(json.dumps({"capture":receipt_pin,"text_bundle":bundle_pin,"objects":objects_pin,"raw_bytes":receipt["raw_bytes"],"gzip_bytes":receipt["gzip_bytes"],"root":str(OUT)}))
