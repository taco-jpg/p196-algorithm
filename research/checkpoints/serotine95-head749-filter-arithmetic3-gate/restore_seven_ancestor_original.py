#!/usr/bin/env python3
"""Fixed original SevenAncestor full4 restoration; no proof execution."""
from pathlib import Path, PurePosixPath
import base64, hashlib, io, json, os, re, stat, subprocess, zipfile

ROOT=Path(__file__).resolve().parents[3]
HERE=Path(__file__).resolve().parent
CONTEXT=None
EVIDENCE=None
ALLOWED={"propext","Classical.choice","Quot.sound"}
FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]
CAP=8*1024**3
BUDGET=1200
SEVEN="P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness"
ADDITIONAL_MODULES=[SEVEN]
FIXED_CASE=json.loads(r"""{"expected":{"module":"P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness","run_id":51877532942,"run_attempt":1,"source_commit":"9c54690b47d359abe2f0bbe40aa0cccc3b4d9e7e","original_source_packet_commit":"b3eba4ef3a3939357b7df414a48cbca5b8cd2c6c","target_index":1,"source":{"bytes":29328,"sha256":"5f92ad33c1388d091b40fdd1e37797a60e6cb1f093523708f5abcb734295cd15","git_blob":"dcfc788fd9de0b547e2f1ec11be798f39e4124ea"},"audit":{"bytes":3989,"sha256":"8f83bed3dde3e9d2cd3b92569fc7e789eb4feaf6131b1a231436f325190a6b49","git_blob":"9e00fe3a8d542db67e4630a5847edcc2f0e7553c"},"imports":["P196.Foundations.LychrelDigitSums"],"source_imports":["P196.Foundations.LychrelDigitSums"],"endpoints":["P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness.residue_zero_ancestor_numeral_realizes_columns","P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness.seven_predecessor_nine_step_window","P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness.numeric_first_palindrome_at_seventeen","P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness.seven_predecessors_and_residues_do_not_exclude_forward_terminal"]},"object":{"bytes":1325736,"sha256":"abddd9ff421e8b36dbb9f9fe1f2971c8ee0ac8d2ed71b371eb85a0a281a9e676"},"descriptor_schema":"p196-r95-original-standalone-module-intake-v1","descriptor_status":"ORIGINAL_STANDALONE_MODULE_INTAKE_VERIFIED","original_cohort_status":"STANDALONE_ACCEPTED_ALL_TARGETS","original_artifact_metadata":{"artifact_id":17883099432,"bytes":8296168,"sha256":"59abfa0b943f42fcaf3bb835185bb084f33bbac4be370d9dc752847dfeddae78","run_id":51877532942,"job_id":160388932250,"source_commit":"9c54690b47d359abe2f0bbe40aa0cccc3b4d9e7e","raw_payload_status":"VERIFIED_ORIGINAL_BYTES"},"full_public_types":{"P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness.residue_zero_ancestor_numeral_realizes_columns":":\n    Canonical 3049191999135602001740806000 initialDigits 28 ∧\n      (∀ i : Fin 28, columnSum initialDigits 28 i.val = initialColumns i.val) ∧\n      3049191999135602001740806000 % 11 = 0 ∧ 3049191999135602001740806000 % 9 = 7","P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness.seven_predecessor_nine_step_window":":\n    Admissible 28 initialColumns ∧\n    (∀ k : Fin 7,\n      carry (iterPairs initialColumns 28 k.val).2 (iterPairs initialColumns 28 k.val).1 =\n        ([0, 0, 1, 0, 0, 1, 0] : List Nat).getD k.val 0) ∧\n    (iterPairs initialColumns 28 7).1 = 30 ∧\n    (∀ i : Fin 11,\n      (iterPairs initialColumns 28 7).2 i.val = ([7, 4, 9, 9, 9, 1, 9, 9, 9, 17, 9] : List Nat).getD i.val 0) ∧\n    carry (iterPairs initialColumns 28 7).2 ((iterPairs initialColumns 28 7).1 - 6) = 1 ∧\n    (∀ k : Fin 9,\n      carry (iterPairs initialColumns 28 (7 + k.val)).2\n        (iterPairs initialColumns 28 (7 + k.val)).1 =\n          ([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0) ∧\n    (∀ k : Fin 7,\n      (iterPairs initialColumns 28 (7 + k.val)).2 0 =\n        ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD k.val 0 ∧\n      (iterPairs initialColumns 28 (7 + k.val)).2 1 =\n        ([4, 8, 13, 7, 9, 9, 9] : List Nat).getD k.val 0) ∧\n    (iterPairs initialColumns 28 16).1 = 33 ∧\n    (∀ i, i < (iterPairs initialColumns 28 16).1 →\n      (iterPairs initialColumns 28 16).2 i ≤ 9)","P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness.numeric_first_palindrome_at_seventeen":":\n    Lychrel196.Palindrome (Lychrel196.orbit 3049191999135602001740806000 17) ∧\n      (∀ k : Fin 17, ¬ Lychrel196.Palindrome (Lychrel196.orbit 3049191999135602001740806000 k.val))","P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness.seven_predecessors_and_residues_do_not_exclude_forward_terminal":":\n    ¬ (∀ (n : Nat) (d f : Nat → Nat) (L : Nat), Canonical n d L →\n      (∀ i : Fin L, columnSum d L i.val = f i.val) →\n      n % 11 = 0 → n % 9 = 7 → Admissible L f →\n      (∀ k : Fin 7,\n        carry (iterPairs f L k.val).2 (iterPairs f L k.val).1 =\n          ([0, 0, 1, 0, 0, 1, 0] : List Nat).getD k.val 0) →\n      (∀ i : Fin 11,\n        (iterPairs f L 7).2 i.val = ([7, 4, 9, 9, 9, 1, 9, 9, 9, 17, 9] : List Nat).getD i.val 0) →\n      carry (iterPairs f L 7).2 ((iterPairs f L 7).1 - 6) = 1 →\n      (∀ k : Fin 9,\n        carry (iterPairs f L (7 + k.val)).2 (iterPairs f L (7 + k.val)).1 =\n          ([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0) →\n      (∀ k : Fin 7,\n        (iterPairs f L (7 + k.val)).2 0 =\n          ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD k.val 0 ∧\n        (iterPairs f L (7 + k.val)).2 1 =\n          ([4, 8, 13, 7, 9, 9, 9] : List Nat).getD k.val 0) →\n      ¬ (∀ i, i < (iterPairs f L 16).1 → (iterPairs f L 16).2 i ≤ 9))"},"observed_axioms":{"P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness.seven_predecessor_nine_step_window":["Quot.sound","propext"],"P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness.numeric_first_palindrome_at_seventeen":["Quot.sound","propext"],"P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness.seven_predecessors_and_residues_do_not_exclude_forward_terminal":["Quot.sound","propext"],"P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness.residue_zero_ancestor_numeral_realizes_columns":[]},"original_source_origins":{"source":{"commit":"57f92f54cea7b533ec6e1656e6be9165a8e10431","path":"research/checkpoints/serotine95-seven-ancestor-seventeen-residue-zero-witness/sources/SevenAncestorSeventeenResidueZeroWitness.lean.txt"},"audit":{"commit":"57f92f54cea7b533ec6e1656e6be9165a8e10431","path":"research/checkpoints/serotine95-seven-ancestor-seventeen-residue-zero-witness/sources/ImportedAudit.lean.txt"}},"original_receipt_digest_expectations":[{"member":"stages/01-compile.json","sha256":"9df436be20998377f4454fe27ef8052eb2d157e42abe88bee4f0bb3f7623dc81"},{"member":"stages/01-replay.json","sha256":"4c022d71eea90a024b3124ed3878c9bbfee09d6801d5d0e61b49aa87d6af6c79"},{"member":"stages/01-audit.json","sha256":"426da571c56bee366e0b123058f50cdd6426f65bedbb29e985004c0fcabf7137"}],"report_schema":"p196-seven-ancestor-original-byte-intake-review-v1","report_status":"ORIGINAL_BYTES_AND_THREE_NATIVE_RECEIPTS_VERIFIED"}""")
SEVEN_ORIGINAL_CONTEXT_MODULES=json.loads(r"""["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Agent1PeriodicEighteenReturn.RunAncestry","P196.Direct196Nongrowth.OuterOneSupportScalar","P196.Direct196Nongrowth.OuterOneSupportWitness","P196.Direct196Nongrowth.OuterOneSupport","P196.Actual196NongrowthAdjacency.OuterThreeBound"]""")
SEVEN_CHUNK_STORAGE_SCHEMA="p196-seven-ancestor-chunk-only-storage-v1"
SEVEN_CHUNK_ORIGINAL=json.loads(r"""{"run_id":51877532942,"run_attempt":1,"job_id":160388932250,"head_sha":"9c54690b47d359abe2f0bbe40aa0cccc3b4d9e7e","conclusion":"success","artifact_id":17883099432,"artifact_bytes":8296168,"artifact_sha256":"59abfa0b943f42fcaf3bb835185bb084f33bbac4be370d9dc752847dfeddae78","metadata_checkpoint":"f912fee6b1cb3c73148b957b9f1e69eb26a3f5e1"}""")
SEVEN_CHUNK_PROVENANCE=json.loads(r"""{"schema":"p196-fixed-seven-ancestor-first-chunk-acquisition-provenance-v1","fixed_artifact_id":17883099432,"prior_acquisitions_of_this_artifact":0,"authorized_current_acquisitions":1,"authorized_total_acquisitions":1,"method_reference":{"controller_commit":"1fc5392f1d6234b6337925632996b6601527838e","controller_path":"research/checkpoints/serotine95-fourth-producers4-gate/transport-bound385c-partial/archive_original.py","controller_sha256":"8a8fc44a9eafd8efdf30d9468ce9500bacc5db1238486e0b4a56f1b9dae2f33b","independent_case_review":"ce875faef87f987fbcc4297a994a4812c3ac52cb","completed_carrier":"413a9dd1136d30a6715560a3ec14f75df0809bd3","executed_control_bundle":"research/checkpoints/serotine95-fourth-producers4-gate/evidence/run-51857840855-1/original-byte-carrier/transport/CONTROL_BUNDLE.json","executed_controller_bytes_match_preparation":true},"reason":"First acquisition of the fixed seven-ancestor full4 evidence artifact. Preserve all original ZIP bytes as four consecutive chunks and all original members unchanged. Whole-ZIP Git identity is computed only; no whole-ZIP Git blob is stored. Selected accepted proof is never recompiled or replayed."}""")
SEVEN_CHUNK_CARRIER="research/checkpoints/serotine95-head749-filter-arithmetic3-gate/evidence/run-51877532942-1/original-byte-carrier"
SEVEN_CHUNK_CONTROL_PATHS=json.loads(r"""["research/checkpoints/serotine95-head749-filter-arithmetic3-gate/transport-seven-ancestor-original/REQUEST.json","research/checkpoints/serotine95-head749-filter-arithmetic3-gate/transport-seven-ancestor-original/archive_original.py","research/checkpoints/serotine95-head749-filter-arithmetic3-gate/transport-seven-ancestor-original/expected_head_hook.py","research/checkpoints/serotine95-head749-filter-arithmetic3-gate/transport-seven-ancestor-original/research-serotine95-seven-ancestor-original-archive.yml.txt"]""")
SEVEN_CHUNK_PRODUCER_SHA256="4a3b3c2640c6f60ae04d9fa56ff3658f9ec0c7bd46d820abedb133c755a446ee"
SEVEN_CHUNK_RAW_CACHE={}
ORIGINAL_STANDALONE_CACHE={}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def digest(path):
    h=hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda:stream.read(1024*1024),b""): h.update(block)
    return h.hexdigest()

def git(*args):
    return subprocess.check_output(["git","-C",str(ROOT),*args])

def is_hex(value,length):
    return isinstance(value,str) and re.fullmatch("[0-9a-f]{"+str(length)+"}",value) is not None

def relative(value):
    assert isinstance(value,str) and value
    path=PurePosixPath(value)
    assert not path.is_absolute() and ".." not in path.parts and "\\" not in value
    return Path(*path.parts)

def put(path,data):
    path=Path(path)
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():
        assert path.read_bytes()==data, "refusing to replace prior evidence: "+str(path)
    else:
        path.write_bytes(data)

def record(name,value):
    put(EVIDENCE/relative(name),(json.dumps(value,indent=2,sort_keys=True)+"\n").encode())

def check(path,pin,size=None):
    path=Path(path)
    assert path.is_file() and not path.is_symlink()
    if size is not None: assert path.stat().st_size==size,str(path)
    assert digest(path)==pin,str(path)

def module_path(module,suffix):
    assert re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*",module)
    return Path(*module.split(".")).with_suffix(suffix)

def contains_node(value,wanted):
    if value==wanted: return True
    if isinstance(value,dict): return any(contains_node(v,wanted) for v in value.values())
    if isinstance(value,list): return any(contains_node(v,wanted) for v in value)
    return False

def observed_axioms(raw):
    result={}
    for name,values in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",raw):
        assert name not in result, "duplicate endpoint axiom output"
        result[name]=sorted(v.strip() for v in values.split(",") if v.strip())
    for name in re.findall(r"'([^']+)' does not depend on any axioms",raw):
        assert name not in result, "duplicate endpoint axiom output"
        result[name]=[]
    assert all(set(v)<=ALLOWED for v in result.values()), "unapproved axiom"
    return result

def fetch_commit(commit):
    assert is_hex(commit,40)
    exists=subprocess.run(["git","-C",str(ROOT),"cat-file","-e",commit+"^{commit}"],
        stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0
    if not exists:
        subprocess.run(["git","-C",str(ROOT),"fetch","--no-tags","--depth=1","origin",commit],check=True)

def bound_origin(binding):
    assert isinstance(binding,dict)
    assert is_hex(binding["commit"],40) and is_hex(binding["git_blob"],40)
    assert is_hex(binding["sha256"],64) and type(binding["bytes"]) is int
    path=HERE/relative(binding["local_file"])
    check(path,binding["sha256"],binding["bytes"])
    fetch_commit(binding["commit"])
    origin=binding["commit"]+":"+str(relative(binding["path"]))
    assert git("rev-parse",origin).decode().strip()==binding["git_blob"]
    data=git("show",origin)
    assert data==path.read_bytes()
    return data

def checked_member(bodies,pin):
    assert isinstance(pin,dict)
    name=str(relative(pin["member"]))
    assert name==pin["member"] and name in bodies
    assert type(pin["bytes"]) is int and is_hex(pin["sha256"],64)
    data=bodies[name]
    assert len(data)==pin["bytes"] and sha(data)==pin["sha256"],name
    return data

def seven_ancestor_chunk_zip(spec):
    expected=spec["expected"];binding=spec["archive"]
    assert expected["module"]==SEVEN
    assert expected["run_id"]==51877532942 and expected["run_attempt"]==1
    assert expected["source_commit"]==SEVEN_CHUNK_ORIGINAL["head_sha"]
    assert binding["storage_schema"]==SEVEN_CHUNK_STORAGE_SCHEMA
    assert binding["format"]=="zip"
    assert type(binding["bytes"]) is int and binding["bytes"]==8296168
    assert binding["sha256"]==SEVEN_CHUNK_ORIGINAL["artifact_sha256"]
    assert is_hex(binding["commit"],40) and is_hex(binding["computed_git_blob"],40)
    assert binding["path"] is None and binding["git_blob"] is None
    assert binding["whole_blob_status"]=="ABSENT"
    assert binding["local_file"]=="original-seven-ancestor-artifact.zip"
    assert binding["local_file_role"]=="RECONSTRUCTED_EVIDENCE_NAME_ONLY"
    acquisitions={"prior":0,"current":1,"total":1}
    assert spec["original_artifact_acquisitions"]==acquisitions
    if "original_artifact_acquisitions" in binding:
        assert binding["original_artifact_acquisitions"]==acquisitions
    metadata=spec["original_artifact_metadata"]
    for key,value in (("artifact_id",17883099432),("bytes",8296168),("run_id",51877532942),
                      ("job_id",160388932250),("source_commit",SEVEN_CHUNK_ORIGINAL["head_sha"]),
                      ("sha256",SEVEN_CHUNK_ORIGINAL["artifact_sha256"])):
        assert metadata[key]==value
    roles=(("chunks_manifest","archive_parts/CHUNKS.json","original_seven_ancestor_chunks/CHUNKS.json"),
           ("file_manifest","FILE_MANIFEST.json","original-seven-ancestor-file-manifest.json"),
           ("transport_receipt","TRANSPORT_RECEIPT.json","original-seven-ancestor-transport-receipt.json"),
           ("transport_controls","transport/CONTROL_BUNDLE.json","original-seven-ancestor-transport-controls.json"))
    for role,path,local_file in roles:
        item=binding[role]
        assert isinstance(item,dict) and item["commit"]==binding["commit"]
        assert item["path"]==SEVEN_CHUNK_CARRIER+"/"+path and item["local_file"]==local_file
        assert type(item["bytes"]) is int and 0<item["bytes"]<=16*1024**2
        assert is_hex(item["sha256"],64) and is_hex(item["git_blob"],40)
    cache_key=sha(json.dumps(binding,sort_keys=True,separators=(",",":")).encode())
    if cache_key in SEVEN_CHUNK_RAW_CACHE:
        return SEVEN_CHUNK_RAW_CACHE[cache_key]
    map_binding=binding["chunks_manifest"]
    chunk_map=json.loads(bound_origin(map_binding))
    inventory=json.loads(bound_origin(binding["file_manifest"]))
    receipt=json.loads(bound_origin(binding["transport_receipt"]))
    assert chunk_map["schema"]=="p196-exact-consecutive-zip-chunks-v2"
    assert inventory["schema"]=="p196-carrier-file-inventory-v2"
    assert receipt["schema"]=="p196-original-byte-carrier-receipt-v2"
    for item in (chunk_map,inventory,receipt):
        assert item["storage_schema"]==SEVEN_CHUNK_STORAGE_SCHEMA
        assert item["original"]==SEVEN_CHUNK_ORIGINAL
        assert item["original_zip_git_blob"] is None and item["original_zip_path"] is None
        assert item["original_zip_git_blob_status"]=="ABSENT"
        assert item["computed_original_zip_git_blob"]==binding["computed_git_blob"]
        assert item["computed_original_zip_git_blob_status"]=="COMPUTED_ONLY"
        assert item["original_artifact_acquisitions"]==acquisitions
        assert item["storage_provenance"]==SEVEN_CHUNK_PROVENANCE
    assert type(chunk_map["bytes"]) is int and chunk_map["bytes"]==binding["bytes"]
    assert chunk_map["sha256"]==binding["sha256"]
    assert type(chunk_map["chunk_bytes"]) is int and chunk_map["chunk_bytes"]==2097152
    assert type(chunk_map["chunk_count"]) is int and chunk_map["chunk_count"]==4
    assert isinstance(chunk_map["chunks"],list) and len(chunk_map["chunks"])==4
    map_pin={"path":"archive_parts/CHUNKS.json","bytes":map_binding["bytes"],
        "sha256":map_binding["sha256"],"git_blob":map_binding["git_blob"]}
    for item in (inventory,receipt):
        assert item["original_archive_bytes"]==binding["bytes"]
        assert item["original_archive_sha256"]==binding["sha256"]
        assert item["original_zip_chunk_count"]==4 and item["original_zip_chunk_map"]==map_pin
        assert item["mathematical_acceptance"] is None
    assert inventory["excludes"]==["FILE_MANIFEST.json","TRANSPORT_RECEIPT.json"]
    files=inventory["files"]
    assert isinstance(files,dict) and 0<len(files)<=147 and "original-artifact.zip" not in files
    assert files["archive_parts/CHUNKS.json"]=={"bytes":map_binding["bytes"],
        "sha256":map_binding["sha256"],"git_blob":map_binding["git_blob"],"role":"transport-chunk-map"}
    assert receipt["status"]=="ORIGINAL_BYTES_VERIFIED_FOR_IMMUTABLE_CARRIER"
    assert receipt["ref_update_status"]=="NOT_ATTEMPTED"
    assert receipt["carrier_commit_identity"]=="EMITTED_SEPARATELY_AFTER_COMMIT_AND_PUBLIC_READBACK"
    assert receipt["proof_native_commands"]==0 and receipt["artifact_download_attempts"]==1
    assert receipt["original_zip_verified"] is True and receipt["all_original_bytes_preserved"] is True
    assert receipt["all_original_member_crc_and_manifest_pins_verified"] is True
    control_binding=binding["transport_controls"]
    assert files["transport/CONTROL_BUNDLE.json"]=={
        "bytes":control_binding["bytes"],"sha256":control_binding["sha256"],
        "git_blob":control_binding["git_blob"],"role":"exact-archival-activation-control-bundle"}
    control_bundle=json.loads(bound_origin(control_binding))
    assert control_bundle["schema"]=="p196-seven-ancestor-exact-transport-controls-v1"
    controls=control_bundle["files"]
    assert isinstance(controls,dict) and set(controls)==set(SEVEN_CHUNK_CONTROL_PATHS)
    control_bytes={}
    for path,item in controls.items():
        assert item["encoding"]=="base64"
        assert type(item["bytes"]) is int and 0<item["bytes"]<=2*1024**2
        assert is_hex(item["sha256"],64) and is_hex(item["git_blob"],40)
        data=base64.b64decode(item["content"],validate=True)
        assert len(data)==item["bytes"] and sha(data)==item["sha256"]
        assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==item["git_blob"]
        control_bytes[path]=data
    request=json.loads(control_bytes[SEVEN_CHUNK_CONTROL_PATHS[0]])
    assert request["schema"]=="p196-r95-fixed-original-seven-ancestor-chunk-request-v1"
    assert request["status"]=="FROZEN" and request["root_control_review"]=="PASS"
    assert request["original"]==SEVEN_CHUNK_ORIGINAL
    assert request["storage_schema"]==SEVEN_CHUNK_STORAGE_SCHEMA
    assert request["storage_provenance"]==SEVEN_CHUNK_PROVENANCE
    assert request["original_artifact_acquisitions"]==acquisitions
    assert request["proof_native_commands"]==0 and request["artifact_download_attempts"]==1
    assert request["carrier_prefix"]==SEVEN_CHUNK_CARRIER
    assert request["publish_mode"]=="expected-head-nonforce-single-ref"
    assert is_hex(request["expected_activation_parent_sha"],40)
    assert sha(control_bytes[SEVEN_CHUNK_CONTROL_PATHS[1]])==SEVEN_CHUNK_PRODUCER_SHA256
    assert request["controller_sha256"]==SEVEN_CHUNK_PRODUCER_SHA256
    parts=[];offset=0
    sha256=hashlib.sha256()
    git_sha1=hashlib.sha1(b"blob "+str(binding["bytes"]).encode()+b"\0")
    for index,item in enumerate(chunk_map["chunks"]):
        size=2097152 if index<3 else 2004712
        path="archive_parts/part-"+str(index).zfill(4)+".bin"
        assert type(item["index"]) is int and item["index"]==index
        assert type(item["offset"]) is int and item["offset"]==offset
        assert type(item["bytes"]) is int and item["bytes"]==size
        assert item["path"]==path and is_hex(item["sha256"],64) and is_hex(item["git_blob"],40)
        assert files[path]=={"bytes":size,"sha256":item["sha256"],"git_blob":item["git_blob"],
            "role":"unchanged-consecutive-original-zip-bytes"}
        part=bound_origin({"commit":binding["commit"],"path":SEVEN_CHUNK_CARRIER+"/"+path,
            "local_file":"original_seven_ancestor_chunks/"+PurePosixPath(path).name,
            "bytes":size,"sha256":item["sha256"],"git_blob":item["git_blob"]})
        assert len(part)==size
        parts.append(part);sha256.update(part);git_sha1.update(part);offset+=size
    assert offset==binding["bytes"]
    assert sha256.hexdigest()==binding["sha256"]
    assert git_sha1.hexdigest()==binding["computed_git_blob"]
    raw=b"".join(parts)
    assert len(raw)==binding["bytes"]
    SEVEN_CHUNK_RAW_CACHE[cache_key]=raw
    return raw

def original_standalone_zip(spec):
    binding=spec["archive"]
    assert spec["expected"]["module"]==SEVEN
    assert binding["storage_schema"]==SEVEN_CHUNK_STORAGE_SCHEMA
    cache_key=(SEVEN_CHUNK_STORAGE_SCHEMA,
        sha(json.dumps(binding,sort_keys=True,separators=(",",":")).encode()),SEVEN)
    if cache_key in ORIGINAL_STANDALONE_CACHE:
        return ORIGINAL_STANDALONE_CACHE[cache_key]
    raw=seven_ancestor_chunk_zip(spec)
    assert len(raw)==binding["bytes"] and sha(raw)==binding["sha256"]
    bodies={};total=0
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos=archive.infolist()
        assert 0<len(infos)<=133
        names=set()
        for info in infos:
            name=info.filename
            assert name and len(name.encode("utf-8"))<=512
            assert "\\" not in name and "\x00" not in name
            plain=name[:-1] if info.is_dir() else name
            assert str(relative(plain))==plain and ".git" not in PurePosixPath(plain).parts
            assert name not in names;names.add(name)
            assert not info.flag_bits&1
            assert info.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED)
            mode=stat.S_IFMT(info.external_attr>>16)
            assert mode in (0,stat.S_IFREG,stat.S_IFDIR)
            if info.is_dir():
                assert info.file_size==0
                continue
            assert mode!=stat.S_IFDIR and 0<=info.file_size<=64*1024**2
            total+=info.file_size
            assert total<=256*1024**2
            data=archive.read(info)
            assert len(data)==info.file_size
            bodies[name]=data
    assert spec["manifest"]["member"]=="artifact-bindings.json"
    manifest=json.loads(checked_member(bodies,spec["manifest"]))
    assert manifest["head"]==spec["expected"]["source_commit"] and manifest["mode"]=="standalone"
    pins=manifest["files"]
    assert set(bodies)==set(pins)|{"artifact-bindings.json"}
    for name,pin in pins.items():
        assert str(relative(name))==name
        assert len(bodies[name])==pin["bytes"] and sha(bodies[name])==pin["sha256"],name
    ORIGINAL_STANDALONE_CACHE[cache_key]=(raw,bodies)
    return raw,bodies

def restore_additional_module(spec,closure,old):
    expected=spec["expected"];module=expected["module"]
    assert module in ADDITIONAL_MODULES and module not in old
    assert all(m in old for m in expected["imports"]), "original dependency restoration order"
    raw,bodies=original_standalone_zip(spec)
    index=expected["target_index"];prefix=str(index).zfill(2)
    source_name="actual-target-files/"+str(module_path(module,".lean"))
    object_name="actual-target-files/"+str(module_path(module,".olean"))
    assert spec["source_member"]["member"]==source_name
    assert spec["object"]["member"]==object_name
    assert spec["audit_member"]["member"]=="actual-imported-audits/ImportedAudit"+str(index)+".lean.txt"
    assert spec["accepted_module"]["member"]=="accepted-modules/"+module+".json"
    assert spec["dependency_context"]["member"]=="dependency-context.json"
    assert spec["run_identity"]["member"]=="actual-run-identity.json"
    assert spec["native_result"]["member"]=="native-attempt-result.json"
    source=checked_member(bodies,spec["source_member"])
    audit=checked_member(bodies,spec["audit_member"])
    obj=checked_member(bodies,spec["object"])
    for role,data in (("source",source),("audit",audit)):
        assert len(data)==expected[role]["bytes"] and sha(data)==expected[role]["sha256"]
        actual_blob=hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
        assert actual_blob==expected[role]["git_blob"]
    assert [line.strip()[7:] for line in source.decode().splitlines()
            if line.strip().startswith("import ")]==expected["source_imports"]
    assert len(re.findall(r"(?m)^example\b",audit.decode()))==len(expected["endpoints"])
    assert re.findall(r"(?m)^#print axioms (.+)$",audit.decode())==expected["endpoints"]
    public={}
    for match in re.finditer(r"(?m)^theorem ([A-Za-z0-9_]+)\b",source.decode()):
        name=module+"."+match.group(1)
        assert name not in public
        end=source.decode().index(":=",match.end())
        public[name]=source.decode()[match.end():end].strip()
    examples=list(re.finditer(r"(?m)^example\b",audit.decode()))
    expanded={name:audit.decode()[match.end():audit.decode().index(":=",match.end())].strip()
        for name,match in zip(expected["endpoints"],examples)}
    assert public==expanded==FIXED_CASE["full_public_types"]
    object_pin={"bytes":len(obj),"sha256":sha(obj)}
    accepted=json.loads(checked_member(bodies,spec["accepted_module"]))
    dep=json.loads(checked_member(bodies,spec["dependency_context"]))
    identity=json.loads(checked_member(bodies,spec["run_identity"]))
    outcome=json.loads(checked_member(bodies,spec["native_result"]))
    head=expected["source_commit"]
    assert identity["source_commit"]==head
    assert identity["github_run_id"]==str(expected["run_id"]) and identity["github_run_attempt"]=="1"
    assert identity["mode"]=="standalone"
    assert identity["canonical_verifier_invoked"] is False and identity["canonical_ledger_written"] is False
    assert accepted["status"]=="STANDALONE_ACCEPTED_MODULE" and accepted["module"]==module
    assert accepted["source_commit"]==head
    assert accepted["original_source_packet_commit"]==expected["original_source_packet_commit"]
    assert accepted["source_sha256"]==expected["source"]["sha256"]
    assert accepted["source_bytes"]==expected["source"]["bytes"]
    assert accepted["object"]==object_pin and accepted["endpoints"]==expected["endpoints"]
    assert accepted["explicit_imported_types"]==len(expected["endpoints"])
    assert accepted["trace"] is None and accepted["canonical_replay_key"] is None
    assert accepted["old_module_builds"]==accepted["old_module_replays"]==0
    assert accepted["canonical_verifier_invoked"] is False and accepted["ledger_written"] is False
    assert dep["status"]=="RESTORED_ORIGINAL_ACCEPTED_CONTEXT" and dep["head"]==head
    assert dep["old_module_count"]==len(dep["dependencies"])==7
    assert set(dep["dependencies"])==set(SEVEN_ORIGINAL_CONTEXT_MODULES)
    assert dep["old_builds"]==dep["old_replays"]==dep["new_tool_builds"]==0
    assert dep["checker_source_commit"]==closure["runtime"]["checker_commit"]
    for name,item in old.items():
        if name in dep["dependencies"]:
            for role in ("source","object"):
                assert dep["dependencies"][name][role]=={
                    "bytes":item[role+"_bytes"],"sha256":item[role+"_sha256"]}
    for role,item in closure["toolchain"].items():
        assert dep["toolchain"][role]["sha256"]==item["sha256"]
    assert accepted["checker"]==dep["toolchain"]["checker"]
    assert accepted["dependency_context_sha256"]==sha(checked_member(bodies,spec["dependency_context"]))
    assert {v["module"]:v["sha256"] for v in dep["standard_imports"]}=={
        v["module"]:v["sha256"] for v in closure["standard_imports"]}
    direct={m:{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]}
        for m in expected["imports"]}
    receipts=[];logs={}
    for i,kind in enumerate(("compile","replay","audit")):
        name=prefix+"-"+kind
        pin=spec["stage_receipts"][i];logpin=spec["stage_logs"][i];started_pin=spec["stage_started"][i]
        assert pin["member"]=="stages/"+name+".json"
        assert logpin["member"]=="logs/"+name+".log"
        assert started_pin["member"]=="stages/"+name+".started.json"
        raw_stage=checked_member(bodies,pin)
        stage=json.loads(raw_stage);started=json.loads(checked_member(bodies,started_pin))
        log=checked_member(bodies,logpin)
        assert stage["status"]=="PASS" and stage["returncode"]==0
        assert stage["module"]==module and stage["kind"]==kind
        assert stage["timed_out"] is False and stage["interrupted"] is False
        assert stage["failure"] is None and stage["warning_seen"] is False
        assert stage["address_space_limit_bytes"]==CAP and len(stage["cpu_affinity"])==1
        assert 0<=stage["elapsed_seconds"]<=BUDGET and 0<=stage["aggregate_wall_seconds"]<=BUDGET
        assert stage["dependency_context_sha256"]==accepted["dependency_context_sha256"]
        assert stage["direct_dependency_bindings"]==direct
        assert stage["source_hashes_before"]==stage["source_hashes_after"]
        assert stage["source_hashes_before"][module]==expected["source"]["sha256"]
        assert stage["object_hashes_after"][module]==object_pin
        for other,pin_before in stage["object_hashes_before"].items():
            if other!=module:
                assert stage["object_hashes_after"][other]==pin_before
        if kind=="compile":
            assert stage["object_hashes_before"][module] is None
            expected_command=[dep["toolchain"]["lean"]["path"],*FLAGS,"-o",
                str(module_path(module,".olean")),str(module_path(module,".lean"))]
        elif kind=="replay":
            assert stage["object_hashes_before"]==stage["object_hashes_after"]
            expected_command=[dep["toolchain"]["checker"]["path"],"-v",module]
        else:
            assert stage["object_hashes_before"]==stage["object_hashes_after"]
            expected_command=[dep["toolchain"]["lean"]["path"],*FLAGS,"ImportedAudit"+str(index)+".lean"]
        assert stage["command"]==expected_command
        for key in ("command","cwd","environment","module","kind","source_hashes_before",
                    "object_hashes_before","direct_dependency_bindings"):
            assert started[key]==stage[key]
        assert started["source_sha256"]==expected["source"]["sha256"]
        assert 0<started["timeout_seconds"]<=BUDGET
        assert stage["environment"]["LEAN_PATH"]==stage["cwd"]
        for key in ("LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"):
            assert stage["environment"][key]=="1"
        assert stage["log_sha256"]==sha(log)
        assert not re.search(r"(?im)\bwarning\s*:|declaration uses ['\"]sorry",log.decode("utf-8"))
        receipts.append({"name":name,"sha256":sha(raw_stage),"status":"PASS"})
        logs[kind]=log.decode("utf-8")
    assert accepted["stage_receipts"]==receipts
    compile_axioms=observed_axioms(logs["compile"])
    audit_axioms=observed_axioms(logs["audit"])
    assert set(compile_axioms)==set(expected["endpoints"])
    assert compile_axioms==audit_axioms==accepted["observed_axioms"]==FIXED_CASE["observed_axioms"]
    assert outcome["status"] in ("FAILED","STANDALONE_ACCEPTED_ALL_TARGETS")
    assert outcome["status"]==spec["original_cohort_status"]
    assert module in outcome["completed_modules"]
    assert outcome["produced_objects"][module]==object_pin
    assert outcome["native_stage_count"]==len(outcome["receipts"])==3
    assert outcome["completed_modules"]==[SEVEN] and set(outcome["produced_objects"])=={SEVEN}
    assert outcome["receipts"][3*(index-1):3*index]==receipts
    cohort_present="accepted-targets.json" in bodies
    if cohort_present:
        assert isinstance(spec["cohort_receipt"],dict)
        assert spec["cohort_receipt"]["member"]=="accepted-targets.json"
        cohort=json.loads(checked_member(bodies,spec["cohort_receipt"]))
        assert cohort["status"]=="STANDALONE_ACCEPTED_ALL_TARGETS"
        assert cohort["source_commit"]==head
        if "original_source_packet_commits" in cohort:
            assert "original_source_packet_commit" not in cohort
            source_origins=cohort["original_source_packet_commits"]
            assert isinstance(source_origins,dict)
            assert set(source_origins)==set(cohort["modules"])
            assert all(is_hex(origin,40) for origin in source_origins.values())
            assert source_origins[module]==expected["original_source_packet_commit"]
            for original_module,original_receipt in cohort["modules"].items():
                assert original_receipt["original_source_packet_commit"]==source_origins[original_module]
        else:
            assert cohort["original_source_packet_commit"]==expected["original_source_packet_commit"]
            for original_receipt in cohort["modules"].values():
                assert original_receipt["original_source_packet_commit"]==cohort["original_source_packet_commit"]
        assert cohort["modules"][module]==accepted
        assert cohort["endpoint_count"]==cohort["explicit_imported_types"]
        assert cohort["endpoint_count"]==sum(len(v["endpoints"]) for v in cohort["modules"].values())
        assert cohort["old_module_builds"]==cohort["old_module_replays"]==0
        assert cohort["canonical_verifier_invoked"] is False and cohort["canonical_replay_ledger_used"] is False
    else:
        assert spec["cohort_receipt"] is None
    if outcome["status"]=="STANDALONE_ACCEPTED_ALL_TARGETS":
        assert cohort_present
    review_raw=bound_origin(spec["intake_review"])
    assert isinstance(json.loads(review_raw),dict)
    for suffix,data in ((".lean",source),(".olean",obj)):
        dest=CONTEXT/module_path(module,suffix)
        put(dest,data);dest.chmod(0o444)
    record_name="original-additional/"+module
    binding=spec["archive"]
    record("original-inputs/"+Path(binding["local_file"]).name+".provenance.json",{
        "schema":"p196-fixed-seven-ancestor-original-archive-reference-v1",
        "status":"VALIDATED_ORIGINAL_ARCHIVE_REFERENCED_WITHOUT_REDUNDANT_ZIP_COPY",
        "module":module,"original_module_intake_descriptor":spec,
        "archive_descriptor":binding,"validated_archive_bytes":len(raw),
        "validated_archive_sha256":sha(raw),
        "computed_original_zip_git_blob":binding["computed_git_blob"],
        "computed_original_zip_git_blob_status":"COMPUTED_ONLY",
        "original_zip_git_blob":None,"original_zip_git_blob_status":"ABSENT",
        "storage_provenance":SEVEN_CHUNK_PROVENANCE,
        "original_archive_body_embedded_in_this_evidence":False,
        "original_archive_custody":"IMMUTABLE_AUTHENTICATED_CONSECUTIVE_CHUNKS",
        "original_member_receipt_and_object_checks_retained":True})
    put(EVIDENCE/record_name/"intake-review.json",review_raw)
    selected=[spec[n] for n in ("manifest","accepted_module","source_member","audit_member",
        "dependency_context","run_identity","native_result")]
    selected+=spec["stage_receipts"]+spec["stage_logs"]+spec["stage_started"]
    if spec["cohort_receipt"] is not None: selected.append(spec["cohort_receipt"])
    for pin in selected:
        put(EVIDENCE/record_name/relative(pin["member"]),checked_member(bodies,pin))
    record("original-additional-restoration/"+module+".json",{
        "status":"RESTORED_ORIGINAL_STANDALONE_ACCEPTED_MODULE",
        "module":module,"original_run_id":expected["run_id"],"original_head":head,
        "original_cohort_status":outcome["status"],"archive_sha256":sha(raw),
        "manifest_sha256":spec["manifest"]["sha256"],
        "accepted_module_sha256":spec["accepted_module"]["sha256"],
        "source":{"bytes":len(source),"sha256":sha(source)},"object":object_pin,
        "original_stage_receipts":receipts,"observed_axioms":audit_axioms,
        "selected_endpoints":expected["endpoints"],"canonical_replay_key":None,"trace":None,
        "new_compilations":0,"new_replays":0,"new_mathematical_credit":0,
        "unused_historical_modules_not_restored":True,"ledger_written":False})
    return {"module":module,"source_bytes":len(source),"source_sha256":sha(source),
        "object_bytes":len(obj),"object_sha256":sha(obj)}

def validated_specs(scope):
    assert scope["seven_ancestor_original_bytes_ready"] is True, "BLOCKED: SevenAncestor original byte intake is pending"
    slot=json.loads((HERE/"SEVEN_ANCESTOR_INTAKE.json").read_text())
    assert slot["schema"]=="p196-r134-seven-ancestor-original-intake-slot-v1"
    assert slot["status"]=="BOUND_ORIGINAL_STANDALONE_MODULE_INTAKE"
    assert slot["ready"] is True
    assert slot["module"]==SEVEN and slot["expected"]==FIXED_CASE["expected"]
    assert slot["object_expected"]==FIXED_CASE["object"]
    binding=slot["descriptor_binding"]
    assert isinstance(binding,dict)
    assert binding["local_file"]=="original_intake_descriptors/SEVEN_ANCESTOR_INTAKE_BOUND.json"
    spec=json.loads(bound_origin(binding))
    assert spec["schema"]==FIXED_CASE["descriptor_schema"]
    assert spec["status"]==FIXED_CASE["descriptor_status"]
    assert spec["expected"]==FIXED_CASE["expected"]
    assert spec["original_cohort_status"]==FIXED_CASE["original_cohort_status"]
    assert {k:spec["object"][k] for k in ("bytes","sha256")}==FIXED_CASE["object"]
    assert spec["expected_full_public_types"]==FIXED_CASE["full_public_types"]
    assert spec["expected_observed_axioms"]==FIXED_CASE["observed_axioms"]
    assert spec["original_source_origins"]==FIXED_CASE["original_source_origins"]
    assert spec["original_receipt_digest_expectations"]==FIXED_CASE["original_receipt_digest_expectations"]
    assert [{"member":v["member"],"sha256":v["sha256"]} for v in spec["stage_receipts"]]==FIXED_CASE["original_receipt_digest_expectations"]
    assert spec["canonical_replay_key"] is None and spec["trace"] is None
    assert spec["old_builds"]==spec["old_replays"]==0
    assert spec["original_artifact_acquisitions"]=={"prior":0,"current":1,"total":1}
    for key,value in FIXED_CASE["original_artifact_metadata"].items():
        assert spec["original_artifact_metadata"][key]==value
    archive=spec["archive"]
    assert archive["storage_schema"]==SEVEN_CHUNK_STORAGE_SCHEMA and archive["format"]=="zip"
    assert archive["bytes"]==8296168 and archive["sha256"]==SEVEN_CHUNK_ORIGINAL["artifact_sha256"]
    assert archive["path"] is None and archive["git_blob"] is None and archive["whole_blob_status"]=="ABSENT"
    assert archive["local_file"]=="original-seven-ancestor-artifact.zip"
    assert archive["local_file_role"]=="RECONSTRUCTED_EVIDENCE_NAME_ONLY"
    assert is_hex(archive["commit"],40) and is_hex(archive["computed_git_blob"],40)
    assert slot["carrier_commit"]==archive["commit"]
    assert slot["archive"]==archive and slot["intake_review"]==spec["intake_review"]
    assert spec["actual_carrier_observation"]["carrier_commit"]==archive["commit"]
    assert spec["intake_review"]["local_file"]=="original-seven-ancestor-intake-review.json"
    assert isinstance(spec["cohort_receipt"],dict)
    for name in ("stage_receipts","stage_logs","stage_started"):
        assert len(spec[name])==3
    review=json.loads(bound_origin(spec["intake_review"]))
    assert review["schema"]==FIXED_CASE["report_schema"] and review["status"]==FIXED_CASE["report_status"]
    assert review["checks_failed"]==0 and review["blockers"]==[]
    assert len(review["checks"])==review["checks_passed"]
    assert all(item["status"]=="PASS" for item in review["checks"])
    assert review["original_module"]==SEVEN and review["accepted_endpoint_count"]==4
    assert review["original"]==SEVEN_CHUNK_ORIGINAL and review["carrier"]["commit"]==archive["commit"]
    assert review["archive"]==archive
    assert review["full_public_types"]==FIXED_CASE["full_public_types"]
    assert review["observed_axioms"]==FIXED_CASE["observed_axioms"]
    for role in ("source","audit"):
        assert {k:review[role][k] for k in ("bytes","sha256","git_blob")}==FIXED_CASE["expected"][role]
    assert {k:review["object"][k] for k in ("bytes","sha256")}==FIXED_CASE["object"]
    assert review["trace"] is None and review["canonical_replay_key"] is None
    assert review["new_native_calls"]==review["accepted_proof_reexecutions"]==review["new_mathematical_credit"]==0
    assert review["original_artifact_acquisitions"]=={"prior":0,"current":1,"total":1}
    return [spec]

def restore(here,context,evidence,closure,old,scope):
    global HERE,CONTEXT,EVIDENCE
    assert Path(here).resolve()==Path(__file__).resolve().parent
    HERE=Path(here);CONTEXT=Path(context);EVIDENCE=Path(evidence)
    foundation="P196.Foundations.LychrelDigitSums"
    assert set(old)=={foundation} and SEVEN not in old
    spec=validated_specs(scope)[0]
    item=restore_additional_module(spec,closure,old)
    assert item["module"]==SEVEN
    record("original-seven-ancestor-restoration.json",{
        "status":"REUSED_ORIGINAL_SEVEN_ANCESTOR_FULL4",
        "selected_modules":[SEVEN],"original_context_modules":SEVEN_ORIGINAL_CONTEXT_MODULES,
        "historical_context_only_modules_not_restored":[m for m in SEVEN_ORIGINAL_CONTEXT_MODULES if m!=foundation],
        "seven_ancestor_intake_sha256":digest(HERE/"SEVEN_ANCESTOR_INTAKE.json"),
        "original_cohort_status":spec["original_cohort_status"],
        "new_compilations":0,"new_replays":0,"new_mathematical_credit":0,
        "raw_original_archive_reembedded":False,"ledger_written":False})
    return {SEVEN:item}

