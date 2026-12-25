#!/usr/bin/env python3
"""Materialize only immutable text metadata for independent peer review."""
import hashlib,json,os,pathlib
OUT=pathlib.Path("/tmp/p196_completion27_peer_review_2912e892")
BASE=pathlib.Path("/tmp/p196_completion27_static_checkout")
ROOT=OUT/"checkout"
P="research/checkpoints/ffba-left-tail-verified52"
trees=json.loads((OUT/"actual_tree_reads.json").read_bytes())
rows={}
for p in [P+"/completion27-hosted-20261224",P+"/completion27-source-20261224",
 P+"/accepted394-intake-controls-20261224",P+"/accepted222-artifact-inventory-preparation-20261224"]:
 for e in trees[p]["tree"]:
  if e["type"]=="blob":rows[p+"/"+e["path"]]=e
for e in trees[".github/workflows"]["tree"]:
 if e["type"]=="blob" and e["path"]=="ffba-completion27.yml":
  rows[".github/workflows/"+e["path"]]=e
assert len(rows)==663
alias={P+"/completion27-hosted-20261224/history/initial_candidate_files.json":
 pathlib.Path("/tmp/p196_completion27_candidate_files.json")}
records=[]
for rel,e in sorted(rows.items()):
 assert e["mode"]=="100644" and not any(x in rel for x in [".olean",".ilean"]),rel
 target=ROOT/rel
 if target.is_file():
  src=target
 else:
  src=BASE/rel
  if not src.is_file():src=alias.get(rel)
  assert src and src.is_file(),rel
 raw=src.read_bytes()
 git=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\x00"+raw).hexdigest()
 assert len(raw)==e["size"] and git==e["sha"],rel
 if not target.exists():
  target.parent.mkdir(parents=True,exist_ok=True)
  os.link(src,target)
 records.append({"path":rel,"sha256":hashlib.sha256(raw).hexdigest(),
  "bytes":len(raw),"git_blob_sha":git,"staged_from":str(src)})
result={"status":"ALL663_EXACT_CURRENT_TREE_TEXT_INPUTS_STAGED",
 "root":str(ROOT),"files":records,"source_files":129,"intake_files":515,
 "published_controller_and_history_files":18,"unchanged_downloader_files":1,
 "narrower_published_file_subtotal":662,"complete_review_closure":663,
 "compiler_calls":0,"checker_calls":0,"proof_calls":0,"artifact_downloads":0}
(OUT/"staging.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({k:v for k,v in result.items() if k!="files"}))
