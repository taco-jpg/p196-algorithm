#!/usr/bin/env python3
"""Seal local author metadata only, preserving the exact earlier draft."""
from pathlib import Path
import hashlib,json
R=Path("/workspace/scratch/ffba608bf883/ffba_recovery91")
O=R/"tail59a6"/"final_author_packet";P=R/"tail59a6_root_peer"
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def write(n,s):q=O/n;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(s)
def jd(n,x):write(n,json.dumps(x,indent=2,ensure_ascii=False)+"\n")
draft=json.loads((R/"tail59a6"/"author_recovery_draft.json").read_bytes())
assert json.loads((O/"author_validation.json").read_bytes())["status"]=="PASS"
for n,s in draft.items():
 out="history/draft_"+n if n in ["README.md","source_identity.json","manifest.json"] else n
 write(out,s)
identity=json.loads(draft["source_identity.json"])
identity["author_validation"]="SEALED_275_DATA_CHECKS_PASS"
identity["independent_peer"]="Root full17-body/48-project/33-standard/155-data-check review PASS; native pending."
jd("source_identity.json",identity)
root_manifest=json.loads((P/"manifest.json").read_bytes());root_rows=[]
for x in root_manifest["files"]:
 b=(P/x["path"]).read_bytes();assert pin(b)=={k:x[k] for k in ["bytes","sha256","git_blob"]};root_rows.append(x)
root_rows.append({"path":"manifest.json",**pin((P/"manifest.json").read_bytes())})
write("adopted_peers/root_full_review.json",(P/"review.json").read_text())
jd("root_peer_adoption.json",{"schema":"p196-tail59a6-root-peer-adoption/v1","date":"2026-12-23","status":"FULL_REPORT_READ_12_FILES_EXACT","source_unchanged":True,"report":pin((P/"review.json").read_bytes()),"peer_map":{"git_blob":"938bd7d4a55073dc112c9e71d9eacb4a1e7bdd22","sha256":"8235f6df5a5cdcf311ed0aa93e71c000e6d8b643ccb7592767fe72fd11a0f543","bytes":632525},"full_local_peer_readbacks":root_rows,"all17_bodies_reviewed_by_root":True,"all48_project_and33_standard_contracts_reviewed_by_root":True,"independent_data_checks":155,"new_source_acceptance":False})
jd("final_status.json",{"schema":"p196-tail59a6-final-author-status/v1","date":"2026-12-23","status":"SEALED_SOURCE_ONLY_FULL_INDEPENDENT_PEER_COMPLETE","source":pin(draft["RootEightPhaseFortyNineSevenNineExclusion.lean"].encode()),"author_checks":275,"root_independent_checks":155,"new_bodies":17,"audits":7,"definitions":2,"project_contracts":48,"standard_contracts":33,"current_authority":623,"historical620_supplier_status":"Preserved literally; current623 is an append-only extension and exact selected accepted source/import tuples are checked.","historical_draft":{"map_sha256":"fde2ea1e15520aff17b2c539f68c06ecd1d0540f2734317ed8f8bfd8b86fa355","bytes":223732,"metadata_only_successor":["README.md","source_identity.json","manifest.json"],"all_other_draft_members_literal":True},"native624_scope":"This new source is outside the fixed30 gate and does not modify its controls or input closure.","preserved_result":"Generic same-word nine_sixty_words_impossible plus both full b52 physical-parent consumers. No K2 physical premise enters the generic result.","root_universal_adapter":"Root owns the separate universal Q49 head7/second9 adapter; this packet does not duplicate it.","compiler_checker_provider_calls":0,"accepted_replay":False,"full_original_return_proof_claimed":False})
write("README.md","# Phase49 head7/second9 same-word exclusion source\n\nThis packet seals the unchanged21,570-byte59a6 Lean source, its17 proof bodies, two definitions and seven audits. The complete same-word phase50/52/54/60 equations support a generic contradiction; both physical consumers retain their entire prior b52 producer and original hypotheses.\n\nAll275 final author data checks pass. Root completed the independent full17-body,48-project-contract,33-standard-contract review with155 data checks and no source correction. Compilation and kernel verification remain pending. This source is outside native624's fixed30 targets.\n\nThe exact earlier author draft remains identifiable, and its replaced README, source-status metadata and manifest are preserved under history/. All other draft members remain literal. The three previously pending source-validation labels are superseded only by final_status.json and the new manifest; no native result is inferred.\n\nThe compact supplier table inherits full exact sources from Root's durable12-file peer map938bd7d4a55073dc112c9e71d9eacb4a1e7bdd22. The four special suppliers retained in this author packet, all48 project contracts,33 standard contracts, private macro target and full parent interfaces are bound explicitly. Root owns the separate universal adapter, future native execution and publication.\n")
exclude={"manifest.json","local_readback.json","COMPLETE_AUTHOR_MAP.json"}
rows=[]
for q in sorted(O.rglob("*")):
 if q.is_file() and q.name not in exclude:rows.append({"path":str(q.relative_to(O)),**pin(q.read_bytes())})
jd("manifest.json",{"schema":"p196-tail59a6-sealed-author-manifest/v1","date":"2026-12-23","status":"SOURCE_ONLY_INDEPENDENT_PEER_COMPLETE","source":identity,"files":rows,"files_count":len(rows),"files_bytes":sum(x["bytes"] for x in rows)})
bound=rows+[{"path":"manifest.json",**pin((O/"manifest.json").read_bytes())}]
for x in bound:assert pin((O/x["path"]).read_bytes())=={k:x[k] for k in ["bytes","sha256","git_blob"]}
jd("local_readback.json",{"schema":"p196-tail59a6-sealed-author-local-binding/v1","date":"2026-12-23","status":"ALL_EXACT","files":bound,"file_count":len(bound),"bytes":sum(x["bytes"] for x in bound),"source_changed":False,"computed_git_identity_only":True,"new_native_claim":False})
mapping={x["path"]:(O/x["path"]).read_text() for x in bound};mapping["local_readback.json"]=(O/"local_readback.json").read_text()
jd("COMPLETE_AUTHOR_MAP.json",mapping)
for n in ["manifest.json","local_readback.json","COMPLETE_AUTHOR_MAP.json"]:print(json.dumps({"path":str(O/n),**pin((O/n).read_bytes())}))
print(json.dumps({"bound_files":len(bound),"map_files":len(mapping),"bound_bytes":sum(x["bytes"] for x in bound),"status":"PASS"}))
