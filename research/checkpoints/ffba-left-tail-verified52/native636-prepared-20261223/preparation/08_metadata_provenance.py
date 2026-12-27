from pathlib import Path
import json,hashlib,difflib
R=Path("/workspace/scratch/ffba608bf883/ffba_recovery91");O=R/"native636";B=R/"native635_reconstructed/sealed_author"
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def put(rel,d):
 p=O/rel;p.parent.mkdir(parents=True,exist_ok=True);raw=(json.dumps(d,indent=2)+"\n").encode()
 if p.exists():assert p.read_bytes()==raw,rel
 else:p.write_bytes(raw)
 return pin(raw)
paths=[
 ("controls/target_plan.json","controls/target_plan.json"),
 ("controls/source_selection.json","controls/source_selection.json"),
 ("controls/runtime_provider_metadata.json","controls/runtime_provider_metadata.json"),
 ("controls/provider_catalog.json","controls/provider_catalog.json"),
 ("controls/accepted313_closure.json","controls/accepted317_closure.json"),
 ("controls/controls_manifest.json","controls/controls_manifest.json"),
 ("controls/inherited67_workflow_inventory.json","controls/inherited68_workflow_inventory.json"),
 ("controls/provider_inputs/original634.json","controls/provider_inputs/original635.json"),
 ("provider/copy634_spec.json","provider/copy635_spec.json"),
 ("provider/selected313_pairs.json","provider/selected317_pairs.json"),
 ("provider/core648.json","provider/core652.json"),
 ("provider/original634_acceptance.json","provider/original635_acceptance.json")]
records=[]
for oldrel,newrel in paths:
 old=(B/oldrel).read_text();new=(O/newrel).read_text();a=old.splitlines(keepends=True);b=new.splitlines(keepends=True);ops=[]
 for tag,i,j,k,l in difflib.SequenceMatcher(a=a,b=b,autojunk=False).get_opcodes():
  if tag!="equal":ops.append({"old_start":i,"new_start":k,"before":"".join(a[i:j]),"after":"".join(b[k:l])})
 f=a[:];v=b[:]
 for x in reversed(ops):
  f[x["old_start"]:x["old_start"]+len(x["before"].splitlines(keepends=True))]=x["after"].splitlines(keepends=True)
  v[x["new_start"]:x["new_start"]+len(x["after"].splitlines(keepends=True))]=x["before"].splitlines(keepends=True)
 assert "".join(f)==new and "".join(v)==old
 records.append({"baseline_path":oldrel,"current_path":newrel,"baseline":pin(old.encode()),"current":pin(new.encode()),"changes":ops,"whole_forward_exact":True,"whole_inverse_exact":True})
p=put("preparation/metadata_delta.json",{"schema":"p196-native636-complete-metadata-deltas/v1","status":"PASS_EXACT_READONLY_SERIALIZATION_INVERSES","scope":"These inverses authenticate complete saved metadata serializations; they do not reverse accepted authority or execute any intake.","records":records,"subject_execution":False})
put("preparation/history/read_only_inventory_adapter.json",{"operation":"Read-only metadata shape inspection","observed_error":"The actual68 inventory is a raw list, not a wrapper object; an initial print/items inspection reported AttributeError after noisy output.","resolution":"Inspect the actual raw-list schema, retain its exact bytes, and bind68 rows directly against Root's publication authentication.","subject_edits":0,"native_actions":0})
put("preparation/repair_publication_handoff.json",{"schema":"p196-native636-repair-publication-provenance/v1","owner_reported_commit":"aaff688c354a660a2cbbc611eaac9fc5c678c23f","owner_reported_tree":"2121746a491c32c13942b4f0c70a45aa060520d7","prefix":"research/checkpoints/ffba-left-tail-verified52/five-exclusion-b847-repair-source-20261223","authority_scope":"Root reported exact author/peer publication; the current author has exact local source/peer/map bytes. This is separate source provenance, not a replacement636 candidate base.","fixed636_base":"9df3bf616add0d8539184959d627095923b93bb9","source_sha256":"4ba50cfdf25d8a2a35672e7a0879fdbaccd99d062a9f566acf899d54e2c31797","author_map":{"bytes":883643,"sha256":"e009c28cff6fa2e32e35beed87d1dc398959c89c3ee0da68c7493e14d272f6fb"}})
put("preparation/reused_full_peer_locators.json",{"schema":"p196-native636-reused-full-peer-authorities/v1","native635_cap":{"complete_map_git":"388be3b36b477457acb3797c466ff45e326e9d8d","bytes":892337,"sha256":"9d2f887de624a86529ee5a518bede179d9accb95e3b9d481cf87e6544ef54f26","full_exact_Git_map_read":True,"report_path":"controls/adopted_peers/native635_cap_full_review.json","checks":3701,"complete_code_findings":24,"historical_status_preserved":True},"repair_tail":{"report_path":"controls/adopted_peers/target_01_repair_tail53.json","binding_path":"controls/adopted_peers/target_01_repair_tail_binding.json","checks":53,"full_report_read":True,"adopted_original_cap366":"controls/adopted_peers/target_01_prior_cap366.json","subject_native_status":"UNCOMPILED"},"original635_root":{"binding_path":"preparation/baseline/executed635_candidate_binding.json","actual_gate_path":"controls/adopted_peers/native635_root_actual_gate.json","authority_intake_path":"controls/adopted_authority/current_native_acceptance.json","publication_authentication":"preparation/actual_base_publication_authentication.json","original_acquisition":"ROOT_ONCE_AND_PERMANENTLY_CLOSED"}})
print(json.dumps({"metadata_delta":p,"complete_metadata_pairs":len(records),"subject_execution":False}))
