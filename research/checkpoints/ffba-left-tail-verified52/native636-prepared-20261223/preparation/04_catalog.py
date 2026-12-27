from pathlib import Path
import hashlib,json
R=Path("/workspace/scratch/ffba608bf883/ffba_recovery91");O=R/"native636";P=O/"provider";C=O/"controls"
def pin(raw):return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def emit(rel,raw):
 if isinstance(raw,str):raw=raw.encode()
 p=O/rel;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==raw,rel
 else:p.write_bytes(raw)
 return pin(raw)
def put(rel,value):return emit(rel,json.dumps(value,indent=2,ensure_ascii=False)+"\n")
emit("provider/README.md","# Original635 selected317 byte provider\n\nInactive source-only continuation. Copy exactly317 accepted652 source/object pairs and the fixed saved runtime ZIP from artifact17947780056. No provider, payload or native action has run during authoring. The exact enclosing archive is1,026,860,409 bytes; its directory expansion cap equals that fixed size. The10000-member and64MiB proof-member limits are unchanged. Only the pinned runtime ZIP has its existing exact-size exception. Archive prefix and CRCs are observed only during a separately authorized future copy.\n\nThe historical actual runtime suffix is p196_native635_original634_copy313/runtime/P196_Completion36_Runtime_51818078399.zip. New copies use fresh canonical paths; partial evidence stays retained. Original logs remain permanently closed.\n")
files=[{"path":f.relative_to(P).as_posix(),**pin(f.read_bytes())} for f in sorted(P.rglob("*")) if f.is_file() and f.name!="SECTION_MANIFEST.json"]
manifest={"schema":"p196-native636-provider-input-manifest/v1","provider":"original635","packet_directory":"original635-selected317-byte-provider-20261223","files":files,"python_asts":["copy_original635_selected317.py","historical_inventory_downloader.py"],"subject_imports_or_execution":False}
mp=put("controls/provider_inputs/original635.json",manifest)
selected=json.loads((P/"selected317_pairs.json").read_bytes());corepin=pin((P/"core652.json").read_bytes())
catalog={"schema":"p196-native636-single-provider-catalog/v1","historical_provider_authorities":{"original635":652},"current_tuple_authority":{"accepted_count":652,"core_sha256":corepin["sha256"]},"union_pairs":317,"selected_pairs":317,"excluded_superset_modules":[],"providers":{"original635":selected}}
cp=put("controls/provider_catalog.json",catalog)
rootgate=(R/"root108_checkpoint/native635/actual_candidate_gate.json").read_bytes()
emit("controls/adopted_peers/native635_root_actual_gate.json",rootgate)
emit("controls/README.md","# Native636 single repaired target\n\nInactive continuation from accepted652 publication9df3bf616add0d8539184959d627095923b93bb9. Exactly one new target, eight named audits and317 accepted input pairs. The sole source is repaired4ba50 FiveExclusion; the four successful original635 targets are reused as accepted byte inputs.\n\nThe builder, installer, downloader, static preflight, action pins, permitted axioms and every native resource guard remain unchanged. The original635 provider restores634 proof bodies plus the saved runtime ZIP. Root alone owns candidate construction, activation and one original intake. This packet grants no execution authority.\n\nPreserve68 actual inherited workflow identities, add only the proposed636 workflow, and exclude only the freshly downloaded enclosing original635 ZIP from the new upload. All copied inputs, runtime ZIP, controls, receipts and partial native evidence remain retained.\n")
print(json.dumps({"provider_input_manifest":mp,"provider_input_count":len(files),"catalog":cp,"root_gate":pin(rootgate),"subject_execution":False},indent=2))
