from pathlib import Path
import hashlib,json,copy,re,difflib,ast
R=Path("/workspace/scratch/ffba608bf883/ffba_recovery91");B=R/"native635_reconstructed/sealed_author";O=R/"native636";P=O/"provider"
def pin(raw):return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def load(p):return json.loads(Path(p).read_bytes())
def emit(rel,value):
 raw=value if isinstance(value,bytes) else value.encode();p=O/rel;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==raw,rel
 else:p.write_bytes(raw)
 return pin(raw)
def put(rel,value):return emit(rel,json.dumps(value,indent=2,ensure_ascii=False)+"\n")
old=load(B/"provider/copy634_spec.json");spec=copy.deepcopy(old)
corepin=pin((P/"core652.json").read_bytes());acc=load(P/"original635_acceptance.json");art=load(P/"retained_artifact_metadata.json")["artifacts"][0]
assert art["id"]==17947780056 and art["size_in_bytes"]==1026860409 and art["digest"]=="sha256:6d96b204c6ee535e75b9134c442fae030851c1576d235f5d27a445e189338ce7"
spec.update(schema="p196-original635-selected317-byte-provider-spec/v1",artifact={"id":art["id"],"size_in_bytes":art["size_in_bytes"],"sha256":art["digest"][7:],"workflow_run":art["workflow_run"]},authority={"accepted_count":652,"core_sha256":corepin["sha256"],"accepted_publication":"9df3bf616add0d8539184959d627095923b93bb9"})
spec["original"]={"run":acc["run"],"job":acc["job"],"attempt":1,"head":acc["original_candidate"],"tree":acc["original_tree"],"original_log_acquisition":"PERMANENTLY_CLOSED_NOT_READ_BY_PROVIDER","acceptance_sha256":pin((P/"original635_acceptance.json").read_bytes())["sha256"],"successful_prefix_ordinals":[649,650,651,652],"failed_target_position":5,"no_failed_target_object_selected":True}
spec.update(selected_pairs=317,selected_source_object_members=634,selected_pair_bytes=230679447,selected_total_bytes=791096025,opened_member_body_limit=635)
spec["selected_manifest"]={"path":"selected317_pairs.json",**pin((P/"selected317_pairs.json").read_bytes())}
spec["selected_groups"]={"ORIGINAL635_SELECTED313_INPUT":313,"ORIGINAL635_ACCEPTED_PREFIX_TARGET":4}
runtime=spec["auxiliary_runtime_archive"]
runtime["archive_suffix"]="p196_native635_original634_copy313/runtime/P196_Completion36_Runtime_51818078399.zip"
runtime["original_absolute_path"]="/home/runner/work/_temp/"+runtime["archive_suffix"]
spec["member_identity"]["reviewed_work_roots"]=["p196_native635_five_ten_sources_remaining/lean","p196_native635_original634_copy313/runtime"]
spec["member_identity"]["scope"]="Only634 exact accepted source/object bodies and one saved runtime ZIP body may be opened. No original log or other nested archive body is opened."
spec["guards"]["max_archive_expanded_bytes"]=1026860409
spec["guards"]["transport_disk_free_minimum_bytes"]=1026860409+791096025+64*1024*1024
bound={"prior_provider_sha256":pin((B/"provider/copy_original634_selected313.py").read_bytes())["sha256"],"prior_expanded_bytes":1022114576,"new_expanded_bytes":1026860409,"new_bound_equals_exact_enclosing_artifact_bytes":True,"executed_upload_compression_level":0,"authority":"Root authorized the inactive native636 one-target continuation from exact retained original635 artifact17947780056, preserving the artifact-specific enclosing-size expansion rule, member/type/path/copy checks and all native guards. No acquisition or execution during preparation.","authorization_file":"transport_bound_authorization.json","excluded_enclosing_original634_zip":{"archive_suffix":"p196_native635_original634_copy313/P196_Original634_52030549422.zip","expected_bytes":1022114576,"excluded_by_executed_upload":True,"body_open_or_extraction_allowed":False},"proof_guards":{"rlimit_as_bytes":8589934592,"rlimit_cpu_seconds":1200,"subprocess_wall_timeout_seconds":1200,"max_heartbeats":4000000,"unchanged":True}}
spec["explicit_transport_bound_delta"]=bound
put("provider/transport_bound_authorization.json",{"schema":"p196-native636-artifact-specific-transport-bound/v1","status":"INACTIVE_EXPLICIT_FIXED_ARTIFACT_BOUND","original_run":acc["run"],"artifact_id":art["id"],**bound})
spec["input_pins"]={f.relative_to(P).as_posix():pin(f.read_bytes()) for f in sorted(P.rglob("*")) if f.is_file() and f.name not in ["copy635_spec.json","copy_original635_selected317.py","source_delta.json","README.md","SECTION_MANIFEST.json"]}
specpin=put("provider/copy635_spec.json",spec)
oldtext=(B/"provider/copy_original634_selected313.py").read_text()
replacements={
 "p196_native634_phase42_preimages_remaining/lean":"p196_native635_five_ten_sources_remaining/lean",
 "p196_native634_phase42_preimages_remaining":"p196_native635_five_ten_sources_remaining",
 "p196_native634_original633_copy310":"p196_native635_original634_copy313",
 "52030549422":"52037595427","160875709008":"160898581164",
 "17944036992":"17947780056","1022114576":"1026860409",
 "642db9c6df118429ca88e438ce5165e2be60b4d3003f539b363a5a0f5d777833":art["digest"][7:],
 "5a5dfd9503a3fd696da49fca9da1d26f4be78c53485dbb015a9a4225c42707f4":corepin["sha256"],
 "57bbcc3625977636dd9d9a873cc567c1f609cc4f300a945e468a7d1840bafda8":specpin["sha256"],
 "19a6df80587f1c510e4cf27f85e0d285391878c7":acc["original_candidate"],
 "original634":"original635","Original634":"Original635","ORIGINAL634":"ORIGINAL635","copy634":"copy635","core648":"core652",
 "prior_selected310":"prior_selected313","prior_copy633":"prior_copy634","selected313":"selected317","SELECTED313":"SELECTED317","SELECTED310":"SELECTED313","prior310":"prior313","Exact313":"Exact317",
 "226184290":"227523964","227523964":"230679447","787940542":"791096025",
 "EXACT_THREE_ORIGINAL_PREFIX":"EXACT_FOUR_ORIGINAL_PREFIX","Exact three appended tuples":"Exact four appended tuples",
 "Original8 plan scope":"Original5 plan scope","len(plan[\"targets\"]) == 8":"len(plan[\"targets\"]) == 5",
 "for t in plan[\"targets\"]) == 39":"for t in plan[\"targets\"]) == 30",
 "len(originals) == 3":"len(originals) == 4","[1, 2, 3]":"[1, 2, 3, 4]","plan[\"targets\"][:3]":"plan[\"targets\"][:4]",
 "acceptance[\"failed_target\"][\"position\"] == 4":"acceptance[\"failed_target\"][\"position\"] == 5",
 "\"ORIGINAL634_ACCEPTED_PREFIX_TARGET\": 3":"\"ORIGINAL635_ACCEPTED_PREFIX_TARGET\": 4",
 "plan[\"providers\"][0][\"id\"] == \"original633\"":"plan[\"providers\"][0][\"id\"] == \"original634\""
}
numbers={"648":"652","645":"648","313":"317","310":"313","626":"634","627":"635"}
patterns=[re.escape(k) for k in sorted(replacements,key=len,reverse=True)]+[r"(?<![A-Za-z0-9_])"+k+r"(?![A-Za-z0-9_])" for k in numbers]
counts={}
def replace(m):
 key=m.group();counts[key]=counts.get(key,0)+1
 return replacements[key] if key in replacements else numbers[key]
text=re.sub("|".join(patterns),replace,oldtext)
assert 'acceptance["accepted_ordinals"] == [646, 647, 652]' in text
text=text.replace('acceptance["accepted_ordinals"] == [646, 647, 652]','acceptance["accepted_ordinals"] == [649, 650, 651, 652]')
ast.parse(text)
emit("provider/copy_original635_selected317.py",text)
a=oldtext.splitlines(keepends=True);b=text.splitlines(keepends=True);ops=[]
for tag,i,j,k,l in difflib.SequenceMatcher(a=a,b=b,autojunk=False).get_opcodes():
 if tag!="equal":ops.append({"old_start":i,"new_start":k,"before":"".join(a[i:j]),"after":"".join(b[k:l])})
forward=a[:]
for op in reversed(ops):forward[op["old_start"]:op["old_start"]+len(op["before"].splitlines(keepends=True))]=op["after"].splitlines(keepends=True)
inverse=b[:]
for op in reversed(ops):inverse[op["new_start"]:op["new_start"]+len(op["after"].splitlines(keepends=True))]=op["before"].splitlines(keepends=True)
assert "".join(forward)==text and "".join(inverse)==oldtext
put("provider/source_delta.json",{"schema":"p196-native636-provider-complete-exact-delta/v1","status":"UNEXECUTED_CURRENT_SOURCE","baseline":pin(oldtext.encode()),"current":pin(text.encode()),"changes":ops,"whole_forward_exact":True,"whole_inverse_exact":True,"simultaneous_context_replacements":counts,"accepted_ordinal_list_explicitly_rebound":[649,650,651,652],"actual_historical_runtime_suffix_preserved":runtime["archive_suffix"],"subject_import_or_execution":False})
print(json.dumps({"provider":pin(text.encode()),"spec":specpin,"hunks":len(ops),"input_files":len(spec["input_pins"]),"subject_execution":False},indent=2))
