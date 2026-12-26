function finalizeAliasPacket(I,H){
 const json=x=>JSON.stringify(x,null,2)+"\n",fp=H.fingerprint,baseRows=I.baseRows,baseIndex=new Map(baseRows.map(r=>[r.path,r]));
 const authored={...I.authoredFiles},pins=JSON.parse(JSON.stringify(I.pinsShell)),prefix="prior/alias_failed_f4/";
 const mapExclusions=["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"];
 for(const n of ["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","ALIAS_DATA_INPUT_RECIPE.json","ALIAS_METADATA_DELTA.json","ALIAS_CONFIG_DELTA.json","ACTUAL_F4_BASELINE_PRESERVATION.json","PIN_EXPORT_DATA_MODEL.json"])if(!(n in authored))authored[n]="{}\n";
 if(!authored["ALIAS_DATA_CHECKS.json"])authored["ALIAS_DATA_CHECKS.json"]=json({schema:1,status:"PASS",checks:[],check_count:0,failed:[],preparation_placeholder:true});
 const rows=new Map(baseRows.map(r=>[r.path,{...r}])),files={...I.baseFiles};
 for(const graft of I.grafts){for(const r of graft.rows){const path=graft.prefix+r.path;if(rows.has(path))throw Error("graft collision "+path);rows.set(path,{...r,path});if(graft.files[r.path]!==undefined)files[path]=graft.files[r.path];}}
 const replaced=[];
 for(const[path,body]of Object.entries(authored)){const old=baseIndex.get(path);if(old&&fp(body).git_blob_sha1!==old.git_blob_sha1){const archive=prefix+path;if(rows.has(archive))throw Error("archive collision "+archive);rows.set(archive,{...old,path:archive});if(I.baseFiles[path]===undefined)throw Error("overwritten full body unavailable "+path);files[archive]=I.baseFiles[path];replaced.push(path);}rows.set(path,{path,...fp(body)});files[path]=body;}
 const rowList=()=>[...rows.values()].sort((a,b)=>a.path.localeCompare(b.path));
 const put=(path,body)=>{files[path]=body;authored[path]=body;rows.set(path,{path,...fp(body)});};
 const preserve=baseRows.map(r=>({original_path:r.path,current_path:replaced.includes(r.path)?prefix+r.path:r.path,mode:r.mode,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1}));
 put("ACTUAL_F4_BASELINE_PRESERVATION.json",json({schema:1,baseline_commit:I.cfg.base_commit,baseline_root:I.cfg.base_root,baseline_packet_tree:"0cfc15eea26453d1d7e75b51c803b4e65de948d9",baseline_file_count:2824,preserved_unchanged:2824-replaced.length,preserved_exact_archived:replaced.length,files:preserve}));
 pins.control_review.sha256=fp(files["INDEPENDENT_CONTROL_REVIEW.json"]).sha256;
 const before=JSON.parse(I.baseFiles["gate_pins.json"]);delete before.files;
 const after=JSON.parse(JSON.stringify(pins));delete after.files;
 const keys=[...new Set([...Object.keys(before),...Object.keys(after)])].sort();
 const groups=keys.filter(k=>H.canon(before[k])!==H.canon(after[k])).map(k=>({field:k,before:before[k],after:after[k]}));
 const restored=JSON.parse(JSON.stringify(after));for(const g of groups)restored[g.field]=g.before;
 if(H.canon(restored)!==H.canon(before))throw Error("config inverse");
 put("ALIAS_CONFIG_DELTA.json",json({schema:1,status:"EXACT_NON_FILE_CONFIG_FORWARD_AND_INVERSE",baseline_commit:I.cfg.base_commit,before,after,groups,whole_inverse_exact:true,files_map_rule:"Current complete pin map is separately checked against every actual row; all overwritten baseline bodies are archived exactly."}));
 const req=JSON.parse(files["CONTROL_REVIEW_REQUIREMENTS.json"]);
 req.current_file_count=rows.size;req.pin_count=rows.size-1;req.immutable_approval_count=rows.size-2;req.inverse_groups.config_non_file=groups.length;
 put("CONTROL_REVIEW_REQUIREMENTS.json",json(req));
 const omitted=rowList().filter(r=>r.path!=="gate_pins.json"&&r.path.endsWith(".olean")).map(r=>r.path);
 put("PIN_EXPORT_DATA_MODEL.json",json({schema:1,status:"TRANSLATED_DATA_PIN_EXPORT_PATH_RULE_ONLY",all_pin_rows_checked:rows.size-1,present_pin_rows:rows.size-1-omitted.length,omitted_pin_rows:omitted.length,omitted_paths:omitted,bootstrap_files:rows.size,archive_execution:0,native_execution:0,physical_import_roots_exported:false,runtime_binary_archive_exported:false,meaning:"Only the unchanged exact string path rule is evaluated. Existing accepted .olean bootstrap copies are intentionally omitted from the exported archive. No prospective archive or native outcome is asserted."}));
 put("ALIAS_METADATA_DELTA.json",json({schema:1,status:"COMPLETE_CURRENT_PATH_DELTA_WITH_EXACT_ORIGINAL_BODIES",baseline_commit:I.cfg.base_commit,baseline_packet_tree:"0cfc15eea26453d1d7e75b51c803b4e65de948d9",modified_paths:replaced.slice().sort(),added_paths:rowList().filter(r=>!baseIndex.has(r.path)).map(r=>r.path),deleted_paths:[],archive_prefix:prefix,all_originals_recoverable:true,whole_current_bindings:"BODY_BINDINGS.json",whole_original_bindings:"ACTUAL_F4_BASELINE_ROWS.json",preservation_map:"ACTUAL_F4_BASELINE_PRESERVATION.json",current_controller_delta:"ALIAS_CONTROLLER_DELTA.json",current_workflow_delta:"ALIAS_WORKFLOW_DELTA.json",current_config_delta:"ALIAS_CONFIG_DELTA.json"}));
 const textPaths=Object.keys(files).sort();const ordered=["gate_pins.json",...textPaths.filter(p=>p!=="gate_pins.json")];
 put("ALIAS_DATA_INPUT_RECIPE.json",json({schema:1,status:"EXACT_PURE_DATA_ONLY_RECIPE",entrypoint:"ALIAS_DATA_CHECKER.js",hash_helpers:"ALIAS_AUTHOR_HASH_HELPERS.js",call:"verifyAliasRepair48Gate({files,rows},H)",argument_shape:{files:"Complete UTF8 strings for every ordered whole_text_path; preserve exact LF and bytes.",rows:"All actual final regular Git rows as path/mode/bytes/git_blob_sha1 plus SHA256 from operative pins; gate_pins SHA256 from its whole body."},whole_text_paths:ordered,whole_text_count:ordered.length,row_order:"path.localeCompare; checker normalizes its own data traversal",current_full_file_count:rows.size,body_reuse:"The remaining unchanged inherited identities reuse genuine f4 controls and actual baseline Git rows; no fresh whole reading of every historical body is claimed.",project_code_execution:false,original_endpoint_requests:0,source_control_roles:"Audit genuinely reviewed source; Audit authored current controls; Cap independently reviews current controls; Root authenticates and solely activates/intakes."}));
 const bound=rowList().filter(r=>!mapExclusions.includes(r.path));
 put("BODY_BINDINGS.json",json({schema:1,status:"EXACT_CURRENT_ALIAS_REPAIR_PACKET_BODIES",root:I.cfg.root,exclusions:mapExclusions,files:bound}));
 put("SOURCE_MANIFEST.json",json({schema:1,status:"EXACT_CURRENT_ALIAS_REPAIR_PACKET_MANIFEST",root:I.cfg.root,exclusions:mapExclusions,files:bound}));
 pins.files=Object.fromEntries(rowList().filter(r=>r.path!=="gate_pins.json").map(r=>[r.path,r.sha256]));
 put("gate_pins.json",json(pins));
 const actualReplaced=rowList().filter(r=>baseIndex.has(r.path)&&r.git_blob_sha1!==baseIndex.get(r.path).git_blob_sha1).map(r=>r.path).sort();
 if(H.canon(actualReplaced)!==H.canon(replaced.slice().sort()))throw Error("replaced-set drift");
 return {files,rows:rowList(),authored,pins,replaced:actualReplaced,added:rowList().filter(r=>!baseIndex.has(r.path)).map(r=>r.path),config_groups:groups.length,recipe:JSON.parse(files["ALIAS_DATA_INPUT_RECIPE.json"])};
}