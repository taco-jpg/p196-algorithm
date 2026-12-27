function finalizeThirdColumn50Gate(core,meta,artifacts,H,verify) {
 const J=x=>JSON.stringify(x,null,2)+"\n",copy=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>H.canon(a)===H.canon(b),F={...core.files},R=copy(core.rows);
 const put=(p,s)=>{F[p]=s;R[p]={path:p,mode:"100644",...H.pins(s)};};
 const cfg=meta.config,code=["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","original49/run_gate.py"];
 put("AUTHOR_BASELINE_BINDINGS.json",J({schema:1,config:cfg,claim:meta.claim,baseRows:meta.baseRows,sourceRows:meta.sourceRows,custodyRows:meta.custodyRows,
  coverage:{baseline_complete_identities:2062,current_baseline_critical_whole_bodies:16,source_and_review_complete_identities:102,current_source_review_whole_texts:20,selected_custody_complete_identities:17,current_custody_whole_texts:16,object_binary_fresh_read_by_this_author:false,
   qualification:"Complete saved immutable current critical text bytes are authenticated. Other baseline/source bodies and the original Fourteen binary use exact Git/size/SHA/mode identities plus genuine earlier full-read and native-admission authority; no fresh reading of every inherited body or binary is claimed."},
  execution:{controller:0,helper:0,AST:0,Lean:0,replay:0,model:0,original_provider:0,ref:0}}));
 put("AUTHOR_CORE_BUILDER.js",artifacts.coreBuilder);put("AUTHORITY_ADAPTER.py.txt",artifacts.authorityCode);put("AUTHOR_FINALIZER.js",artifacts.finalizer);put("AUTHOR_DATA_CHECKER.js",artifacts.checker);put("AUTHOR_HASH_HELPERS.js",artifacts.helpers);
 put("AUTHOR_PREPARATION_HISTORY.json",J({schema:1,status:"DATA_ONLY_AUTHOR_HISTORY",early:artifacts.early,observations:artifacts.observations,checker_development:artifacts.checkerHistory,current_native_acceptance:null,
  independence:"Root authored the new ThirdColumn source. Audit genuinely reviewed its source; Cap authors current controls. Current independent controls must be supplied by a separately assigned reviewer.",
  preserved_originals:"Original accepted Fourteen and all2062 original49 packet bodies remain exact. All original historical failures, unknown runtime fields, source-only pending labels and native receipts are retained.",
  execution:{controller:0,helper:0,AST:0,Lean:0,replay:0,model:0,original_provider:0,ref:0}}));
 put("BUILD_INPUT_LOCATORS.json",artifacts.inputLocators);
 put("author_history/FIRST_DATA_CHECKER.js",artifacts.firstChecker);
 put("author_history/FIRST_DATA_CHECKS.json",artifacts.firstReport);
 for(const p of ["CONTROL_REVIEW_REQUIREMENTS.json","AUTHOR_DATA_CHECKS.json","AUTHOR_DATA_INPUT_RECIPE.json","OUTPUT_AND_PRESERVATION_POLICY.json","PIN_EXPORT_DATA_MODEL.json","CHANGE_INVENTORY.json","SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json"])put(p,"{}\n");
 put("DATA_REPRODUCTION.md",[
 "# ThirdColumn50 inactive gate DATA reproduction","",
 "Fetch exactly AUTHOR_DATA_INPUT_RECIPE.json current_files from this immutable candidate, preserving UTF-8 bytes. Construct the files object in the recorded insertion order: gate_pins.json first, then the explicit sorted remaining paths. No aliases or absent author-cache paths are needed.","",
 "Load AUTHOR_HASH_HELPERS.js as ordinary JavaScript DATA functions and AUTHOR_DATA_CHECKER.js. Call verifyThirdColumn50Gate(files,H), H={pins,canon,treeFromFiles}. Compare the entire returned report with AUTHOR_DATA_CHECKS.json. This executes no Python, controller, project helper, Lean, replay, original provider or finite model.","",
 "All2062 original49 bodies are retained beneath original49; the102 current source/review bodies beneath source_current; all17 original selected-custody bodies beneath selected_custody. Their original complete identities are in AUTHOR_BASELINE_BINDINGS.json and exact graft maps. The required current text bodies are read in full. Other inherited bytes and the original binary are explicitly authenticated reuse, not claimed new complete binary reads.","",
 "SOURCE_MANIFEST.json and BODY_BINDINGS.json share the complete current map excluding themselves and gate_pins.json. The checker derives those three identities from actual supplied bytes. Pins include every current body except gate_pins.json; current approval excludes only INDEPENDENT_CONTROL_REVIEW.json.","",
 "AUTHOR_CORE_BUILDER.js exports buildThirdColumnCore(I,H). AUTHOR_FINALIZER.js exports finalizeThirdColumn50Gate(core,meta,artifacts,H,verify). Exact builder input locators and snapshots are frozen separately. Finalization repeats only the DATA checker after self-map/report regeneration and demands exact stability.","",
 "The historical ThirdColumn source-freeze pending Fourteen label remains unchanged. Current DEPENDENCY_ADMISSION_RESOLUTION binds genuine3da1 admission and the original raw object; all50 accepted modules restore without proof execution. Only the new ThirdColumn module has three prospective proof stages.","",
 "Root alone verifies the live task/fence and unused route, supplies genuine current control approval, performs the bounded activation delta and acquires any new original. This packet is disabled."
 ].join("\n")+"\n");
 const N=Object.keys(R).length;
 const omissions=Object.values(R).filter(r=>r.path.endsWith(".olean")).sort((a,b)=>a.path.localeCompare(b.path));
 if(omissions.length!==3)throw Error("Expected exactly three retained historical objects");
 const sourceModule=core.target.module,relative=sourceModule.replaceAll(".","/"),prefix="r64-fourteen-third-column-native/";
 const projected=["r64-fourteen-third-column-bootstrap.log",prefix+"objects/"+relative+".olean",prefix+"lean/"+relative+".lean",prefix+"lean/Audits/"+sourceModule.split(".").pop()+".lean",...["compile.log","official_replay.log","imported_audit.log"].map(s=>prefix+"evidence/"+sourceModule.split(".").pop()+"."+s),prefix+"evidence/run.json","r64-fourteen-third-column-native-export-manifest.json"];
 put("OUTPUT_AND_PRESERVATION_POLICY.json",J({schema:1,status:"REVIEWED_BOUNDARY_PROPOSED_OUTPUT_ONLY",native_prefix:prefix,bootstrap_prefix:"r64-fourteen-third-column-bootstrap/",archive_name:"r64-fourteen-third-column-native-evidence.zip",
  upload_artifact_label:"f86-fourteen-third-column-"+String.fromCharCode(36)+"{{ github.run_id }}-"+String.fromCharCode(36)+"{{ github.run_attempt }}",
  exact_new_object_paths:[projected[1]],post_seal_projection_paths:projected,source_projection:{path:projected[2],bytes:core.target.source_bytes,sha256:core.target.source_sha256},audit_projection:{path:projected[3],bytes:core.target.audit_bytes,sha256:core.target.audit_sha256},
  per_file_projection_bytes:16777216,total_projection_bytes:16777216,old_objects_omitted_only_from_future_export:omissions.map(r=>({packet_path:r.path,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode,reason:"not_the_new_object",pin_and_provider_validation_required:true})),
  accepted_proof_reexecution:0,archive_custody_claimed:false,current_source_native_acceptance:null,
  qualification:"The unchanged exporter omits retained historical .olean files only from prospective evidence ZIP. All three remain present in the pinned operative bootstrap and are authenticated by their exact existing providers. The complete packet itself has no omitted input."}));
 const exported=new Set(Object.keys(R).filter(p=>p!=="gate_pins.json"&&!p.endsWith(".olean"))),pinPaths=Object.keys(R).filter(p=>p!=="gate_pins.json").sort(),missing=pinPaths.filter(p=>!exported.has(p));
 const originMap={};for(const [prefix,rs]of [["original49/",meta.baseRows],["source_current/",meta.sourceRows],["selected_custody/",meta.custodyRows]])for(const r of rs)originMap[prefix+r.path]=r;
 let present=0,absent=0,ok=true;for(const p of pinPaths){const row=R[p];if(p.endsWith(".olean")){absent++;ok=ok&&!exported.has(p)&&originMap[p]&&originMap[p].sha256===row.sha256;}else{present++;ok=ok&&exported.has(p);}}
 if(!ok||absent!==3)throw Error("Translated pin/export DATA loop failed");
 put("PIN_EXPORT_DATA_MODEL.json",J({schema:1,status:"TRANSLATED_DATA_PIN_EXPORT_MODEL",all_pin_rows_checked:pinPaths.length,present_pin_rows:present,omitted_pin_rows:absent,omitted_paths:omissions.map(r=>r.path).sort(),naive_missing_lookups:missing,corrected_loop_passed:true,archive_execution:0,native_execution:0,meaning:"Executed the finite DATA path/pin preservation loop only. This is not a mathematical model or a claim that a new archive exists. Future custody must compare all operative pins to the authenticated bootstrap and check each exact historical omission explicitly."}));
 put("CHANGE_INVENTORY.json",J({schema:1,status:"NEW_ISOLATED_INACTIVE_PACKET",current_files:N,source_proof_edits:0,audit_edits:0,accepted49_record_edits:0,
  grafts:[{prefix:"original49",commit:cfg.baseline,root:cfg.baseline_root,tree:cfg.baseline_packet,files:2062},{prefix:"source_current",commit:cfg.source_review,root:cfg.source_root,tree:cfg.source_packet,files:102},{prefix:"selected_custody",commit:cfg.custody,root:cfg.custody_root,tree:cfg.custody_packet,files:17}],
  new_top_level_paths:Object.keys(R).filter(p=>!p.startsWith("original49/")&&!p.startsWith("source_current/")&&!p.startsWith("selected_custody/")).sort(),
  explicit_executable_delta:{controller_groups:7,workflow_groups:9,config_non_file_groups:15},
  old_packet_paths_modified:0,old_packet_paths_deleted:0,original_native3921_helpers_runtime_limits_unchanged:true}));
 const requirements={schema:1,required_status:core.requiredStatus,scope:cfg.scope,limits:core.pins.limits,current_file_count:N,pin_count:N-1,immutable_approval_count:N-2,code_files:code,approved_code_sha256:Object.fromEntries(code.map(p=>[p,R[p].sha256])),
  review_descriptor_keys:["file","sha256"],complete_approved_input_map_excludes_only:"INDEPENDENT_CONTROL_REVIEW.json",approved_handoff_file:"ACCEPTED50_HANDOFF.json",
  baseline:{commit:cfg.baseline,root:cfg.baseline_root,tree:cfg.baseline_tree,packet_tree:cfg.baseline_packet,files:2062,genuine_control_review:"a0038d8ebc98c28df799ff3dc0d99317bf7ff1cd"},
  current_source_review:cfg.source_review,accepted_fourteen_root_admission:cfg.acceptance,current_task:meta.claim.task,inverse_groups:{controller:7,workflow:9,config_non_file:15},author_recipe:"AUTHOR_DATA_INPUT_RECIPE.json",
  requirements:[
   "Read complete current controller/workflow, actual source-review schema and all7/9 whole inverse groups; current native3921 unit, all three helpers, runtime and limits must remain exact.",
   "Authenticate all2062 preserved original49 bodies, genuine a0038 approval,102 source/review bodies and17 selected original-custody bodies by exact Git/size/SHA/mode.",
   "Check exact49 original import/provider/unknown/runtime records unchanged, and only admitted Fourteen appended as50th accepted input using genuine3da1, original45fb source/object/audit and real three-stage receipt.",
   "Preserve original Fourteen/Twelve failure history, selected-custody-only qualification, old source-freeze pending labels, and explicit new admission resolution. No prior approval is current control approval.",
   "Consume real b568 PASS_UNCOMPILED scope1/1 schema and full17/14/five source/literal audit types, exact35489-byte source and6460-byte audit, retained12 support and no extra premise.",
   "Verify51-node/87-project/5-Std closure and all50 inputs restored without compilation/replay. Only ThirdColumn new target may execute three sequential native stages with stop-first-failure.",
   "Check strict genuine task/fence1, disabled state, first-push route, complete immutable map, five code hashes, and exactly two-key current review descriptor.",
   "Verify all input-root/source/object/link/mode/runtime5151 failures propagate, original same-object replay/full audit behavior and8GiB/1200CPU+wall/1CPU/64MiB stack limits.",
   "Check all nine post-seal projection paths and current source/audit sizes/hashes, same16MiB projection limits, exact upload artifact label and always-preserved failure diagnostics.",
   "Execute only the translated DATA pin/export path model: all operative pins checked against bootstrap; exactly three pinned old objects omitted only from future export, with exact origins and no reacquisition.",
   "Reproduce exact AUTHOR_DATA_CHECKS.json with the recipe's deterministic insertion order and distinguish complete current text reads from authenticated inherited/binary reuse.",
   "No controller/helper/AST/Lean/replay/model/original provider/ref invocation by reviewer. Root alone finalizes after complete immutable readbacks and live claim/unused route checks."
  ]};
 put("CONTROL_REVIEW_REQUIREMENTS.json",J(requirements));
 const recipePaths=["gate_pins.json",...Object.keys(F).filter(p=>p!=="gate_pins.json").sort()];
 if(recipePaths.some(p=>!R[p]))throw Error("Absent recipe path");
 put("AUTHOR_DATA_INPUT_RECIPE.json",J({schema:1,checker:"AUTHOR_DATA_CHECKER.js",entrypoint:"verifyThirdColumn50Gate(files,H)",helpers:"AUTHOR_HASH_HELPERS.js",helper_exports:["pins","canon","treeFromFiles"],current_files:recipePaths,input_order:"gate_pins.json first; then exactly the explicit sorted current_files paths.",expected_report:"AUTHOR_DATA_CHECKS.json",data_only:true,controller_helper_or_proof_execution:false,
  authenticated_grafts:{baseline:2062,source_and_review:102,selected_custody:17},qualification:"All listed current text bodies are required in full. Other immutable graft bodies and original binary object are explicit authenticated reuse with separate genuine authority."}));
 const excluded=["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json"];
 function regenerate(){const rows=Object.values(R).filter(r=>!excluded.includes(r.path)).sort((a,b)=>a.path.localeCompare(b.path)),map={schema:1,status:"COMPLETE_CURRENT_BODY_BINDINGS_EXCLUDING_THREE_SELF_BODIES",excluded,rows};put("SOURCE_MANIFEST.json",J(map));put("BODY_BINDINGS.json",J(map));const p=copy(core.pins);p.files=Object.fromEntries(Object.keys(R).filter(p=>p!=="gate_pins.json").sort().map(p=>[p,R[p].sha256]));p.control_review={file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:p.files["INDEPENDENT_CONTROL_REVIEW.json"]};put("gate_pins.json",J(p));}
 const inputs=()=>Object.fromEntries(recipePaths.map(p=>[p,F[p]]));
 regenerate();let input=inputs(),report=verify(input,H);
 if(report.failed.length)return{files:F,rows:R,report,stable:false,recipe:recipePaths};
 put("AUTHOR_DATA_CHECKS.json",J(report));regenerate();input=inputs();const repeated=verify(input,H);
 if(!eq(report,repeated))throw Error("Exact DATA report changed after report/maps regeneration");
 if(N!==Object.keys(R).length)throw Error("Final path count changed");
 return{files:F,rows:R,report:repeated,stable:true,recipe:recipePaths,packet_tree:H.treeFromFiles(Object.values(R)).sha,total_bytes:Object.values(R).reduce((n,r)=>n+r.bytes,0),counts:{files:N,pins:N-1,immutable:N-2,code:5}};
}
