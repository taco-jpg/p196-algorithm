function finalizeRepairedFiveGate(core,meta,basefiles,artifacts,H,verify) {
 const J=x=>JSON.stringify(x,null,2)+"\n",cp=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>H.canon(a)===H.canon(b);
 const F={...core.files},R=cp(core.rows),base=Object.fromEntries(meta.baseRows.map(r=>[r.path,r])),prior=core.prior_prefix;
 const put=(path,text)=>{const p=H.pins(text),old=base[path];if(old&&old.sha256!==p.sha256&&!R[prior+path]){R[prior+path]={...old,path:prior+path};if(basefiles[path]!==undefined)F[prior+path]=basefiles[path];}F[path]=text;R[path]={path,mode:"100644",...p};};
 const oldRequirements=JSON.parse(basefiles["CONTROL_REVIEW_REQUIREMENTS.json"]);
 const metadata={schema:1,config:meta.config,claim:meta.claim,baseRows:meta.baseRows,repairRows:meta.repairRows,failureRows:meta.failureRows,
  authentication:{baseline:"Actual original saved Git tree and complete operative pins; complete current critical bodies recovered, inherited unchanged bodies explicitly reused under genuine prior review.",
  repair:"Complete 135-body source-plus-genuine-review packet with exact subtree; repaired source candidate d9e136 and current review bb9d.",
  failure:"Complete 25-body original selected-failure custody; LOG1 spent, ART0 unacquired. No original acquisition by preparation."},
  execution:{controller:0,helper:0,AST:0,Lean:0,replay:0,model:0,original_provider:0,ref:0}};
 put("AUTHOR_BASELINE_BINDINGS.json",J(metadata));
 put("AUTHOR_PACKET_BUILDER.js",artifacts.coreBuilder);
 put("AUTHOR_FINALIZER.js",artifacts.finalizer);
 put("AUTHOR_DATA_CHECKER.js",artifacts.checker);
 put("AUTHOR_HASH_HELPERS.js",artifacts.helpers);
 const history={schema:1,status:"DATA_ONLY_AUTHOR_PREPARATION_HISTORY",baseline:meta.config.baseline,current_source_candidate:meta.config.source_candidate,genuine_source_review:meta.config.source_review,
  prior_genuine_controls:meta.config.baseline_review,early_checkpoint:artifacts.early,
  source_repair_scope:[4,4,0,3,3],same47_manifest_and_runtime:true,original_failure_preserved:true,
  observations:artifacts.observations,execution:metadata.execution,
  no_claims:["No local filesystem/AST/helper/controller/Lean/model execution.","No native acceptance of any repaired new target.","No old original endpoint reacquisition.","No active ref/workflow or current independent control approval."],
  source_review_roles:"Current control author also independently reviewed Uniform's repaired sources; Audit or Root owns independent current controls."};
 put("AUTHOR_PREPARATION_HISTORY.json",J(history));
 for(const p of ["AUTHOR_DATA_CHECKS.json","AUTHOR_DATA_INPUT_RECIPE.json","BASELINE47_PRESERVATION.json","CHANGE_INVENTORY.json","PIN_EXPORT_DATA_MODEL.json","CONTROL_REVIEW_REQUIREMENTS.json","SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json"])put(p,"{}\n");
 put("DATA_REPRODUCTION.md",[
 "# Repaired five-target inactive gate: DATA reproduction","",
 "Read AUTHOR_DATA_INPUT_RECIPE.json and fetch exactly its ordered current_files from this immutable packet. Preserve UTF-8 bodies without normalization. gate_pins.json is first; remaining names use explicit lexical order. The recipe is not a controller invocation.",
 "","Load AUTHOR_HASH_HELPERS.js and AUTHOR_DATA_CHECKER.js as ordinary JavaScript DATA functions. Call verifyRepairedFiveGate(files, H), with H = {pins, canon, treeFromFiles}. No Python/project helper/controller/Lean/model is invoked. Compare the complete returned object to AUTHOR_DATA_CHECKS.json.",
 "","AUTHOR_BASELINE_BINDINGS.json carries authenticated original2288, reviewed repair135 and failed-original25 complete identities. SOURCE_MANIFEST.json and BODY_BINDINGS.json list every current body except their two self-bodies and gate_pins.json; the checker derives those three identities from the actual supplied bytes. Other current bytes must either be supplied in full or exactly reuse one of those authenticated origins.",
 "","AUTHOR_PACKET_BUILDER.js exports buildRepairedFiveCore(I,H). Its inputs are described by BUILD_INPUT_LOCATORS in the early preparation checkpoint. AUTHOR_FINALIZER.js exports finalizeRepairedFiveGate(core,meta,basefiles,artifacts,H,verify). artifacts contains these exact author scripts, hash helper, early locator, and preserved observations. Finalization runs only this DATA checker twice and demands a stable exact report after report/map/pin regeneration.",
 "","The actual inactive packet has not run controller preflight, --check, native proof stages, or original providers. Root alone binds genuine current control approval, checks live task/fence and unused route, and performs the separately reviewed activation."
 ].join("\n")+"\n");
 const N=Object.keys(R).length;
 const preservation=meta.baseRows.map(old=>{const same=R[old.path]&&["mode","bytes","sha256","git_blob_sha1"].every(k=>R[old.path][k]===old[k]);return{...old,preserved_path:same?old.path:prior+old.path,preservation:same?"unchanged_current_path":"exact_retained_failed_original"};});
 for(const r of preservation){const p=R[r.preserved_path];if(!p||["mode","bytes","sha256","git_blob_sha1"].some(k=>p[k]!==r[k]))throw Error("Lost baseline "+r.path);}
 put("BASELINE47_PRESERVATION.json",J({schema:1,baseline:meta.config.baseline,baseline_root:meta.config.baseline_root,baseline_packet_tree:meta.config.baseline_packet,
  original_files:2288,unchanged_files:preservation.filter(r=>r.preserved_path===r.path).length,retained_overwritten_files:preservation.filter(r=>r.preserved_path!==r.path).length,
  all_original_bodies_retained:true,rows:preservation}));
 const changed=meta.baseRows.filter(r=>R[r.path].sha256!==r.sha256).map(r=>({path:r.path,original:{bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode},preserved_path:prior+r.path}));
 const added=Object.keys(R).filter(p=>!base[p]).sort();
 put("CHANGE_INVENTORY.json",J({schema:1,status:"EXPLICIT_BASELINE_RELATIVE_CURRENT_DELTA",baseline:meta.config.baseline,original_files:2288,current_files:N,
  modified_count:changed.length,added_count:added.length,deleted_count:0,modified:changed,added,
  executable_groups:{controller:8,workflow:6,config_non_file:11},proof_source_groups:[4,4,0,3,3],helpers_native_limits_and_accepted_manifest_unchanged:true,
  whole_current_identities:"SOURCE_MANIFEST.json and BODY_BINDINGS.json, with their three self-pins derived by AUTHOR_DATA_CHECKER.js."}));
 const om=JSON.parse(basefiles["OUTPUT_AND_PRESERVATION_POLICY.json"]).old_objects_omitted_only_from_future_export.map(r=>r.packet_path).sort();
 const pinPaths=Object.keys(R).filter(p=>p!=="gate_pins.json").sort(),exported=new Set(pinPaths.filter(p=>!om.includes(p)));
 const misses=pinPaths.filter(p=>!exported.has(p));
 if(!eq(misses,om))throw Error("Export omissions differ");
 let present=0,absent=0,loop=true;for(const p of pinPaths){if(om.includes(p)){absent++;loop&&=!exported.has(p)&&!!base[p]&&R[p].sha256===base[p].sha256;}else{present++;loop&&=exported.has(p)&&!!R[p];}}
 if(!loop)throw Error("DATA pin/export loop failed");
 put("PIN_EXPORT_DATA_MODEL.json",J({schema:1,status:"TRANSLATED_DATA_PIN_EXPORT_MODEL",all_pin_rows_checked:pinPaths.length,present_pin_rows:present,omitted_pin_rows:absent,
  omitted_paths:om,naive_missing_lookups:misses,corrected_loop_passed:true,archive_execution:0,native_execution:0,
  meaning:"Executed only the DATA model of the actual pin/export path rule. All four admitted historical objects remain pinned and restored, while the unchanged future exporter omits them. No archive is claimed to exist."}));
 const requirements={...cp(oldRequirements),required_approval_status:core.status,scope:meta.config.scope,
  required:[
   "Read complete current controller/workflow and all8/6 forward+inverse groups; verify unchanged3921 native unit and full main/restoration spans.",
   "Authenticate all47 accepted records/providers/source/object/mode/runtime identities and genuine ZeroTail737e admission; preserve original46 and historical source-chain bodies.",
   "Bind all five actual current bb9d source receipts at d9e136, their real new_modules scope schema, original17/14/five complete source/audit types, and unchanged five literal audits.",
   "Verify graph52nodes/88project/5Std and exact sequential47/5/5/15 stop-first-failure scope with cumulative object retention and no accepted proof recompilation/replay.",
   "Verify strict first-push/new dedicated task/fence1/disabled pins/fresh route, unchanged runtime5151/resource/mode failure propagation.",
   "Check all33 sealed projection paths, actual four changed source byte/hash pairs, five audits, unchanged16MiB projection bounds and retained internal upload label.",
   "Authenticate all2288 original failed-gate bodies via same path or explicit prior/failed_seven_first retention, complete repair135 and selected-failure25 grafts.",
   "Check all11 non-file config inverses, current full immutable/body maps,17 code pins, exact two-key review descriptor, actual pin/export DATA model and four historical omitted objects.",
   "Preserve original failure run51985392957 LOG1/ART0 and no new object/replay/audit; this candidate has no native attempt and no current independent approval."
  ],current_file_count:N,pin_count:N-1,immutable_approval_count:N-2,fence_snapshot:1,author_data_recipe:"AUTHOR_DATA_INPUT_RECIPE.json",
  approved_code_sha256:Object.fromEntries(oldRequirements.approved_code_files.map(p=>[p,R[p].sha256])),
  inverse_groups:{controller:8,workflow:6,config_non_file:11},
  current_source_review:{commit:meta.config.source_review,candidate:meta.config.source_candidate,actual_schema:1,per_target_scope:{new_modules:1,endpoints:1},actual_check_count:2141},
  history_qualification:"Original source reviews and failed f2 gate remain historical exact bytes. The current native task is a distinct genuine Root64 task at fence1; no old approval is reused as current approval."};
 requirements.roles.current_control_reviewer="root/audit_existing or separately assigned independent reviewer";
 put("CONTROL_REVIEW_REQUIREMENTS.json",J(requirements));
 const needed=new Set([...Object.keys(F),...Object.keys(basefiles),"original_failure/ROOT_NATIVE_FAILURE.json"]);
 needed.add(prior+"gate_pins.json");
 const recipePaths=["gate_pins.json",...[...needed].filter(p=>p!=="gate_pins.json").sort()];
 for(const p of recipePaths)if(!R[p])throw Error("Recipe has absent path "+p);
 put("AUTHOR_DATA_INPUT_RECIPE.json",J({schema:1,checker:"AUTHOR_DATA_CHECKER.js",entrypoint:"verifyRepairedFiveGate(files,H)",
  helpers:"AUTHOR_HASH_HELPERS.js",helper_exports:["pins","canon","treeFromFiles"],current_files:recipePaths,
  input_order:"gate_pins.json first, followed by the explicit sorted current_files entries. No other body-map aliases are required.",
  body_identity_authority:"SOURCE_MANIFEST.json/BODY_BINDINGS.json and operative gate_pins.json",
  expected_report:"AUTHOR_DATA_CHECKS.json",data_only:true,controller_helper_or_proof_execution:false,
  original_whole_body_reuse:2288,repair_source_whole_bindings:135,original_failure_whole_bindings:25,
  qualification:"The recipe supplies complete current critical/new text bodies. Authenticated unchanged inherited bytes are reused by exact source/body/Git/mode identities, without a claim of fresh reading every inherited body in this preparation."}));
 const excluded=["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json"];
 const regenerate=()=>{const rows=Object.values(R).filter(r=>!excluded.includes(r.path)).sort((a,b)=>a.path.localeCompare(b.path));
  const map={schema:1,status:"COMPLETE_CURRENT_BODY_BINDINGS_EXCLUDING_THREE_SELF_BODIES",excluded,rows};
  put("SOURCE_MANIFEST.json",J(map));put("BODY_BINDINGS.json",J(map));
  const pins=cp(core.pins);pins.files=Object.fromEntries(Object.keys(R).filter(p=>p!=="gate_pins.json").sort().map(p=>[p,R[p].sha256]));
  pins.control_review={file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:pins.files["INDEPENDENT_CONTROL_REVIEW.json"]};
  put("gate_pins.json",J(pins));
 };
 const makeInput=()=>{const input={};for(const p of recipePaths){let s=F[p];if(s===undefined)s=basefiles[p];if(s===undefined&&p==="original_failure/ROOT_NATIVE_FAILURE.json")s=artifacts.failureReceipt;if(s===undefined)throw Error("Missing complete DATA input "+p);input[p]=s;}return input;};
 regenerate();let inputs=makeInput(),report=verify(inputs,H);if(report.failed.length) return{files:F,rows:R,inputs,report,stable:false,recipe:recipePaths};
 put("AUTHOR_DATA_CHECKS.json",J(report));regenerate();inputs=makeInput();const repeated=verify(inputs,H);
 if(!eq(report,repeated))throw Error("Author report changed after exact self-map regeneration");
 if(Object.keys(R).length!==N)throw Error("Unexpected final path count");
 return{files:F,rows:R,inputs,report:repeated,stable:true,recipe:recipePaths,packet_tree:H.treeFromFiles(Object.values(R)).sha,
  total_bytes:Object.values(R).reduce((n,r)=>n+r.bytes,0),modified:changed.map(r=>r.path),added,counts:{files:N,pins:N-1,immutable:N-2,code:17}};
}
