function checkNewArtifactCustodySource(input, identify) {
  const checks = [], add = (id, pass, detail) => checks.push({id, pass:!!pass, detail});
  const F = input.raws, c = JSON.parse(F["contract.json"]), selection = JSON.parse(F["selection.json"]);
  const scope = JSON.parse(F["reference/preparation_scope.json"]), oldPlan = JSON.parse(F["reference/original_hosted_plan.json"]);
  const python = F["collect_custody.py"], workflow = F["workflow.yml"], parser = F["parse_compact_manifest.js"];
  add("SCOPE-001", c.original.source_commit === scope.original_compile_actual.source_commit, "Original source");
  add("SCOPE-002", JSON.stringify(c.original) === JSON.stringify(scope.original_compile_actual), "Original full tuple");
  add("SCOPE-003", JSON.stringify(c.artifact) === JSON.stringify(scope.artifact_metadata), "Original artifact metadata");
  add("SCOPE-004", JSON.stringify(c.closed_log_scope) === JSON.stringify(scope.old_log_scope), "Spent log scope unchanged");
  add("SCOPE-005", c.artifact.id === 17957670566 && c.artifact.size_in_bytes === 913163051, "Exact artifact");
  add("SCOPE-006", c.artifact.digest === "sha256:22241135f6d0f28ab0e2fca64fe77855f890f0fcfc77e5bc7fc86258dafad667", "Digest");
  add("SCOPE-007", c.actual.recovery_source_commit === null && c.actual.run_id === null && c.actual.job_id === null, "Future tuple null");
  for(const [key,value] of Object.entries(c.actual)) if(typeof value === "number") add("ZERO-ACTUAL-"+key,value===0,key);
  for(const [key,value] of Object.entries(c.prohibited_calls)) add("ZERO-FORBIDDEN-"+key,value===0,key);
  add("SOURCE-001", python.includes('ORIGINAL_SOURCE = "'+c.original.source_commit+'"'), "Collector original source literal");
  add("SOURCE-002", python.includes("ARTIFACT_ID = "+c.artifact.id), "Collector artifact literal");
  add("SOURCE-003", python.includes("ORIGINAL_BYTES = "+c.artifact.size_in_bytes), "Collector exact size literal");
  add("SOURCE-004", python.includes('ORIGINAL_SHA = "'+c.artifact.digest.slice(7)+'"'), "Collector exact digest literal");
  add("SOURCE-005", python.includes('PACKAGE = "'+c.package+'"'), "Collector package literal");
  const requiredSpans = [
    "NEVER_REENTER_ACQUISITION","ROOT_ONCE_RESERVATION_FIELDS","INDEPENDENT_CURRENT_REVIEW_FIELDS",
    "ACTUAL_CANDIDATE_SOLE_PARENT","ONE_SOURCE_RUN_NO_RETRY","ORIGINAL_JOB_METADATA",
    "EXACT_ARTIFACT_METADATA","ORIGINAL_REQUEST_UNUSED","EXACT_ORIGINAL_REDIRECT",
    "REDIRECT_STORAGE_HOST","ARCHIVE_DOWNLOAD_DEADLINE_AFTER_READ","WHOLE_ARCHIVE_IDENTITY",
    "COMPLETE_UNINSPECTED_ORIGINAL","HELD_ARTIFACT_ORIGIN","HELD_RETENTION_MINIMUM",
    "HOLD_BEFORE_SINGLE_DIRECTORY_READ","HELD_RAW_UNCHANGED_BEFORE_ZIP","ZIP_DIRECTORY_BOUND",
    "ZIP_NO_NUL_TRUNCATION","ZIP_DUPLICATE_OR_CASE_ALIAS","ZIP_NONREGULAR_METADATA",
    "SELECTED_MEMBER_REGULAR_SUPPORTED","SELECTED_MEMBER_SIZE_RATIO","SELECTED_ACTUAL_SIZE_AND_CRC",
    "CURRENT_SOURCE_BYTES_FROM_ARCHIVE","IMMUTABLE_BLOB_POST_ONLY","CREATED_GIT_BLOB_IDENTITY",
    "CREATED_BLOB_RAW_READBACK","COMPACT_MANIFEST_BOUND","UNCHANGED_CONTRACT_BETWEEN_PHASES"
  ];
  for(const name of requiredSpans) add("GUARD-"+name,python.includes('"'+name+'"'),"New required source guard present");
  for(const forbidden of ["subprocess","os.system(","importlib","ctypes","pickle","extractall(",".extract(","eval(","exec("])
    add("NO-CALL-"+forbidden,!python.includes(forbidden),"No subject/process/dynamic-loading call");
  add("WRITE-001",python.includes('method == "POST" and parsed.path == API_REPO + "/git/blobs"'),"Only immutable Git write endpoint");
  add("WRITE-002",c.network.ref_writes===0&&c.network.commit_writes===0&&c.network.tree_writes===0,"No mutable repository writes");
  add("WRITE-003",workflow.includes("contents: write")&&workflow.includes("persist-credentials: false"),"Explicit broad platform permission and no persisted checkout credentials");
  add("HOLD-001",workflow.indexOf("id: held")<workflow.indexOf("id: seal")&&workflow.indexOf("id: seal")<workflow.indexOf("id: selection"),"Held upload precedes seal and selection");
  add("HOLD-002",(workflow.match(/retention-days: 30/g)||[]).length===2&&c.held_copy.retention_days===30,"Observed retention policy");
  add("HOLD-003",(workflow.match(/overwrite: false/g)||[]).length===2,"No artifact replacement");
  add("HOLD-004",(workflow.match(/compression-level: 0/g)||[]).length===2,"Opaque raw archive holding");
  add("HOLD-005",workflow.includes("steps.seal.outcome == 'success'"),"Selection seal gate");
  add("HOLD-006",c.held_copy.must_be_provider_verified_before_member_inspection===true,"Mandatory durable held copy");
  add("HOLD-007",c.held_copy.original_archive_is_not_Git_resident===true,"No full archive Git claim");
  const sourceRoles=[...F["reference/original_stdout_producer.py"].matchAll(/^        \('([a-z0-9_]+)', (.+), (ROOT|STAGING|workspace)\),$/gm)].map(m=>({role:m[1],expression:m[2]}));
  add("SELECT-001",sourceRoles.length===23,"Original producer roles extracted as source text only");
  add("SELECT-002",selection.rows.length===38&&selection.member_count===38,"Exact new selection count");
  add("SELECT-003",new Set(selection.rows.map(r=>r.member)).size===38,"No duplicate member names");
  add("SELECT-004",new Set(selection.rows.map(r=>r.role)).size===38,"No duplicate roles");
  add("SELECT-005",selection.rows.filter(r=>r.required).length===7,"Required static source roles");
  add("SELECT-006",JSON.stringify(selection.rows.slice(0,23).map(r=>r.role))===JSON.stringify(sourceRoles.map(r=>r.role)),"Original 23 ordered roles preserved");
  add("SELECT-007",JSON.stringify(c.selection_roles)===JSON.stringify(selection.rows.map(r=>r.role)),"Contract order exact");
  const roots = [selection.original_workspace+"/reproduction/actual196_profile_factored_numeric_correspondence_41ada/",
    "/workspace/scratch/41adaf5a294f/profile_factored_numeric_correspondence/lookup_key_meaning_repair6_compile/",
    "/tmp/p196_profile_factored_numeric_correspondence_lookup_key_meaning_repair6_compile_staging/",
    "/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileFactoredNumericCorrespondence.",
    selection.original_workspace+"/.github/workflows/"];
  for(let i=0;i<selection.rows.length;i++) {
    const r=selection.rows[i];
    add("ROW-"+i+"-NAME",r.member===r.original_absolute_path.slice(1)&&r.original_absolute_path.startsWith("/"),r.role);
    add("ROW-"+i+"-SAFE",!r.member.startsWith("/")&&!r.member.split("/").some(p=>p===""||p==="."||p==="..")&&!r.member.includes("\\"),r.role);
    add("ROW-"+i+"-UPLOAD",roots.some(root=>r.original_absolute_path.startsWith(root)),r.role+" covered by a current upload root");
    add("ROW-"+i+"-ROLE",/^[a-z][a-z0-9_]*$/.test(r.role),r.role);
    if(r.expected) add("ROW-"+i+"-PIN",Number.isSafeInteger(r.expected.bytes)&&r.expected.bytes<=c.bounds.selected_member_bytes&&/^[a-f0-9]{40}$/.test(r.expected.git_blob)&&/^[a-f0-9]{64}$/.test(r.expected.sha256),r.role);
  }
  for(const [role,path] of [["original_target_source","ProfileFactoredNumericCorrespondence.lean.txt"],["original_import_inventory","harness/import_inventory.json"],["original_endpoint_plan","harness/endpoint_plan.json"],["original_execution_inputs","harness/execution_inputs.json"],["original_compile_contract","first_compile_contract.json"]]) {
    const current=selection.rows.find(r=>r.role===role).expected,old=oldPlan.compile_source_files.find(r=>r.path===path);
    add("KNOWN-"+role,["bytes","sha256","git_blob"].every(k=>current[k]===old[k]),"Exact accepted input identity, not source validator replay");
  }
  const sp=identify(F["selection.json"]);
  add("PIN-SELECTION",["bytes","sha256","git_blob"].every(k=>c.selection[k]===sp[k]),"Contract selection raw pin");
  const pc=JSON.parse(F["compact_manifest_parser_contract.json"]);
  add("PIN-PARSER",["bytes","sha256","git_blob"].every(k=>pc.source[k]===identify(parser)[k]),"Parser source exact");
  add("PIN-PARSER-CONTRACT",["bytes","sha256","git_blob"].every(k=>pc.future_binding_template.contract[k]===identify(F["contract.json"])[k]),"Current contract pin");
  add("PARSER-001",parser.indexOf("Whole original recovery stdout identity mismatch")<parser.indexOf("const contract = strictJson("),"Whole raw identity before JSON data parsing");
  for(const name of ["Duplicate JSON key","Integer JSON token required","Lossless JSON integer required","Duplicate compact custody manifest","Exact ordered member record","Complete custody counters","No proof or whole-archive-Git inference"])
    add("PARSER-"+name,parser.includes(name),"New reader guard present, reader not evaluated");
  for(const [name,value] of Object.entries(c.bounds)) add("BOUND-"+name,Number.isSafeInteger(value)&&value>0,"Positive fixed resource bound");
  add("COUNTER-CAP",9+2*38<=c.bounds.metadata_request_limit&&c.bounds.blob_create_limit===38&&c.bounds.blob_readback_limit===38,"All-unique selected blobs fit the source request envelope");
  add("ZERO-EXECUTION",input.collector_invocations===0&&input.parser_invocations===0&&input.archive_requests===0&&input.old_validator_replays===0,"Preparation only");
  return {schema:"p196.factored6.artifact.new_source_metadata_comparisons.v1",
    status:checks.every(r=>r.pass)?"PASS_NEW_SOURCE_DATA_COMPARISONS_ONLY":"FINDINGS_RETAINED",
    checks,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass).length,
    collector_invocations:0,manifest_parser_invocations:0,archive_body_requests:0,
    old_validator_replays:0,source_execution:0,mathematical_acceptance:false};
}