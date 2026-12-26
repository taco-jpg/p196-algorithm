function deriveNewOriginalReader(preimage, request, H) {
  const need = (ok,code) => { if (!ok) throw Error(code); };
  const sha = s => H.sha256(H.utf8(s));
  const pin = s => ({bytes:H.utf8(s).length,sha256:sha(s),git_blob:H.gitBlob(s)});
  const keys = ["schema","repository","branch","run_id","run_attempt","job_id","source_commit",
    "artifact_id","artifact_name","archive_bytes","archive_sha256","native_attempt_id",
    "run_conclusion","job_conclusion","native_step_conclusion"];
  need(request && Object.getPrototypeOf(request) === Object.prototype,"BINDING_OBJECT_REQUIRED");
  need(JSON.stringify(Object.keys(request).sort()) === JSON.stringify(keys.slice().sort()),
       "EXACT_BINDING_KEYS");
  need(request.schema === "manager257-original-run51905004438-reader-binding-v1","BINDING_SCHEMA");
  need(request.repository === "taco-jpg/p196-algorithm" &&
       request.branch === "research/manager85-isolated-data-recovery","EXACT_REPOSITORY_BRANCH");
  need(request.run_id === 51905004438 && request.run_attempt === 1 &&
       request.job_id === 160476969325 &&
       request.source_commit === "e50e373fee99c4e52cede496a82cc388a91734cb",
       "ROOT_SUPPLIED_NEW_RUN_TUPLE_REQUIRED");
  need(sha(preimage.reader) === "d53574980a0da132935e32ad2b106c0a3ac4c5393fa23f6c48d1c212d40c4d0c" &&
       H.utf8(preimage.reader).length === 36550,"EXACT_REVIEWED_READER_PREIMAGE");
  need(sha(preimage.workflow) === "b3bfbac15549524b2c46329b78700e8086e1ef405769b9d66614a0bf2b28ddd3" &&
       H.utf8(preimage.workflow).length === 45140,"EXACT_REVIEWED_DISABLED_WORKFLOW_PREIMAGE");
  const nullable = ["artifact_id","artifact_name","archive_bytes","archive_sha256","native_attempt_id",
                    "run_conclusion","job_conclusion","native_step_conclusion"];
  const integer = x => Number.isSafeInteger(x) && x > 0;
  if (request.artifact_id !== null)
    need(integer(request.artifact_id) && request.artifact_id !== 17889761826,"NEW_POSITIVE_ARTIFACT_ID_REQUIRED");
  if (request.artifact_name !== null)
    need(request.artifact_name === "manager181-hosted-prefix83-51905004438-1","EXACT_NEW_ARTIFACT_NAME");
  if (request.archive_bytes !== null)
    need(integer(request.archive_bytes) && request.archive_bytes <= 192 * 1048576,"UNCHANGED_192MIB_FILE_LIMIT");
  if (request.archive_sha256 !== null)
    need(typeof request.archive_sha256 === "string" && /^[0-9a-f]{64}$/.test(request.archive_sha256) &&
         request.archive_sha256 !== "621b486782feb63407b02acf0a4571e192c97558b95e6d52b234ee6cb944145e",
         "EXACT_NEW_ARCHIVE_SHA256");
  if (request.native_attempt_id !== null)
    need(typeof request.native_attempt_id === "string" &&
         /^ng9r3_gh51905004438_a1_[0-9a-f]{8}$/.test(request.native_attempt_id),"EXACT_NEW_ORIGINAL_ATTEMPT");
  for (const k of ["run_conclusion","job_conclusion"])
    if (request[k] !== null)
      need(["success","failure","cancelled","timed_out"].includes(request[k]),"EXACT_TERMINAL_"+k);
  if (request.native_step_conclusion !== null)
    need(["success","failure","cancelled","timed_out","skipped"].includes(request.native_step_conclusion),
         "EXACT_TERMINAL_NATIVE_STEP");
  if (request.native_step_conclusion === "skipped")
    need(request.native_attempt_id === null,"PREGRANT_ATTEMPT_MUST_REMAIN_NULL");
  const missing = nullable.filter(k=>request[k] === null &&
    !(k === "native_attempt_id" && request.native_step_conclusion === "skipped"));
  const complete = missing.length === 0;
  const plan = request.archive_bytes === null ? null : {
    archive_part_bytes:4194304,archive_part_count:Math.ceil(request.archive_bytes/4194304),
    publication_count_max:512+Math.ceil(request.archive_bytes/4194304)+16,
    publication_bytes_max:request.archive_bytes+144*1048576+147*1048576,
    http_calls_max:2*(512+Math.ceil(request.archive_bytes/4194304)+16)+32,
    journal_events_max:4*(512+Math.ceil(request.archive_bytes/4194304)+16)+64
  };
  if (plan) need(plan.archive_part_count<=48 && plan.publication_count_max<=576 &&
                 plan.publication_bytes_max<=506462208 && plan.http_calls_max<=1184,
                 "EXISTING_FILE_LIMIT_FINITE_PLAN");
  const py=x=>x===null?"None":JSON.stringify(x);
  const edits=[];
  let reader=preimage.reader;
  function change(label,before,after,expected=1) {
    need(before.length>0,"NONEMPTY_GROUP_"+label);
    need(reader.split(before).length-1===expected,"EXACT_SOURCE_OCCURRENCES_"+label);
    if (before===after) return;
    reader=reader.split(before).join(after);
    edits.push({label,occurrences:expected,before,after});
  }
  const oldIdentity=[
    "RUN = 51890305371","ATTEMPT = 1","JOB = 160429930096",
    'HEAD = "26e7e090e1a5bc7938c9a60781ee714005a3cf25"',"ARTIFACT = 17889761826",
    'ARTIFACT_NAME = "manager181-hosted-prefix83-51890305371-1"',"ARCHIVE_BYTES = 93078502",
    'ARCHIVE_SHA = "621b486782feb63407b02acf0a4571e192c97558b95e6d52b234ee6cb944145e"',
    'NATIVE_ATTEMPT = "ng9r3_gh51890305371_a1_108c6a69"'
  ].join("\n");
  const newIdentity=[
    "RUN = "+py(request.run_id),"ATTEMPT = "+py(request.run_attempt),"JOB = "+py(request.job_id),
    "HEAD = "+py(request.source_commit),"ARTIFACT = "+py(request.artifact_id),
    "ARTIFACT_NAME = "+py(request.artifact_name),"ARCHIVE_BYTES = "+py(request.archive_bytes),
    "ARCHIVE_SHA = "+py(request.archive_sha256),"NATIVE_ATTEMPT = "+py(request.native_attempt_id),
    "EXPECTED_RUN_CONCLUSION = "+py(request.run_conclusion),
    "EXPECTED_JOB_CONCLUSION = "+py(request.job_conclusion),
    "EXPECTED_NATIVE_STEP_CONCLUSION = "+py(request.native_step_conclusion),"",
    "# An incomplete source template cannot construct a requester or acquire a token.",
    "if any(value is None for value in (RUN, ATTEMPT, JOB, HEAD, ARTIFACT, ARTIFACT_NAME,",
    "        ARCHIVE_BYTES, ARCHIVE_SHA, EXPECTED_RUN_CONCLUSION,",
    "        EXPECTED_JOB_CONCLUSION, EXPECTED_NATIVE_STEP_CONCLUSION)) or (",
    '        EXPECTED_NATIVE_STEP_CONCLUSION != "skipped" and NATIVE_ATTEMPT is None):',
    '    raise SystemExit("INACTIVE_NEW_ORIGINAL_BINDING_UNAVAILABLE_NO_REQUEST")'
  ].join("\n");
  change("fixed_original_identity_and_unbound_guard",oldIdentity,newIdentity);
  change("archive_plan_comment",
    "# 512 numbered exports + 23 exact ZIP parts + 16 fixed metadata/supplement records.",
    "# 512 numbered exports + exact ZIP parts + 16 fixed metadata/supplement records.");
  const artifact=request.artifact_id===null?"UNBOUND":String(request.artifact_id);
  change("run_metadata_route","/actions/runs/51890305371/attempts/1",
         "/actions/runs/51905004438/attempts/1",4);
  change("artifact_metadata_and_zip_routes","/actions/artifacts/17889761826",
         "/actions/artifacts/"+artifact,4);
  change("exact_archive_dependent_pre_download_plan",
    "ARCHIVE_PART_COUNT == 23 and MAX_SELECTED == 551 and\n         MAX_SELECTED_BYTES == 398214118",
    "ARCHIVE_PART_COUNT == "+py(plan?plan.archive_part_count:null)+" and MAX_SELECTED == "+
      py(plan?plan.publication_count_max:null)+" and\n         MAX_SELECTED_BYTES == "+
      py(plan?plan.publication_bytes_max:null));
  change("run_conclusion_binding",'run.get("conclusion") == "failure"','run.get("conclusion") == EXPECTED_RUN_CONCLUSION');
  change("job_conclusion_binding",'job.get("conclusion") == "failure"','job.get("conclusion") == EXPECTED_JOB_CONCLUSION');
  change("native_step_conclusion_binding",'steps[13]["conclusion"] == "failure"',
         'steps[13]["conclusion"] == EXPECTED_NATIVE_STEP_CONCLUSION');
  change("distinct_original_acquisition_description",
    "Sole original archive acquisition after terminal notification, through the reviewed DATA reader while the local executor is offline",
    "Sole original archive acquisition after terminal notification through the reviewed DATA reader; no prior connector artifact acquisition");
  change("original_attempt_regex",'r"ng9r3_gh51890305371_a1_[0-9a-f]{8}"',
         'r"ng9r3_gh51905004438_a1_[0-9a-f]{8}"');
  change("explicit_original_pregrant_absence",
    '    attempt = None\n    if grant_pair:\n',
    '    attempt = None\n    if EXPECTED_NATIVE_STEP_CONCLUSION == "skipped":\n        need(grant_pair is None, "UNEXPECTED_GRANT_RECORD_FOR_PREGRANT_ORIGINAL")\n    if grant_pair:\n');
  change("reader_manifest_schema","manager257-fixed-original-artifact17889761826-reader-manifest-v1",
         "manager257-fixed-original-run51905004438-reader-manifest-v1");
  const indented=s=>s.split("\n").slice(0,-1).map(l=>"          "+l).join("\n")+"\n";
  let workflow=preimage.workflow;
  const workflowEdits=[];
  function workflowChange(label,before,after,expected=1) {
    need(workflow.split(before).length-1===expected,"EXACT_WORKFLOW_OCCURRENCES_"+label);
    workflow=workflow.split(before).join(after);
    workflowEdits.push({label,occurrences:expected,before,after});
  }
  workflowChange("literal_reader_body",indented(preimage.reader),indented(reader));
  workflowChange("reader_self_sha256",
    "d53574980a0da132935e32ad2b106c0a3ac4c5393fa23f6c48d1c212d40c4d0c",sha(reader));
  workflowChange("workflow_name","manager257 original artifact17889761826 DATA reader",
                 "manager257 original run51905004438 DATA reader");
  workflowChange("sole_new_workflow_path","manager257-ng9r3-artifact17889761826-reader.yml",
                 "manager257-ng9r3-run51905004438-reader.yml");
  workflowChange("concurrency_group","manager257-original-artifact17889761826-reader",
                 "manager257-original-run51905004438-reader");
  workflowChange("owned_reader_directory","manager257-artifact17889761826-reader-",
                 "manager257-run51905004438-reader-");
  function reverse(post,groups) {
    for (const g of groups.slice().reverse()) {
      need(post.split(g.after).length-1===g.occurrences,"UNIQUE_INVERSE_"+g.label);
      post=post.split(g.after).join(g.before);
    }
    return post;
  }
  need(reverse(reader,edits)===preimage.reader,"COMPLETE_READER_INVERSE");
  need(reverse(workflow,workflowEdits)===preimage.workflow,"COMPLETE_WORKFLOW_INVERSE");
  need(workflow.includes("if: $"+"{{ false }}") && !workflow.includes("if: $"+"{{ true }}"),
       "DISABLED_WORKFLOW_ONLY");
  need(!reader.includes("51890305371") && !reader.includes("160429930096") &&
       !reader.includes("17889761826") && !reader.includes("26e7e090e1a5bc7938c9a60781ee714005a3cf25"),
       "NO_OLD_RUN_TARGET_IN_NEW_READER");
  return {
    status:complete?"COMPLETE_SOURCE_BINDING_DISABLED_ROOT_REVIEW_AND_ACTIVATION_PENDING":
                    "INACTIVE_TEMPLATE_MISSING_ORIGINAL_METADATA_NO_REQUEST",
    expected_original_tuple_complete:complete,
    source_only:true,workflow_activation:false,original_acquisitions:0,native_calls:0,
    expected_new_workflow_path:".github/workflows/manager257-ng9r3-run51905004438-reader.yml",
    unresolved_fields:missing,plan,reader,workflow,
    reader_pin:pin(reader),workflow_pin:pin(workflow),
    delta:{reader:edits,workflow:workflowEdits,complete_inverse_verified:true}
  };
}
