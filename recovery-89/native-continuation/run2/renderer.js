return function(H,T,inputRaw,runtimeBodies,controlsRaw,workflowRaw,predecessorRawByRole,failureRawByRole){
"use strict";
  const INPUT={"bytes":63191,"sha256":"14880eb7055b618d639a00ee14c44af0bf541652e41e5857664e04cab1487ca1","git_blob":"645b86ec1d60c3b95fe076e65964ec7fbc8baa9b"};
  const need=(ok,why)=>{if(!ok)throw Error(why);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
  const eq=(a,b)=>canonical(a)===canonical(b);
  const pin=raw=>{need(typeof raw==="string","Complete UTF8 input body");const p=H.pin(raw);return{bytes:p.bytes,git_blob:p.git_blob,sha256:p.sha256};};
  const sha=x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x);
  const complete=(raw,p,why)=>need(eq(pin(raw),p),why);
  const validPin=p=>p&&eq(Object.keys(p).sort(),["bytes","git_blob","sha256"])&&Number.isSafeInteger(p.bytes)&&p.bytes>0&&p.bytes<=100663296&&sha(p.git_blob)&&typeof p.sha256==="string"&&/^[0-9a-f]{64}$/.test(p.sha256);
 function strictJSON(raw){
   let i=0;const n=raw.length,white=()=>{while(i<n&&/[\t\n\r ]/.test(raw[i]))i++;};
   function string(){need(raw[i]==='"',"JSON string");const start=i++;for(;i<n;i++){
     const c=raw[i];need(c.charCodeAt(0)>=32,"JSON string control character");
     if(c==="\\"){i++;need(i<n&&/["\\/bfnrtu]/.test(raw[i]),"JSON string escape");if(raw[i]==="u"){need(/^[0-9a-fA-F]{4}$/.test(raw.slice(i+1,i+5)),"JSON Unicode escape");i+=4;}}
     else if(c==='"'){i++;return JSON.parse(raw.slice(start,i));}
   }throw Error("Incomplete JSON string");}
   function value(depth){
     need(depth<256,"Bounded JSON nesting");white();const c=raw[i];
     if(c==='"')return string();
     if(c==="{"){i++;const out={},seen=new Set();white();if(raw[i]==="}"){i++;return out;}for(;;){
       white();const key=string();need(!seen.has(key),"Duplicate JSON key");seen.add(key);white();need(raw[i++]===":","JSON object colon");
       Object.defineProperty(out,key,{value:value(depth+1),enumerable:true,configurable:true,writable:true});
       white();const end=raw[i++];if(end==="}")return out;need(end===",","JSON object delimiter");
     }}
     if(c==="["){i++;const out=[];white();if(raw[i]==="]"){i++;return out;}for(;;){out.push(value(depth+1));white();const end=raw[i++];if(end==="]")return out;need(end===",","JSON array delimiter");}}
     for(const [text,v]of [["true",true],["false",false],["null",null]])if(raw.slice(i,i+text.length)===text){i+=text.length;return v;}
     const match=/-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?/y;match.lastIndex=i;const m=match.exec(raw);need(m,"JSON finite value");i=match.lastIndex;const v=Number(m[0]);need(Number.isFinite(v)&&(!Number.isInteger(v)||Number.isSafeInteger(v)),"JSON exact finite numeric range");return v;
   }
   const out=value(0);white();need(i===n,"No trailing JSON data");return out;
 }
  complete(inputRaw, INPUT, "Exact sealed common06 continuation input");
  const I = strictJSON(inputRaw);
  need(I.schema === "p196.resume06.run2.caller-source-input.v1" && I.static_file_count === 232
       && I.expected_additions === 0 && I.expected_modifications === 5
       && I.expected_run_number === 2 && I.current_CI_basis === null && I.genuine_Root === null,
       "Explicit bounded run2 repair with external current authority");
  need(runtimeBodies && eq(Object.keys(runtimeBodies).sort(), Object.keys(I.static_files).sort()),
       "All complete selected source bodies and no extra role");
  for (const [name, expected] of Object.entries(I.static_files)) {
    T.validatePath(name); complete(runtimeBodies[name], expected, "Complete selected body " + name);
  }
  complete(controlsRaw, I.controls, "Whole immutable complete package manifest");
  complete(workflowRaw, I.workflow_template, "Whole inert workflow template");
  const manifest = strictJSON(controlsRaw);
  need(eq(Object.keys(manifest).sort(), ["files", "schema"])
       && manifest.schema === "p196.resume06.control-files.v1" && eq(manifest.files, I.static_files),
       "Exact complete manifest/source equality");
  need(predecessorRawByRole && eq(Object.keys(predecessorRawByRole).sort(), Object.keys(I.predecessor).sort()),
       "Every complete preceding source role and no extra role");
  for (const [role, expected] of Object.entries(I.predecessor))
    complete(predecessorRawByRole[role], expected, "Exact whole predecessor " + role);
  const oldInput = strictJSON(predecessorRawByRole.source_input);
  const oldManifest = strictJSON(predecessorRawByRole.controls);
  const oldRoot = strictJSON(predecessorRawByRole.Root);
  need(oldInput.schema === "p196.resume06.caller-source-input.v1" && oldInput.static_file_count === 232
       && oldInput.expected_additions === 235 && eq(oldManifest.files, oldInput.static_files)
       && eq(oldInput.controls, I.predecessor.controls), "Exact frozen run1 source and complete manifest");
  const changedStatic = Object.keys(I.static_files).filter(name => !eq(I.static_files[name], oldInput.static_files[name])).sort();
  need(eq(Object.keys(I.static_files).sort(), Object.keys(oldInput.static_files).sort())
       && eq(changedStatic, ["resume06_native.py", "test_resume06.py"]), "Only two static bodies change");
  complete(predecessorRawByRole.native, oldInput.static_files["resume06_native.py"], "Complete native beforeimage");
  complete(predecessorRawByRole.tests, oldInput.static_files["test_resume06.py"], "Complete case beforeimage");
  for (const key of ["mode", "repository", "branch", "workflow_name", "workflow_path", "package_directory", "source",
    "counts", "case_domains", "native_domain", "resource_policy", "object_bounds", "source_changes", "source_sparse_paths"])
    need(eq(I[key], oldInput[key]), "Literal source and policy boundary " + key);
  const oldWorkflow = predecessorRawByRole.workflow_template.replace(I.Root_placeholder, I.predecessor.Root.sha256);
  complete(oldWorkflow, I.predecessor_workflow, "Whole rendered run1 workflow beforeimage");
  need(predecessorRawByRole.workflow_template.split(I.predecessor.controls.sha256).length === 65
       && workflowRaw === predecessorRawByRole.workflow_template.split(I.predecessor.controls.sha256).join(I.controls.sha256),
       "Exactly64 complete controls checksum replacements, all workflow commands and limits literal");
  need(failureRawByRole && eq(Object.keys(failureRawByRole).sort(), Object.keys(I.failure_evidence).sort()),
       "Complete selected failed-run evidence domain");
  for (const [role, expected] of Object.entries(I.failure_evidence))
    complete(failureRawByRole[role], expected, "Exact closed diagnostic " + role);
  const failed = strictJSON(failureRawByRole["execution.json"]);
  const observed = strictJSON(failureRawByRole["current-original-acquisition-observation.json"]);
  const calls = strictJSON(failureRawByRole["calls.json"]);
  const failedReview = strictJSON(failureRawByRole.review);
  const integrity = strictJSON(failureRawByRole["INTEGRITY.json"]);
  need(eq(calls, {bytes: 0, count: 0, reserved: 0}) && eq(observed.journals, {})
       && observed.automatic_retry === false, "No native call or original acquisition before the failure");
  need(failed.status === "FAILED_OR_INCOMPLETE" && failed.error.type === "TypeError"
       && failed.error.message === "'NoneType' object is not subscriptable"
       && failed.provider.GITHUB_SHA === I.failed_run.head && failed.provider.GITHUB_RUN_ID === String(I.failed_run.run_id)
       && failed.provider.GITHUB_RUN_ATTEMPT === "1" && failed.provider.GITHUB_JOB === "retained"
       && eq(failed.Root_input, I.predecessor.Root) && eq(failed.resume_controls, I.predecessor.controls),
       "Exact terminal failed run, source controls and genuine old Root");
  need(eq(failed.phases.map(row => row.name), ["resume-ci-parents", "owned-cases", "shared-owned-cases", "clean-owned-cases",
       "resume-owned-cases", "resume06-owned-cases", "carrier-original28-cases", "carrier-current16-cases"])
       && failed.phases.every(row => row.status === "PASSED"), "All229 fixtures completed before the recorded error");
  for (const key of ["historical_endpoint_requests", "historical_object_reuse", "new_original_four_requests",
    "new_common04_common05_requests", "inherited_replay_credit"]) need(failed[key] === 0, "Closed actual zero " + key);
  for (const key of ["new_original_four_requests", "new_common04_common05_requests", "original_LOG_requests"])
    need(observed[key] === 0, "Closed observation zero " + key);
  for (const row of [failed, observed]) need(row.prior_connector_requests === 1 && row.prior_connector_bytes === 0,
       "Historical failed connector request is preserved and not reset");
  need(failedReview.schema === "p196.resume06.run1-failure-counter-review.v1"
       && failedReview.status === "PASS_CLOSED_DIAGNOSTIC_ONLY" && failedReview.literal_fixture_cases === 229
       && failedReview.new_Actions_archive_requests === 0 && failedReview.new_signed_requests === 0
       && failedReview.native_acceptance === false && failedReview.Root_grant === null
       && integrity.artifact_id === I.failed_run.artifact_id && integrity.member_count === 39
       && integrity.expanded_bytes === 174127, "Complete closed archive/counter qualification, no new grant");
  need(oldRoot.run_number === 1 && oldRoot.attempt === 1 && eq(oldRoot.controls, I.predecessor.controls),
       "Immutable original run1 authority retained");
  const config = strictJSON(runtimeBodies["configuration.json"]);
  const selection = strictJSON(runtimeBodies["prefix-selection.json"]);
  need(eq(config.source, I.source) && eq(config.resource_policy, I.resource_policy)
       && eq(config.object_bounds, I.object_bounds) && eq(config.counts, I.counts)
       && config.mode === I.mode && config.native_acceptance === false && config.Root_grant === null,
       "Exact selected source, native domain and unchanged resources");
  need(config.retained_compilations === 1307 && config.fresh_compilations === 6461
       && config.fresh_replays === 7768 && config.fresh_public_queries === 1031
       && config.retained_prefix_fresh_queries === 13 && config.remaining_compilation_batches === 30
       && config.inherited_replay_credit === 0, "Exact continuation accounting");
  need(selection.Root_archive_grant === null && selection.native_acceptance === false
       && selection.prior_connector_request_state === "REQUESTED_ONCE_FAILED_NO_BYTES"
       && selection.prior_connector_requests === 1 && selection.prior_connector_bytes === 0,
       "No implicit source grant or relabeling of the failed transport");
  need(eq(config.prefix_selection, I.static_files["prefix-selection.json"])
       && eq(config.current_inventory, I.static_files["current-inventory.json"]),
       "Whole selected source inventories");
  const sourceBytes = Object.values(I.static_files).reduce((sum, p) => sum + p.bytes, 0);
  need(sourceBytes === I.static_bytes && sourceBytes === 155284318
       && sourceBytes <= 268435456 && Object.keys(I.static_files).length === 232,
       "Exact bounded complete static package");
  need(workflowRaw.split(I.Root_placeholder).length === 2 && !workflowRaw.includes("workflow_dispatch")
       && pin(workflowRaw).bytes < 500000, "One external Root selector and bounded push-only workflow");
  const requiredSparse = ["lean/", ...Object.keys(strictJSON(runtimeBodies["current-inventory.json"]))
      .filter(name => !name.startsWith("lean/"))].sort();
  need(eq(requiredSparse, I.source_sparse_paths.slice().sort()), "Exact complete native source-preflight sparse domain");
  const sparseBlocks = workflowRaw.split("          sparse-checkout: |\n").slice(1);
  need(sparseBlocks.length === 64, "Two exact checkouts for every selected job");
  for (let i = 0; i < sparseBlocks.length; i++) {
    const rows = sparseBlocks[i].split("      - name: ", 1)[0].trimEnd().split("\n").map(line => {
      need(line.startsWith("            /"), "Exact sparse repository path"); return line.slice(13);
    });
    need(eq(rows.slice().sort(), i % 2 ? requiredSparse : [I.package_directory + "/"]),
         "Every actual checkout covers its entire selected preflight domain");
  }
  function inspect() {
    return {schema: "p196.resume06.run2.source-inspection.v1", input: INPUT, controls: I.controls,
      static_files: 232, static_bytes: sourceBytes, new_CI_files: 0, modified_CI_files: 5, source: I.source,
      case_domains: I.case_domains, native_domain: I.native_domain, original_endpoint_requests: 0,
      current_Root: null, native_execution: false, remote_ref_writes: 0};
  }
  function render(rootRaw, selectedRootPin, basisRaw, selectedBasisPin, reviewRaw, selectedReviewPin) {
    for (const p of [selectedRootPin, selectedBasisPin, selectedReviewPin]) need(validPin(p), "Separate whole external selector");
    complete(rootRaw, selectedRootPin, "Whole genuinely selected Root input");
    complete(basisRaw, selectedBasisPin, "Whole genuinely selected CI basis");
    complete(reviewRaw, selectedReviewPin, "Whole separate independent source review");
    need(selectedRootPin.bytes <= 65536 && selectedBasisPin.bytes <= 67108864
         && selectedReviewPin.bytes <= 1048576, "Bounded complete external inputs");
    const R = strictJSON(rootRaw), B = strictJSON(basisRaw), review = strictJSON(reviewRaw);
    need(review && typeof review === "object" && !Array.isArray(review)
         && review.schema === "p196.resume06.run2.independent-source-review.v1"
         && review.status === "PASS_SOURCE_ONLY" && eq(review.source_input, INPUT)
         && review.native_acceptance === false && review.original_endpoint_requests === 0,
         "Explicit exact source-only independent review boundary");
    const fields = ["schema", "mode", "repository", "branch", "workflow", "workflow_path", "run_number", "attempt",
      "ci_parent", "ci_tree", "ci_files", "source", "configuration", "controls", "prefix_selection",
      "retained_compilations", "fresh_compilations", "fresh_replays", "fresh_public_queries", "literal_audits",
      "retained_carrier_grant", "closed_products_requests", "old_original_four_requests", "inherited_replay_credit",
      "final_repository_acceptance"];
    need(R && eq(Object.keys(R).sort(), fields.sort()) && R.schema === "p196.resume06.Root-input.v1"
         && R.mode === I.mode && R.repository === I.repository && R.branch === I.branch
         && R.workflow === I.workflow_name && R.workflow_path === I.workflow_path,
         "Exact externally selected runtime Root field and workflow contract");
    need(sha(R.ci_parent) && sha(R.ci_tree) && Number.isSafeInteger(R.ci_files) && R.ci_files > 0
         && Number.isSafeInteger(R.run_number) && R.run_number === 2 && R.attempt === 1,
         "Actual CI identities and prospective run counter, checked again in-job");
    need(eq(R.source, I.source) && eq(R.configuration, I.static_files["configuration.json"])
         && eq(R.controls, I.controls) && eq(R.prefix_selection, I.static_files["prefix-selection.json"]),
         "Exact source, complete package and prefix selection");
    for (const [key, value] of Object.entries({retained_compilations: 1307, fresh_compilations: 6461,
      fresh_replays: 7768, fresh_public_queries: 1031, literal_audits: 5, closed_products_requests: 0,
      old_original_four_requests: 0, inherited_replay_credit: 0, final_repository_acceptance: false}))
      need(R[key] === value, "Literal runtime scope " + key);
    for (const key of Object.keys(oldRoot)) {
      if (["ci_parent", "ci_tree", "ci_files", "run_number", "controls"].includes(key)) continue;
      need(eq(R[key], oldRoot[key]), "Every other genuine Root field remains literal " + key);
    }
    need(eq(observed.previous_connector_failure, selection.previous_connector_failure), "Exact failed connector retained in new selection");
    const a = selection.original.artifact;
    const grant = {artifact_id: a.id, bytes: a.bytes, sha256: a.sha256,
      previous_connector_failure: selection.previous_connector_failure,
      prior_connector_requests: 1, prior_connector_bytes: 0, max_new_Actions_archive_requests: 1,
      max_new_signed_requests: 1, max_new_original_four_requests: 0,
      max_new_common04_common05_requests: 0, max_original_LOG_requests: 0, automatic_retries: 0};
    need(eq(R.retained_carrier_grant, grant), "One separately selected transport attempt with the failed connector preserved");
    need(B && eq(Object.keys(B).sort(), ["commit", "files", "rows", "tree"])
         && B.commit === R.ci_parent && B.tree === R.ci_tree && B.files === R.ci_files
         && B.rows && typeof B.rows === "object" && !Array.isArray(B.rows)
         && Object.keys(B.rows).length === B.files, "Complete exact four-field CI basis");
    for (const [path, row] of Object.entries(B.rows)) {
      T.validatePath(path);
      need(row && eq(Object.keys(row).sort(), ["bytes", "git_blob", "mode", "type"])
           && row.type === "blob" && ["100644", "100755", "120000"].includes(row.mode)
           && sha(row.git_blob) && Number.isSafeInteger(row.bytes) && row.bytes >= 0,
           "Every selected before leaf is complete, typed and sized");
    }
    const before = T.build(B.rows);
    need(before.files === B.files && before.ids[""] === B.tree, "Whole original native CI root reconstructed");
    const prefix = I.package_directory + "/";
    const priorRows = {};
    for (const [name, identity] of Object.entries(oldInput.static_files))
      priorRows[prefix + name] = {mode: "100644", type: "blob", git_blob: identity.git_blob, bytes: identity.bytes};
    for (const [path, identity] of [[prefix + "controls.json", I.predecessor.controls],
      [prefix + "Root-INPUT.json", I.predecessor.Root], [I.workflow_path, I.predecessor_workflow]])
      priorRows[path] = {mode: "100644", type: "blob", git_blob: identity.git_blob, bytes: identity.bytes};
    need(Object.keys(B.rows).filter(path => path.startsWith(prefix)).length === 234, "Exact existing package has no added or missing member");
    for (const [path, row] of Object.entries(priorRows))
      need(eq(B.rows[path], row), "Complete actual typed run1 beforeimage " + path);
    const yaml = workflowRaw.replace(I.Root_placeholder, selectedRootPin.sha256);
    need(!yaml.includes(I.Root_placeholder) && pin(yaml).bytes < 500000
         && yaml.includes("          ref: " + I.source.commit + "\n")
         && yaml.includes("cancel-in-progress: false"), "Exact bounded workflow substitution");
    const files = {};
    for (const name of changedStatic)
      files[prefix + name] = {mode: "100644", identity: I.static_files[name], source_role: name};
    files[prefix + "controls.json"] = {mode: "100644", identity: I.controls, utf8: controlsRaw};
    files[prefix + "Root-INPUT.json"] = {mode: "100644", identity: selectedRootPin, utf8: rootRaw};
    files[I.workflow_path] = {mode: "100644", identity: pin(yaml), utf8: yaml};
    const operations = Object.keys(files).sort().map(path => {
      T.validatePath(path); need(Object.hasOwn(priorRows, path), "Exact selected existing repair destination");
      const p = files[path].identity;
      const row = {mode: "100644", type: "blob", git_blob: p.git_blob, bytes: p.bytes};
      need(!eq(priorRows[path], row), "Every declared repair is a genuine modification");
      return {kind: "M", path, before: priorRows[path], after: row};
    });
    need(operations.length === 5 && Object.values(files).reduce((sum, row) => sum + row.identity.bytes, 0) <= 268435456,
         "Exactly five modifications within the unchanged selected byte envelope");
    const afterRows = {...B.rows}, touched = new Set();
    for (const op of operations) {
      need(op.kind === "M" && !touched.has(op.path) && Object.hasOwn(afterRows, op.path)
           && eq(afterRows[op.path], op.before), "Unique exact modification preimage " + op.path);
      touched.add(op.path); afterRows[op.path] = op.after;
    }
    const after = T.build(afterRows), inverse = {...afterRows};
    for (const op of operations.slice().reverse()) {
      need(eq(inverse[op.path], op.after), "Exact modification inverse preimage " + op.path);
      inverse[op.path] = op.before;
    }
    need(after.files === B.files && Object.keys(inverse).length === B.files, "Exact modification and inverse counts");
    for (const [path, row] of Object.entries(B.rows))
      need((Object.hasOwn(files, path) || eq(afterRows[path], row)) && eq(inverse[path], row), "Every other typed leaf remains literal and every inverse is complete");
    need(T.build(inverse).ids[""] === B.tree, "Complete original native inverse root");
    const dirs = new Set([""]);
    for (const op of operations) {let p = T.split(op.path)[0]; while (p) {dirs.add(p); p = T.split(p)[0];}}
    const ordered = [...dirs].sort((a, b) => b.split("/").length - a.split("/").length || b.length - a.length || (a < b ? -1 : a > b ? 1 : 0));
    const frames = ordered.map(path => ({path, before: before.providers[path] || null, after: after.providers[path]}));
    need(frames.every(frame => frame.after && frame.after.truncated === false), "All complete selected native directory frames");
    return {schema: "p196.resume06.run2.rendered-caller.v1", status: "READY_FOR_ROOT_IMMUTABLE_INSTALLATION_ONLY",
      input: INPUT, Root_input: selectedRootPin, independent_review: selectedReviewPin, complete_basis: selectedBasisPin,
      source: {commit: B.commit, tree: B.tree, files: B.files}, native_source: I.source,
      target: {commit: null, tree: after.ids[""], files: after.files, ordered_parents: [B.commit, I.source.commit]},
      files, operations, native_frames: frames,
      inverse_operations: operations.slice().reverse().map(op => ({kind: "M", path: op.path, before: op.after, after: op.before})),
      whole_native_inverse: {all_other_native_entries_literal: true, changed_leaf_count: 5, original_leaf_count: B.files, root: B.tree},
      controls: I.controls, workflow: pin(yaml), case_domains: I.case_domains, native_domain: I.native_domain,
      resource_policy: I.resource_policy, object_bounds: I.object_bounds, expected_run_number: R.run_number, expected_attempt: 1,
      selected_future_archive_grant: grant, original_endpoint_requests_by_renderer: 0, remote_ref_writes: 0,
      Python_cases: null, native_execution: null, official_kernel_replay: null, whole_repository_native_acceptance: false};
  }
  return {inspect, render};
};
