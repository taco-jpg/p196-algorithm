/* Source-only metadata finalizer. No I/O, process, proof, intake or ref operation.
 * Caller precondition: every authority pin and the operations publication below
 * has been independently read back from immutable Git custody; describe is the
 * accepted whole-byte identity helper, not a caller-supplied digest shortcut.
 * Entry is allowed only after the distinct Root compile/transport reservation.
 */
function finalizeOriginal196DepthFourTailObstructionFirstCompile0002(input, describe) {
  "use strict";
  const PREFIX = "reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/observed_fragment_completion_0001/depth_four_tail_obstruction_lean_first_compile_0002/hosted_first_compile";
  const MODULE = "P196.FoldedDFAMonitor.Original196DepthFourTailObstruction0001";
  const SOURCE = {"bytes":28044,"sha256":"ae797a1c0652113bc8efa22e1aeed85c07872aa6314648cee432a480f05721ce","git_blob":"dbde18c7b13ad22cded8b95ea45873de68c43728"};
  const MANIFEST_SOURCE = {"commit":"9e1f1f0fe35a72a99884eb645bb6942e71180a49","module":"P196.FoldedDFAMonitor.Original196DepthFourTailObstruction0001","bytes":28044,"sha256":"ae797a1c0652113bc8efa22e1aeed85c07872aa6314648cee432a480f05721ce","git_blob":"dbde18c7b13ad22cded8b95ea45873de68c43728"};
  const SOURCE_API_COMMIT = "d67dd2094adbccfea81012cd334a064080d0d417";
  const OPERATIONS_PARENT = "6c16e4b3e1e4b766960955a10b68ff6c91cb0817";
  const hex40 = x => typeof x === "string" && /^[0-9a-f]{40}$/.test(x);
  const hex64 = x => typeof x === "string" && /^[0-9a-f]{64}$/.test(x);
  const own = (o,k) => Object.prototype.hasOwnProperty.call(o,k);
  const object = x => x !== null && typeof x === "object" && !Array.isArray(x);
  function need(ok, message) { if (!ok) throw Error(message); }
  function same(a,b) {
    if (a === null || b === null) return a === b;
    if (typeof a !== typeof b || Array.isArray(a) !== Array.isArray(b)) return false;
    if (Array.isArray(a)) return a.length === b.length && a.every((v,i) => same(v,b[i]));
    if (typeof a === "object") {
      const ak=Object.keys(a), bk=Object.keys(b);
      return ak.length===bk.length && ak.every(k => own(b,k) && same(a[k],b[k]));
    }
    return a===b;
  }
  function exactPin(raw, expected, label) {
    need(typeof raw==="string" && object(expected) && typeof describe==="function", label+" raw and pin");
    need(Number.isSafeInteger(expected.bytes) && expected.bytes>=0 &&
         hex64(expected.sha256) && hex40(expected.git_blob), label+" typed pin");
    const actual=describe(raw);
    need(same(actual,{bytes:expected.bytes,sha256:expected.sha256,git_blob:expected.git_blob}), label+" whole-byte identity");
    return actual;
  }
  function parsed(raw,pin,label) {
    exactPin(raw,pin,label);
    const value=JSON.parse(raw);
    need(object(value),label+" object");
    return value;
  }
  need(object(input) && object(input.authority) &&
       input.authority.immutable_readback_verified===true, "External immutable-custody precondition");
  const publication=input.authority.operations_publication;
  need(object(publication) && hex40(publication.commit) && hex40(publication.tree) &&
       hex40(publication.owned_tree) && publication.parent===OPERATIONS_PARENT &&
       publication.prefix===PREFIX, "Exact operations publication");
  need(object(input.raws) && object(input.authority.pins), "Frozen text map and external pins");
  const manifest=parsed(input.raws["source_manifest.json"],
                        input.authority.pins["source_manifest.json"],"Current source manifest");
  need(manifest.parent===OPERATIONS_PARENT && manifest.prefix===PREFIX &&
       same(manifest.source,MANIFEST_SOURCE) && manifest.required_imports===24 &&
       manifest.total_closure===25 && Array.isArray(manifest.files), "Current manifest scope");
  const fileMap=new Map();
  for(const row of manifest.files) {
    need(object(row) && typeof row.path==="string" && !fileMap.has(row.path), "Unique frozen manifest path");
    fileMap.set(row.path,row);
  }
  function readFrozen(path) {
    need(fileMap.has(path) && own(input.raws,path), "Frozen input exists: "+path);
    return parsed(input.raws[path],fileMap.get(path),path);
  }
  const plan=readFrozen("plan.json");
  const transport=readFrozen("transport/transport_plan.json");
  const contract=readFrozen("materialization_contract.json");
  const dispatch=readFrozen("templates/dispatch.json");
  const compileReservation=readFrozen("templates/Root_compile_reservation.json");
  const transportReservation=readFrozen("templates/Root_transport_reservation.json");
  need(plan.module===MODULE && same(plan.source,SOURCE) &&
       plan.Root_source_API.commit===SOURCE_API_COMMIT && plan.required_imports===24 &&
       plan.total_closure===25 && same(plan.pending_full_dependency_modules,[]) &&
       plan.source_only===true && plan.execution_authorized===false, "Exact frozen plan");
  need(same(plan.resources,{compile_seconds:120,same_object_kernel_seconds:120,
       fresh_axiom_audit_seconds:60,address_space_bytes:8589934592,threads:1,
       stack_kib:262144,warnings_fatal:true}),"Unchanged exact resources");
  need(plan.endpoint_count===6 && plan.namespace==="Agent104.DFASafety" && same(plan.endpoints,["Agent104.DFASafety.Original196SameLengthFiveRunAliasSeparation0001.certificate_requires_run_separation","Agent104.DFASafety.BoundedCompletionTail0001.base_run_eq_bottom_of_length_gt_depth","Agent104.DFASafety.BoundedCompletionTail0001.tail_run_eq_of_filter_eq_of_length_eq","Agent104.DFASafety.BoundedCompletionTail0001.length_five_aliases","Agent104.DFASafety.BoundedCompletionTail0001.length_five_tail_rejects_necessary_separation","Agent104.DFASafety.Original196DepthFourTailObstruction0001.depth_four_tail_no_sink_certificate"]) &&
       plan.review_contracts.required_shared_values.endpoint_count===6 &&
       same(plan.review_contracts.required_shared_values.ordered_endpoints,plan.endpoints),
       "Exact six-endpoint, common-prefix and audit contract");
  need(contract.package===PREFIX && contract.branch===plan.branch &&
       contract.workflow_path===plan.workflow && same(contract.required_additions,[
        "independent_operations_review.json","independent_decoder_source_review.json",
        "Root_operations_adoption.json","Root_compile_reservation.json",
        "Root_transport_reservation.json","dispatch.json"]), "Exact six control paths");
  need(same(contract.required_genuine_reviews,plan.review_contracts), "Exact review contract");
  const currentRequest=parsed(input.current_review_request_raw,
       input.authority.current_review_request_pin,"Current typed review request");
  const bindings={reviewed_commit:publication.commit,reviewed_tree:publication.tree,
       reviewed_owned_tree:publication.owned_tree,reviewed_parent:publication.parent,
       reviewed_prefix:PREFIX};
  need(object(currentRequest.operations) && object(currentRequest.decoder), "Current request sections");
  for(const group of ["operations","decoder"]) {
    need(object(currentRequest[group].required_fields), "Current required fields");
    for(const[k,v]of Object.entries(bindings))
      need(same(currentRequest[group].required_fields[k],v), "Current publication field: "+group+"/"+k);
  }
  const reviewPaths={
    independent_operations:"independent_operations_review.json",
    independent_decoder:"independent_decoder_source_review.json",
    Root_operations:"Root_operations_adoption.json"
  };
  const controls={};
  const reviewPins={};
  for(const[k,path]of Object.entries(reviewPaths)) {
    need(own(input.raws,path) && own(input.authority.pins,path), "Genuine review raw: "+k);
    const review=parsed(input.raws[path],input.authority.pins[path],k);
    for(const[field,value]of Object.entries(plan.review_contracts[k]))
      need(same(review[field],value), "Current review schema/status: "+k+"/"+field);
    for(const[field,value]of Object.entries(plan.review_contracts.required_shared_values))
      need(same(review[field],value), "Current shared field: "+k+"/"+field);
    need(review.reviewed_commit===publication.commit, "Exact top-level reviewed_commit: "+k);
    if(k!=="Root_operations") {
      const required=currentRequest[k==="independent_operations"?"operations":"decoder"].required_fields;
      for(const[field,value]of Object.entries(required))
        need(same(review[field],value), "Complete requested review field: "+k+"/"+field);
    }
    reviewPins[k]=describe(input.raws[path]);
    controls[path]=input.raws[path];
  }
  need(object(input.reservation) && input.reservation.compile_authorized===true &&
       input.reservation.transport_authorized===true &&
       hex40(input.reservation.checkpoint_commit) &&
       input.reservation.candidate_controls_parent===publication.commit &&
       input.reservation.automatic_retry===false &&
       input.reservation.actual_candidate===null && input.reservation.actual_run===null &&
       input.reservation.actual_job===null, "Separate durable Root reservation; actual tuple pending");
  need(compileReservation.authorized===false && compileReservation.status==="TEMPLATE_NOT_RESERVED" &&
       transportReservation.authorized===false && transportReservation.status==="TEMPLATE_NOT_RESERVED" &&
       compileReservation.Root_reservation_commit===null &&
       transportReservation.Root_reservation_commit===null, "Unconsumed frozen reservation templates");
  need(same(dispatch.controls_sha256,Object.fromEntries(
       Object.entries(plan.frozen_controls).map(([p,pin])=>[p,pin.sha256]))),
       "Complete frozen dispatch control hashes");
  need(dispatch.operations_commit===null && dispatch.source_manifest_sha256===null &&
       dispatch.actual_candidate===null && dispatch.activation_authorized===false,
       "Unbound dispatch template");
  need(dispatch.plan_sha256===describe(input.raws["plan.json"]).sha256 &&
       dispatch.transport_plan_sha256===describe(input.raws["transport/transport_plan.json"]).sha256 &&
       transport.compile_plan.sha256===dispatch.plan_sha256 &&
       transport.coordinator.sha256===dispatch.coordinator_sha256,
       "Plan, coordinator and transport bindings");
  need(compileReservation.scope===plan.scope && compileReservation.module===MODULE &&
       compileReservation.source_bytes===SOURCE.bytes &&
       compileReservation.source_sha256===SOURCE.sha256 &&
       compileReservation.plan_sha256===dispatch.plan_sha256 &&
       compileReservation.new_source_compile_limit===1 &&
       compileReservation.same_object_kernel_limit===1 &&
       compileReservation.fresh_axiom_audit_limit===1 &&
       compileReservation.old_import_compile_limit===0 &&
       compileReservation.old_import_kernel_replay_limit===0 &&
       compileReservation.old_scope_reentry===false, "Exact compile allowance");
  need(transportReservation.protocol===transport.protocol &&
       transportReservation.compile_scope_id===plan.scope &&
       transportReservation.producer_limit===1 && transportReservation.original_limit===1 &&
       transportReservation.observer_limit===1 && transportReservation.decoder_limit===1 &&
       transportReservation.archive_limit===0 && transportReservation.old_scope_reentry===false,
       "Exact future transport allowance");
  const encode=x=>JSON.stringify(x,null,2)+"\n";
  dispatch.status="ROOT_FINALIZED_EXACT_CURRENT_OPERATIONS_CONTROLS";
  dispatch.operations_commit=publication.commit;
  dispatch.source_manifest_sha256=describe(input.raws["source_manifest.json"]).sha256;
  dispatch.review_records=reviewPins;
  controls["dispatch.json"]=encode(dispatch);
  compileReservation.authorized=true;
  compileReservation.status=compileReservation.required_runtime_status;
  compileReservation.dispatch_sha256=describe(controls["dispatch.json"]).sha256;
  compileReservation.Root_reservation_commit=input.reservation.checkpoint_commit;
  compileReservation.candidate_controls_parent=publication.commit;
  controls["Root_compile_reservation.json"]=encode(compileReservation);
  transportReservation.authorized=true;
  transportReservation.status=transportReservation.required_runtime_status;
  transportReservation.compile_authorization_sha256=describe(controls["Root_compile_reservation.json"]).sha256;
  transportReservation.Root_reservation_commit=input.reservation.checkpoint_commit;
  transportReservation.candidate_controls_parent=publication.commit;
  controls["Root_transport_reservation.json"]=encode(transportReservation);
  const workflowPath="workflow.yml.draft";
  need(fileMap.has(workflowPath) && own(input.raws,workflowPath), "Frozen workflow template");
  exactPin(input.raws[workflowPath],fileMap.get(workflowPath),"Frozen workflow template");
  const token=contract.workflow_only_substitution.token;
  need(token==="__ROOT_CURRENT_COMPILE_RESERVATION_SHA256_PENDING__" &&
       input.raws[workflowPath].split(token).length===2, "One exact workflow substitution");
  const workflow=input.raws[workflowPath].replace(token,describe(controls["Root_compile_reservation.json"]).sha256);
  need(same(Object.keys(controls).sort(),contract.required_additions.slice().sort()),"Exact six control outputs");
  return {
    schema:"p196.original196_depth_four_tail_obstruction0001.first_compile0002.finalized_candidate_controls.v1",
    status:"PREPARED_NOREF_CANDIDATE_CONTROLS_NOT_ACTIVATED",
    sole_parent:publication.commit,prefix:PREFIX,
    controls,workflow:{path:plan.workflow,raw:workflow,identity:describe(workflow)},
    identities:Object.fromEntries(Object.entries(controls).map(([p,raw])=>[p,describe(raw)])),
    workflow_substitutions:1,unchanged_package_paths_required:true,
    Root_reservation_commit:input.reservation.checkpoint_commit,
    actual_candidate:null,actual_run:null,actual_job:null,
    branch_calls:0,subject_calls:0,intake_calls:0,activation_authorized:false
  };
}
