function checkLower8Repair02(I,H,U) {
 const rows=[],add=(name,pass)=>rows.push({name,pass:!!pass});
 const eq=(name,a,b)=>add(name,JSON.stringify(a)===JSON.stringify(b));
 const parse=x=>JSON.parse(x.body),json=x=>JSON.stringify(x,null,2)+"\n";
 const B=I.baseline,F=I.current,D=parse(F["EXACT_CONTROL_DELTA.json"]);
 const T=parse(F["ACTIVATION.TEMPLATE.json"]),C=parse(F["PROVIDER_CLOSURE.json"]),J=parse(F["INSTALLATION.json"]);
 const t=parse(B["ACTIVATION.TEMPLATE.json"]),c=parse(B["PROVIDER_CLOSURE.json"]),j=parse(B["INSTALLATION.json"]);
 for(const [name,x]of Object.entries(F))eq("current whole immutable "+name,H.fingerprint(x.body),x.pin);
 for(const [name,x]of Object.entries(I.origins))eq("whole current input "+name,H.fingerprint(x.body),x.pin);
 eq("one runner group",D.runner.groups.length,1);
 eq("four workflow contexts",D.workflow.groups.length,4);
 for(const [kind,path]of [["runner","HOSTED_RUNNER.py"],["workflow","WORKFLOW.yml"]]){
  eq("whole forward "+kind,U.applyTextGroups(B[path].body,D[kind].groups),F[path].body);
  eq("whole inverse "+kind,U.applyTextGroups(F[path].body,D[kind].groups,true),B[path].body);
 }
 let operationCount=0,orderCount=0;
 for(const [key,path]of [["template","ACTIVATION.TEMPLATE.json"],["provider_closure","PROVIDER_CLOSURE.json"],["installation","INSTALLATION.json"]]){
  const patch=D.metadata[key];
  eq("whole metadata forward "+key,json(U.applyJsonDelta(parse(B[path]),patch.forward,patch.forward_orders)),F[path].body);
  eq("whole metadata inverse "+key,json(U.applyJsonDelta(parse(F[path]),patch.inverse,patch.inverse_orders)),B[path].body);
  add("nonroot metadata "+key,[...patch.forward,...patch.inverse].every(x=>x.path.startsWith("/")));
  operationCount+=patch.forward.length+patch.inverse.length;
  orderCount+=patch.forward_orders.length+patch.inverse_orders.length;
 }
 eq("metadata operations",operationCount,218);eq("metadata key orders",orderCount,10);
 const decode=body=>{const line=body.match(/^TARGETS = json.loads\((.+)\)$/m);if(!line)throw Error("TARGETS missing");return JSON.parse(JSON.parse(line[1]));};
 const targets=decode(F["HOSTED_RUNNER.py"].body),oldTargets=decode(B["HOSTED_RUNNER.py"].body);
 eq("sole module",targets.map(x=>x.module),oldTargets.map(x=>x.module));
 const q=targets[0],q0=oldTargets[0],source=I.origins.source,audit=I.origins.audit,peer=I.origins.source_peer;
 eq("current source triple",[...q.source_pin,q.source_git_sha1],[source.pin.bytes,source.pin.sha256,source.pin.git_blob_sha1]);
 eq("unchanged full audit triple",[...q.audit_pin,q.audit_git_sha1],[audit.pin.bytes,audit.pin.sha256,audit.pin.git_blob_sha1]);
 eq("current genuine Cap peer",q.source_review_blob,peer.pin.git_blob_sha1);
 eq("actual peer publication",q.source_review_publication,I.peerPublication);
 eq("actual source publication",q.source_origin_publication,I.sourcePublication);
 eq("peer binds exact current source",parse(peer).source,source.pin);
 eq("peer binds full audit",parse(peer).full_literal_audit,audit.pin);
 eq("retained current source review count",[parse(peer).current_comparisons,parse(peer).current_assessments],[25,8]);
 const commands=s=>s.split("\n").filter(x=>/^#(?:check|print|eval)\b/.test(x)).map(x=>x.trim());
 eq("current source commands",commands(source.body),q.source_commands);
 eq("full audit commands",commands(audit.body),q.audit_commands);
 for(const k of ["source_imports","source_commands","source_queries","audit_pin","audit_git_sha1","audit_imports","audit_commands","audit_queries","literal_declarations","public_theorem_declarations","predicate_declarations","protected_standard_imports"])eq("retained TARGETS "+k,q[k],q0[k]);
 eq("source commands logging and theorem counts",[q.source_commands.length,q.source_commands.filter(x=>x.startsWith("#eval")).length,q.source_queries.length,q.audit_queries.length,q.literal_declarations],[9,5,4,4,2]);
 for(const k of ["selected_providers","accepted_imports","direct_imports","external","counts","manifest","identities"])eq("unchanged closure "+k,C[k],c[k]);
 eq("closure counts",C.counts,{providers:59,historical_identities:63,parts:244,decoded_bytes:126626576});
 eq("whole unchanged manifest pin",C.manifest,I.origins.manifest.pin);
 eq("whole unchanged identity pin",C.identities,I.origins.identities.pin);
 eq("current source closure join",C.source,source.pin);
 eq("current source-peer closure join",C.source_peer,peer.pin);
 eq("current template source join",T.current_source_authority.source,source.pin);
 eq("current template peer join",T.current_source_authority.source_peer,peer.pin);
 eq("current template source-review origin",T.current_source_authority.source_review_origin,q.source_review_origin);
 eq("current template runner and workflow pins",[T.approved_runner_sha256,T.approved_workflow_sha256],[F["HOSTED_RUNNER.py"].pin.sha256,F["WORKFLOW.yml"].pin.sha256]);
 for(const k of ["limits","runner_budget_seconds","provider_restoration","current_authority_transport","protected_standard_imports"])eq("unchanged operative boundary "+k,T[k],t[k]);
 const nullFields=["activation_id","approved_preparation_commit","current_control_review_pin","owner_authorization","legacy_preflight","authority_delta_review","prior_accounting","operative_ledger","source_consumption_record"];
 add("all fresh authority remains null",T.enabled===false&&nullFields.every(k=>T[k]===null)&&Object.values(J.fresh_authority).every(x=>x===null));
 eq("source claim path",T.claim_path,"research/checkpoints/owner-native-verification/claims/"+source.pin.sha256+".json");
 eq("source activation path",T.activation_path,I.root+"/activations/"+source.pin.sha256+".json");
 eq("same workflow and packet paths",[J.root,J.workflow_path],[I.root,I.workflowPath]);
 eq("required runtime alias count",J.operative_files.filter(x=>x.path===I.root+"/STANDARD_LIBRARY_PINS.json").length,1);
 const aliases={
  [I.root+"/HOSTED_RUNNER.py"]:F["HOSTED_RUNNER.py"].pin,[I.workflowPath]:F["WORKFLOW.yml"].pin,
  [I.root+"/ACTIVATION.TEMPLATE.json"]:F["ACTIVATION.TEMPLATE.json"].pin,
  [I.root+"/PROVIDER_CLOSURE.json"]:F["PROVIDER_CLOSURE.json"].pin,
  [I.root+"/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]:I.origins.manifest.pin,
  [I.root+"/ACCEPTED_OBJECT_IDENTITIES_63.json"]:I.origins.identities.pin,
  [I.root+"/STANDARD_LIBRARY_PINS.json"]:I.origins.runtime.pin,
  [I.root+"/CURRENT_SOURCE_REVIEW.json"]:peer.pin,
  [I.root+"/source/OneEightLow111LowerEightImmediateEndpointCore.lean.txt"]:source.pin,
  [I.root+"/source/OneEightLow111LowerEightImmediateEndpointCoreAudit.lean.txt"]:audit.pin
 };
 eq("ten static installation aliases",J.operative_files.length,10);
 for(const row of J.operative_files){
  const p=aliases[row.path];
  add("exact physical alias "+row.path.slice(row.path.lastIndexOf("/")+1),!!p&&row.bytes===p.bytes&&row.sha256===p.sha256&&row.git_blob_sha1===p.git_blob_sha1&&row.mode==="100644");
 }
 const failure=parse(I.origins.failure),act=parse(I.origins.consumed_activation),claim=parse(I.origins.consumed_claim);
 eq("actual baseline runner/workflow authority",[act.approved_runner_sha256,act.approved_workflow_sha256],[B["HOSTED_RUNNER.py"].pin.sha256,B["WORKFLOW.yml"].pin.sha256]);
 eq("actual baseline control peer",act.current_control_review_pin,[I.origins.baseline_control_peer.pin.bytes,I.origins.baseline_control_peer.pin.sha256]);
 eq("actual failed source claim",[claim.contract.source_git_sha1,claim.activation.git_blob_sha1],[failure.source.git_blob_sha1,I.origins.consumed_activation.pin.git_blob_sha1]);
 eq("actual repair01 failure tuple",[T.repair01_failure_preservation.run_id,T.repair01_failure_preservation.job_id,T.repair01_failure_preservation.head],[failure.run_id,failure.job_id,failure.head]);
 eq("exact repair01 whole charge",T.repair01_failure_preservation.whole_charge_seconds,"38.724942445");
 eq("exact complete compiler log",T.repair01_failure_preservation.complete_compile_log.git_blob_sha1,I.origins.compiler_log.pin.git_blob_sha1);
 eq("original timeout history unchanged",T.original_failure_preservation,t.original_failure_preservation);
 eq("original timeout charge","637.503061235",T.original_failure_preservation.whole_charge_seconds);
 add("both failed claims remain spent",T.original_failure_preservation.source_claim_permanently_consumed===true&&T.repair01_failure_preservation.claim_permanently_consumed===true&&T.repair01_failure_preservation.refunded===false);
 const nanos=s=>BigInt(s.replace(".",""));
 eq("once-only module cost sum",nanos("637.503061235")+nanos("38.724942445")===nanos(T.retained_current_target_whole_costs.known_module_attempts_total),true);
 add("no new charge or fresh ledger",T.retained_current_target_whole_costs.new_charge==="0"&&T.latest_complete_ledger_observation.new_charge_here==="0"&&T.operative_ledger===null);
 eq("complete current ledger pin",T.latest_complete_ledger_observation.pin,I.origins.ledger.pin);
 eq("retained latest lower bound",T.latest_complete_ledger_observation.known_lower_bound_seconds,"17373.54178556799265691986");
 eq("unknown histories retained",T.latest_complete_ledger_observation.unquantified_control_attempts,parse(I.origins.ledger).unquantified_control_attempts);
 return {schema:"p196-lower8-repair02-current-author-comparisons-v1",total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),all_pass:rows.every(x=>x.pass),comparisons:rows,author_only:true,metadata_operations:operationCount,metadata_key_orders:orderCount,old_suite_replays:0,source_suite_replays:0,native:0,provider:0,ref:0};
}
