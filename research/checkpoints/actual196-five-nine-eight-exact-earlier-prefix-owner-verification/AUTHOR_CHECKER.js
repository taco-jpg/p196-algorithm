function checkExactEarlierPrefixOwner(x,H,D) {
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const old=x.old,newer=x.current,c=x.config,S=x.source.pin,A=x.audit.pin,P=x.peer.pin;
 const ot=old.template.json,t=newer.template.json,op=old.plan.json,p=newer.plan.json,om=old.manifest.json,m=newer.manifest.json,ins=newer.installation.json;
 const targets=JSON.parse(JSON.parse(newer.runner.text.match(/^TARGETS = json\.loads\((.*)\)$/m)[1]));
 const target=targets[0],delta=x.delta.json;
 for(const k of ["runner","workflow","plan","manifest","template","installation"]){
  add("Whole current fingerprint "+k,eq(H.fingerprint(newer[k].text),newer[k].pin));
 }
 for(const k of ["runner","workflow"]){
  add(k+" complete forward",D.applyTextGroups(old[k].text,delta[k].groups)===newer[k].text);
  add(k+" complete inverse",D.applyTextGroups(newer[k].text,delta[k].groups,true)===old[k].text);
 }
 for(const k of ["plan","manifest","template","installation"]){
  const d=delta.metadata[k];
  add(k+" whole metadata forward",JSON.stringify(D.applyJsonDelta(old[k].json,d.forward,d.forward_orders),null,2)+"\n"===newer[k].text);
  add(k+" whole metadata inverse",JSON.stringify(D.applyJsonDelta(newer[k].json,d.inverse,d.inverse_orders),null,2)+"\n"===old[k].text);
  add(k+" no root replacement",d.forward.every(o=>o.path!=="")&&d.inverse.every(o=>o.path!==""));
 }
 add("Exact single Python JSON-loaded target",targets.length===1&&target.module===c.module);
 add("Whole current source/audit identity",eq(target.source_pin,[S.bytes,S.sha256])&&target.source_git_sha1===S.git_blob_sha1&&eq(target.audit_pin,[A.bytes,A.sha256])&&target.audit_git_sha1===A.git_blob_sha1);
 add("Source imports sole already-admitted296 parent",eq(target.source_imports,["Actual196FiveNineEightTwoStepPredecessorCore"])&&eq(target.source_imports,[...x.source.text.matchAll(/^import (.+)$/gm)].map(v=>v[1])));
 add("Audit module matches current source",eq(target.audit_imports,[c.module])&&eq(target.audit_imports,[...x.audit.text.matchAll(/^import (.+)$/gm)].map(v=>v[1])));
 add("Exact current six source commands",eq(target.source_commands,x.source.text.match(/^#(?:check|print) .+$/gm))&&target.source_queries.length===6);
 add("Exact current six full-audit commands",eq(target.audit_commands,x.audit.text.match(/^#(?:check|print) .+$/gm))&&target.audit_queries.length===6);
 add("Three complete source and literal declarations",target.public_theorem_declarations===3&&target.literal_declarations===3&&target.predicate_declarations===0&&p.target.full_theorem_count===3);
 add("All public6/10/10 recorded",eq(p.target.public_endpoints.map(z=>[z.inputs,z.full_inputs]),[[6,6],[10,10],[10,10]]));
 add("Actual current source-peer body and publication",target.source_review_blob===P.git_blob_sha1&&target.source_review_publication===c.peer_publication&&target.source_review_path===c.source_root+"/CURRENT_SOURCE_REVIEW.json"&&eq(t.current_source_review_pin,[P.bytes,P.sha256]));
 add("Source source-publication unchanged",target.source_publication===c.source_publication&&t.current_source_authority.source_publication===c.source_publication);
 add("All127 plan provider records byte-equivalent",eq(p.providers,op.providers)&&Object.keys(p.providers).length===127);
 add("All127 closed-manifest rows byte-equivalent",eq(m.rows,om.rows)&&m.rows.length===127);
 add("All99 physical source/part rows byte-equivalent",eq(m.physical_git_inputs,om.physical_git_inputs)&&m.physical_git_inputs.length===99);
 add("One original fixed archive unchanged",eq(m.archives,om.archives)&&Object.keys(m.archives).length===1);
 add("Every provider graph edge and topological position unchanged",eq(p.graph,op.graph)&&eq(p.topological_order,op.topological_order));
 const runtime=new Set(p.standard_runtime_roots),seen=new Set(),missing=[];
 function visit(n){if(runtime.has(n))return;if(seen.has(n))return;seen.add(n);if(!p.graph[n]){missing.push(n);return;}p.graph[n].forEach(visit);}
 visit(c.module);
 add("Exact minimal target cone128nodes127providers",seen.size===128&&missing.length===0&&p.accepted_provider_count===127&&p.pending_provider_count===0&&p.node_count===128);
 add("Provider categories and byte totals unchanged",eq(m.categories,om.categories)&&m.raw_totals.provider_sources===1582360&&m.raw_totals.provider_objects===104131872);
 add("Current target byte totals rebound",m.raw_totals.target_source===S.bytes&&m.raw_totals.target_audit===A.bytes);
 add("Current selected-plan pins agree everywhere",m.selected_plan.git_blob===newer.plan.pin.git_blob_sha1&&target.source_plan_git_sha1===newer.plan.pin.git_blob_sha1&&t.physical_custody_sha256===newer.plan.pin.sha256&&newer.runner.text.includes('PHYSICAL_CUSTODY_GIT = "'+newer.plan.pin.git_blob_sha1+'"'));
 add("Current closed manifest pin exact",eq(t.closed_manifest_pin,[newer.manifest.pin.bytes,newer.manifest.pin.sha256]));
 add("Actual296 admission retained",x.parent_admission.json.source.git_blob_sha1==="a96743e2757510b4977f94797b1ba851f4676fac"&&x.parent_admission.json.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&t.current_provider_addon_authority.git_blob_sha1===ot.current_provider_addon_authority.git_blob_sha1);
 function fn(raw,name){const start=raw.indexOf("def "+name+"(");if(start<0)throw Error(name);const next=raw.slice(start+4).search(/\n(?:def|class) /);return next<0?raw.slice(start):raw.slice(start,start+4+next);}
 for(const n of ["validate_closed_manifest","parse_queries","emit_leaf_failure_excerpt","emit_public_admitted_evidence","main"]){
  add("Exact unchanged engine "+n,fn(newer.runner.text,n)===fn(old.runner.text,n));
 }
 const ownerA=fn(old.runner.text,"validate_owner_authorization"),ownerB=fn(newer.runner.text,"validate_owner_authorization");
 add("Owner guard only fixed workflow-path rebind",ownerB.replace("/"+c.workflow+"@refs/heads/main","/"+old.installation.json.workflow_path+"@refs/heads/main")===ownerA);
 const classSlice=raw=>raw.slice(raw.indexOf("class Run:"),raw.indexOf("def validate_owner_authorization"));
 const classCurrent=classSlice(newer.runner.text).replace("p196-actual196-exact-earlier-prefix-native-result-v1","p196-actual196-earlier-head-refinement-native-result-v1").replace(c.pass,"PASS_ACTUAL196_EARLIER_HEAD_REFINEMENT_THREE_GATES");
 add("Entire Run class unchanged except descriptive schema/pass label",classCurrent===classSlice(old.runner.text));
 add("Exact unchanged127-provider restoration policy",eq(t.provider_restoration,ot.provider_restoration)&&t.provider_restoration.accepted_modules===127&&t.provider_restoration.provider_compile_count===0&&t.provider_restoration.provider_replay_count===0);
 add("Exact unchanged three native gates",eq(t.required_leaf_actions,["compile","default_replay","full_literal_audit"])&&eq(target.required_leaf_stage_order,t.required_leaf_actions));
 add("Resource bounds exact",eq(t.limits,ot.limits)&&t.runner_budget_seconds===750&&eq(t.fresh_runtime,ot.fresh_runtime));
 add("Authenticated transport and token policy exact",eq(t.current_authority_transport,ot.current_authority_transport)&&eq(t.artifact_transport,ot.artifact_transport));
 add("Read-only official workflow permissions unchanged",newer.workflow.text.includes("permissions:\n  actions: read\n  contents: read"));
 add("Global owner concurrency unchanged",newer.workflow.text.includes("group: p196-owner-native-verification-v1\n  cancel-in-progress: false"));
 add("Single main/path first-entry workflow",newer.workflow.text.includes("branches:\n      - main")&&newer.workflow.text.includes("- "+c.activation_path)&&!newer.workflow.text.includes("workflow_dispatch:"));
 add("Current runner pins agree twice in workflow",newer.workflow.text.split(newer.runner.pin.sha256).length===3&&t.approved_runner_sha256===newer.runner.pin.sha256&&t.approved_workflow_sha256===newer.workflow.pin.sha256);
 add("New distinct activation/source claim key",t.claim_path===c.claim_path&&t.activation_path===c.activation_path&&c.claim_path.includes(S.sha256)&&!c.claim_path.includes(x.old_source.pin.sha256));
 add("All fresh operative authority null",["approved_preparation_commit","activation_id","current_control_review_pin","required_actor","owner_authorization","legacy_preflight","authority_delta_review","current_consumed_source_record","current_owner_activation","operative_ledger","current_root_ledger","current_genuine_control_review","physical_installation"].every(k=>t[k]===null)&&t.enabled===false&&target.enabled===false);
 const past=t.prior_accounting.earlier_head_original_pre_native_failure;
 add("Original failed source claim stays spent",past.source.git_blob_sha1===x.old_source.pin.git_blob_sha1&&past.source_claim_spent===true&&past.original_source_retry_authorized===false&&past.permanent_source_claim===x.failure.json.permanent_claim);
 add("Original whole duration remains unknown without refund",past.whole_control_seconds===null&&past.native_proof_started===false&&past.refunded===false&&past.unknown_duration==="UNQUANTIFIED_PENDING_COMPLETE_ORIGINAL_ARTIFACT_RECEIPT");
 add("Source-specific unentered lower never substitutes old unknown",t.prior_accounting.selected_target_source_sha256===S.sha256&&t.prior_accounting.selected_known_lower_bound_seconds==="0"&&t.prior_accounting.selected_target_status===c.prior_status&&newer.runner.text.includes('prior["selected_target_source_sha256"] == TARGETS[0]["source_pin"][1]'));
 add("Original failure history is enforced at entry",newer.runner.text.includes('require(prior.get("earlier_head_original_pre_native_failure") == json.loads('+JSON.stringify(JSON.stringify(past))+')'));
 add("Donor once-only history unchanged",eq(t.prior_accounting.donor_296_history,ot.prior_accounting.donor_296_history));
 add("All-time and interrupted-history unknowns preserved",t.prior_accounting.prior_consumed_seconds===null&&t.prior_accounting.all_research_seconds===null&&t.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
 add("Ledger whole metadata retains the exact old unknown attempt",x.ledger.json.unquantified_control_attempts.some(e=>e.run===52852304701&&e.whole_elapsed_seconds===null&&e.record.git_blob_sha1===x.failure.pin.git_blob_sha1));
 const files=ins.operative_files;
 add("Ten unique concrete operative installation files",files.length===10&&new Set(files.map(f=>f.path)).size===10);
 const runtimeRow=files.find(f=>f.role==="standard_runtime_pins_required_alias");
 add("Missing runtime alias now explicit in installation map",runtimeRow&&runtimeRow.path===c.root+"/STANDARD_LIBRARY_PINS.json"&&runtimeRow.git_blob_sha1===x.runtime.pin.git_blob_sha1&&runtimeRow.sha256===x.runtime.pin.sha256&&runtimeRow.bytes===298950);
 add("Runtime body agrees with executed runner constant",newer.runner.text.includes('STANDARD_PINS = ('+x.runtime.pin.bytes+', "'+x.runtime.pin.sha256+'")')&&t.standard_pins_sha256===x.runtime.pin.sha256);
 const required=[
  ["runner",c.root+"/HOSTED_RUNNER.py",newer.runner.pin],
  ["workflow",c.root+"/WORKFLOW.yml",newer.workflow.pin],
  ["template",c.root+"/ACTIVATION.template.json",newer.template.pin],
  ["plan",c.root+"/SELECTED127_DEPENDENCY_PLAN.json",newer.plan.pin],
  ["manifest",c.root+"/CLOSED_ACCEPTED_OBJECT_MANIFEST.json",newer.manifest.pin],
  ["source_peer",c.root+"/CURRENT_SOURCE_REVIEW.json",P],
  ["source",c.root+"/"+target.source_archive_path,S],
  ["audit",c.root+"/"+target.audit_archive_path,A],
  ["operative_workflow_alias",c.workflow,newer.workflow.pin]
 ];
 for(const [role,path,pin] of required)add("Complete required installation pin "+role,files.some(f=>f.role===role&&f.path===path&&f.bytes===pin.bytes&&f.sha256===pin.sha256&&f.git_blob_sha1===pin.git_blob_sha1));
 add("Only current control review remains Root-provided",ins.required_root_preparation_files.length===1&&ins.required_root_preparation_files[0].path===c.root+"/CURRENT_CONTROL_REVIEW.json"&&ins.required_root_preparation_files[0].pin===null);
 add("External86 aliases and13 fixed donor inputs unchanged",eq(ins.required_external_provider_aliases,old.installation.json.required_external_provider_aliases)&&eq(ins.required_immutable_donor_inputs,old.installation.json.required_immutable_donor_inputs));
 add("All concrete PACKET fetch obligations covered",["HOSTED_RUNNER.py","WORKFLOW.yml","SELECTED127_DEPENDENCY_PLAN.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","CURRENT_SOURCE_REVIEW.json","STANDARD_LIBRARY_PINS.json",target.source_archive_path,target.audit_archive_path].every(path=>files.some(f=>f.path===c.root+"/"+path)));
 add("Current descriptor is disabled with no prepared ACT",ins.source_claim_and_ACT_to_add_only_later.claim_and_ACT_commit===null&&ins.preparation_commit===null&&ins.genuine_current_control_review_to_bind===null);
 return{schema:"P196_EXACT_EARLIER_PREFIX_OWNER_AUTHOR_CURRENT_CHECKS_V1",status:checks.every(v=>v.pass)?"PASS":"FAIL",comparisons:checks.length,passed:checks.filter(v=>v.pass).length,failed:checks.filter(v=>!v.pass),checks,source:S,audit:A,source_peer:P,baseline_runner:old.runner.pin,current_runner:newer.runner.pin,old_suites_repeated:0,Python_or_Lean_execution:0,provider_payload_reads:0,native:0,ref:0};
}