function reviewEarlierHeadOwner(I) {
 const H=I.hash, rows=[], add=(name,pass)=>rows.push({name,pass:!!pass}), eq=(name,a,b)=>add(name,JSON.stringify(a)===JSON.stringify(b));
 const fp=(b,p)=>{const q=H.fingerprint(b);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob_sha1===p.git_blob_sha1;};
 const parse=r=>JSON.parse(r.body), F=I.files, O=I.origins, D=I.delta;
 for(const [name,r]of Object.entries(F))add("whole own member "+name,fp(r.body,r.pin));
 for(const [name,r]of Object.entries(O))add("whole direct metadata origin "+name,fp(r.body,r.pin));
 const textDelta=(raw,groups,reverse)=>{let x=raw;for(const g of reverse?[...groups].reverse():groups){const from=reverse?g.new_text:g.old_text,to=reverse?g.old_text:g.new_text;const n=x.split(from).length-1;if(n!==g.occurrences)throw Error("cardinality "+g.label);x=x.split(from).join(to);}return x;};
 eq("exact thirteen runner groups",D.runner.groups.length,13);
 eq("exact eight workflow groups",D.workflow.groups.length,8);
 for(const [kind,path,origin]of [["runner","HOSTED_RUNNER.py","actual_failed_baseline_runner"],["workflow","WORKFLOW.yml","actual_failed_baseline_workflow"]]){
  eq("whole forward "+kind,textDelta(O[origin].body,D[kind].groups,false),F[path].body);
  eq("whole inverse "+kind,textDelta(F[path].body,D[kind].groups,true),O[origin].body);
 }
 function apply(base,ops,orders){
  let root=JSON.parse(JSON.stringify(base));
  const parts=p=>{if(!p.startsWith("/")||p==="")throw Error("non-root metadata path required");return p.slice(1).split("/").map(v=>v.replace(/~1/g,"/").replace(/~0/g,"~"));};
  for(const op of ops){const ps=parts(op.path),key=ps.pop(),parent=ps.reduce((o,k)=>o[k],root);if(op.op==="remove"){if(Array.isArray(parent))parent.splice(+key,1);else delete parent[key];}else if(op.op==="add"||op.op==="replace"){const v=JSON.parse(JSON.stringify(op.value));if(op.op==="add"&&Array.isArray(parent))parent.splice(+key,0,v);else parent[key]=v;}else throw Error("operation "+op.op);}
  for(const order of orders){const ps=order.path===""?[]:parts(order.path);const prior=ps.reduce((o,k)=>o[k],root);if(order.keys.length!==Object.keys(prior).length||order.keys.some(k=>!Object.prototype.hasOwnProperty.call(prior,k)))throw Error("order member mismatch");const next=Object.fromEntries(order.keys.map(k=>[k,prior[k]]));if(ps.length){const key=ps.pop();ps.reduce((o,k)=>o[k],root)[key]=next;}else root=next;}
  return JSON.stringify(root,null,2)+"\n";
 }
 const docs=[["plan","actual_failed_baseline_plan",O.current_plan],["manifest","actual_failed_baseline_manifest",O.current_manifest],["template","actual_failed_baseline_template",F["ACTIVATION.template.json"]],["installation","actual_failed_baseline_installation",F["INSTALLATION.json"]]];
 let ops=0,orders=0;
 for(const [name,base,curr]of docs){const d=D.metadata[name];ops+=d.forward.length+d.inverse.length;orders+=d.forward_orders.length+d.inverse_orders.length;eq("whole metadata forward "+name,apply(parse(O[base]),d.forward,d.forward_orders),curr.body);eq("whole metadata inverse "+name,apply(parse(curr),d.inverse,d.inverse_orders),O[base].body);add("non-root operation map "+name,[...d.forward,...d.inverse].every(x=>x.path!==""&&x.path.startsWith("/")));}
 eq("four document metadata inventory",docs.length,4);eq("complete metadata operations",ops,384);eq("complete metadata key orders",orders,20);eq("no root replacement",D.metadata_root_replacements,0);
 const P=parse(O.current_plan),p0=parse(O.actual_failed_baseline_plan),M=parse(O.current_manifest),m0=parse(O.actual_failed_baseline_manifest),T=parse(F["ACTIVATION.template.json"]),t0=parse(O.actual_failed_baseline_template),J=parse(F["INSTALLATION.json"]);
 for(const k of ["providers","graph","topological_order","standard_runtime_roots"])eq("exact plan closure "+k,P[k],p0[k]);
 for(const k of ["rows","topological_order","categories","archives","physical_git_inputs"])eq("exact transport closure "+k,M[k],m0[k]);
 eq("closure cardinalities",[Object.keys(P.providers).length,M.rows.length,M.physical_git_inputs.length,Object.keys(M.archives).length],[127,127,99,1]);
 eq("provider byte totals",[M.raw_totals.provider_sources,M.raw_totals.provider_objects],[m0.raw_totals.provider_sources,m0.raw_totals.provider_objects]);
 const runner=F["HOSTED_RUNNER.py"].body,wf=F["WORKFLOW.yml"].body,oldRunner=O.actual_failed_baseline_runner.body;
 const targetLine=runner.match(/^TARGETS = json.loads\((.+)\)$/m);if(!targetLine)throw Error("TARGETS missing");
 const targets=JSON.parse(JSON.parse(targetLine[1]));eq("sole target",targets.length,1);const q=targets[0];
 const source=O.source,audit=O.full_literal_audit,peer=parse(O.current_peer_publication);
 eq("target module",q.module,"Actual196FiveNineEightEarlierHeadRefinementCore");
 eq("source target pin",[...q.source_pin,q.source_git_sha1],[source.pin.bytes,source.pin.sha256,source.pin.git_blob_sha1]);
 eq("audit target pin",[...q.audit_pin,q.audit_git_sha1],[audit.pin.bytes,audit.pin.sha256,audit.pin.git_blob_sha1]);
 eq("actual current genuine source authority",q.source_review_blob,O.current_peer_publication.pin.git_blob_sha1);
 eq("genuine source peer target",peer.source,source.pin);eq("genuine source peer full audit",peer.full_literal_audit,audit.pin);
 const commands=text=>text.split("\n").filter(x=>/^#(?:check|print)\b/.test(x)).map(x=>x.trim());
 eq("actual source command inventory",q.source_commands,commands(source.body));eq("actual audit command inventory",q.audit_commands,commands(audit.body));
 eq("six plus six source/audit queries",[q.source_queries.length,q.audit_queries.length],[6,6]);
 eq("three full literal declarations",q.literal_declarations,3);
 eq("actual source import",q.source_imports,source.body.match(/^import (.+)$/gm).map(x=>x.slice(7)));
 eq("actual audit import",q.audit_imports,audit.body.match(/^import (.+)$/gm).map(x=>x.slice(7)));
 eq("three gates unchanged",q.required_leaf_stage_order,["compile","default_replay","full_literal_audit"]);
 add("target descriptor disabled",q.enabled===false&&q.activation_authority==="NONE_DISABLED_DESCRIPTOR_ONLY"&&T.enabled===false);
 const planPin=O.current_plan.pin,manifestPin=O.current_manifest.pin;
 eq("plan source metadata",[P.target.source.bytes,P.target.source.sha256,P.target.source.git_blob],[source.pin.bytes,source.pin.sha256,source.pin.git_blob_sha1]);
 eq("plan audit metadata",[P.target.audit.bytes,P.target.audit.sha256,P.target.audit.git_blob],[audit.pin.bytes,audit.pin.sha256,audit.pin.git_blob_sha1]);
 eq("manifest plan binding",[M.selected_plan.bytes,M.selected_plan.sha256,M.selected_plan.git_blob],[planPin.bytes,planPin.sha256,planPin.git_blob_sha1]);
 eq("template manifest binding",T.closed_manifest_pin,[manifestPin.bytes,manifestPin.sha256]);
 eq("template source-peer binding",T.current_source_review_pin,[O.current_peer_publication.pin.bytes,O.current_peer_publication.pin.sha256]);
 eq("template runner/workflow hashes",[T.approved_runner_sha256,T.approved_workflow_sha256],[F["HOSTED_RUNNER.py"].pin.sha256,F["WORKFLOW.yml"].pin.sha256]);
 eq("unchanged runtime limits",T.limits,t0.limits);eq("unchanged whole-run budget",T.runner_budget_seconds,t0.runner_budget_seconds);
 eq("unchanged runtime and official checker",T.fresh_runtime,t0.fresh_runtime);eq("unchanged artifact permission policy",T.artifact_transport,t0.artifact_transport);
 const runtime=O.runtime.pin;const alias=J.operative_files.filter(x=>x.role==="standard_runtime_pins_required_alias");
 eq("one required standard-runtime alias",alias.length,1);
 eq("required runtime physical identity",[alias[0].bytes,alias[0].sha256,alias[0].git_blob_sha1],[runtime.bytes,runtime.sha256,runtime.git_blob_sha1]);
 eq("required runtime physical path",alias[0].path,I.descriptor.root+"/STANDARD_LIBRARY_PINS.json");
 add("runner actually requests that standard alias",runner.includes('self.fetch_source(commit, PACKET + "/STANDARD_LIBRARY_PINS.json"'));
 eq("required runtime template pin",T.standard_pins_sha256,runtime.sha256);
 eq("runtime binding inventory",Object.keys(parse(O.runtime).files).length,1476);
 const fresh=["activation_id","approved_preparation_commit","owner_authorization","authority_delta_review","current_consumed_source_record","current_owner_activation","operative_ledger","current_root_ledger","current_genuine_control_review"];
 add("all fresh activation fields null",fresh.every(k=>T[k]===null));
 add("fresh current-control review not imputed",T.current_control_review_pin===null);
 eq("source-hash activation path",T.activation_path,I.descriptor.root+"/activations/"+source.pin.sha256+".json");
 eq("source-hash permanent claim path",T.claim_path,"research/checkpoints/owner-native-verification/claims/"+source.pin.sha256+".json");
 add("workflow only exact source-hash activation push",wf.includes("      - "+T.activation_path)&&wf.includes("      - main"));
 add("executing workflow identity joined",runner.includes("/"+I.descriptor.workflow_path+"@refs/heads/main"));
 add("authenticated main identity guards retained",runner.includes('os.environ.get("GITHUB_WORKFLOW_SHA") == os.environ["GITHUB_SHA"]')&&runner.includes('os.environ.get("GITHUB_REF") == "refs/heads/main"'));
 add("read-only token permissions and serial gate",wf.includes("  actions: read\n  contents: read")&&wf.includes("group: p196-owner-native-verification-v1")&&wf.includes("cancel-in-progress: false"));
 const prior=T.prior_accounting,fail=prior.earlier_head_original_pre_native_failure,F0=parse(O.old_failure);
 eq("selected prior accounting binds exact new source",prior.selected_target_source_sha256,source.pin.sha256);
 add("runner enforces source-hash scoped accounting",runner.includes('prior["selected_target_source_sha256"] == TARGETS[0]["source_pin"][1]'));
 eq("new source-only lower bound",prior.selected_known_lower_bound_seconds,"0");
 eq("original failure tuple retained",[fail.run_id,fail.job_id,fail.head,fail.attempt],[F0.run,F0.job,F0.head,F0.attempt]);
 eq("old source identity retained",fail.source,F0.source);
 eq("old failure receipt identity retained",fail.failure_record,O.old_failure.pin);
 eq("old consumed ACT retained",fail.consumed_activation,O.old_activation.pin);
 add("old failure unknown, spent, unrefunded",fail.whole_control_seconds===null&&fail.source_claim_spent===true&&fail.original_source_retry_authorized===false&&fail.refunded===false&&fail.native_proof_started===false);
 const historyLine=runner.match(/prior\.get\("earlier_head_original_pre_native_failure"\) == json\.loads\((\".*\")\),/);
 if(!historyLine)throw Error("exact historical guard missing");
 eq("runner requires entire exact historical failure record",JSON.parse(JSON.parse(historyLine[1])),fail);
 eq("admitted296 identity retained",prior.donor_296_history.accepted_repair02.admission.git_blob_sha1,O.actual296_parent_admission.pin.git_blob_sha1);
 eq("admitted296 metadata actual status",parse(O.actual296_parent_admission).status,"ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
 const expectedAliases={runner:F["HOSTED_RUNNER.py"].pin,workflow:F["WORKFLOW.yml"].pin,template:F["ACTIVATION.template.json"].pin,plan:planPin,manifest:manifestPin,source_peer:O.current_peer_publication.pin,source:source.pin,audit:audit.pin,operative_workflow_alias:F["WORKFLOW.yml"].pin,standard_runtime_pins_required_alias:runtime};
 add("complete ten-file installation identity recipe",J.operative_files.length===10&&J.operative_files.every(x=>{const p=expectedAliases[x.role];return p&&x.bytes===p.bytes&&x.sha256===p.sha256&&x.git_blob_sha1===p.git_blob_sha1&&x.mode==="100644";}));
 return {schema:"p196-independent-replacement-current-control-comparisons-v1",reviewer:"logical952",scope:"Exact EarlierHead disabled owner only",total:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),all_pass:rows.every(r=>r.pass),comparisons:rows,lost_prior_observation:{root_reported:"33 comparisons /8 assessments PASS",raw_evidence:"LOST_AT_RUNTIME_RESET_UNPUBLISHED_UNAVAILABLE",credited_as_current_evidence:false},author_suite_replayed:0,source_suite_replayed:0,native:0,provider:0,ref:0};
}