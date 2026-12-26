function verifyRootNativeControl(c, fp) {
  const cases={
    three:{commit:"7649e7468c3899cb787968d7bfd46286de097e38",tree:"6b7e0a2a6d35575d0fdc27dcdc5f3c6ca20b7cf2",packet:"e4b44b64c0c1923f293f27ebd8eb4fa1c156de8d",parent:"14e4cced6bd665136d39dd93e5d1ee703e8fe244",status:"PASS_FOURTEEN_FOURTH_PRUNING_FIFTH51_SOURCE_CONTROL_REVIEW_INACTIVE",scope:{accepted_inputs:51,new_modules:3,new_endpoints:3,native_stages:9},files:2364,code:5,fence:2,task:"p196-r64-fourteen-fourth-pruning-fifth-native-51-3-3",branch:"research/f86-fourteen-fourth-pruning-fifth-native-20261225",baseline:"original50",accepted_old:50,nodes:54,edges:90,admission_file:"ROOT_NATIVE_ACCEPTANCE.json",admission_commit:"d2bba2f512ddcb61104cb56683a7eb53519301fb",new_input_source_sha:"3aa17fe71594824f6153cceddd4d3332d482651fbb76f4be87e31f0e2fb24a31",new_input_object_sha:"e7a2f6ee5dbea1cbe5eaf05d4c083528c747ccd60f1d6f723440c25afb8778ce",new_input_object_bytes:3217248,handoff:"ACCEPTED51_HANDOFF.json",author_checks:14207},
    four:{commit:"fb21352e50e39bf6f7cd8080e47a1a863723455f",tree:"523fb5d1cd5d6438024d7a528c83607d05cdfcd0",packet:"0b403b8e36099f811c6b760cd6be06b269dbe058",parent:"7336894423f436fc56f762c43ab3be92ac1fd31b",status:"PASS_EIGHT18_TWELFTH_FOURTEENTH_REPAIR48_SOURCE_CONTROL_REVIEW_INACTIVE",scope:{accepted_inputs:48,new_modules:4,new_endpoints:4,native_stages:12},files:2803,code:18,fence:3,task:"p196-r64-eight18-twelfth-fourteenth-repair-native-48-4-4",branch:"research/f86-eight18-twelfth-fourteenth-repair-native-20261225",baseline:"prior/five_actual",accepted_old:47,nodes:52,edges:88,admission_file:"accepted_seven/ROOT_NATIVE_ACCEPTANCE.json",admission_commit:"8d7ee726bbca1c4dd3ae6cddbdaac75e507106f7",new_input_source_sha:null,new_input_object_sha:"d00b627f507d801d439ee9ab4004214d846dd3f13c017968f4ce9896f0a32b7f",new_input_object_bytes:1721120,handoff:"ACCEPTED48_HANDOFF.json",author_checks:11330}
  };
  const e=cases[c.kind]; if(!e)throw Error("Unknown exact current gate");
  const checks=[],ck=(name,passed)=>checks.push({name,passed:!!passed});
  const stable=v=>Array.isArray(v)?v.map(stable):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])])):v;
  const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b)),J=p=>JSON.parse(c.texts[p]);
  const p=J("gate_pins.json"),r=JSON.parse(c.review_text),req=J("CONTROL_REVIEW_REQUIREMENTS.json");
  const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
  ck("genuine exact approval status",r.schema===1&&r.status===e.status);
  ck("whole genuine report binding",["bytes","sha256","git_blob_sha1"].every(k=>fp(c.review_text)[k]===c.review_binding[k]));
  ck("current raw candidate",c.candidate.sha===e.commit&&c.candidate.tree.sha===e.tree&&eq(c.candidate.parents.map(x=>x.sha),[e.parent]));
  ck("review binds current candidate",r.candidate.commit===e.commit&&r.candidate.tree===e.tree&&(r.candidate.packet_tree||r.candidate.packet)===e.packet);
  ck("genuine review raw ancestry",c.review_commit.sha===c.expected_review_commit&&eq(c.review_commit.parents.map(x=>x.sha),[e.commit])&&c.review_commit.tree.sha===c.expected_review_tree);
  ck("inactive scope",p.enabled===false&&eq(p.new_scope,e.scope)&&eq(r.approved_scope,e.scope)&&eq(req.scope,e.scope));
  ck("exact resource limits",eq(p.limits,limits)&&eq(r.approved_limits,limits)&&eq(req.limits,limits));
  ck("exact two-key review descriptor",eq(Object.keys(p.control_review).sort(),["file","sha256"])&&p.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json");
  const imm=Object.fromEntries(Object.entries(p.files).filter(([name])=>name!=="INDEPENDENT_CONTROL_REVIEW.json"));
  ck("whole immutable approval",eq(imm,r.approved_immutable_input_sha256)&&Object.keys(imm).length===e.files-2&&Object.keys(p.files).length===e.files-1);
  const rows=Object.fromEntries(c.rows.map(x=>[x.path,x])),actual=Object.fromEntries(c.packet.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  ck("whole actual Git file universe",!c.packet.truncated&&c.packet.sha===e.packet&&c.rows.length===e.files&&Object.keys(actual).length===e.files&&eq(Object.keys(rows).sort(),Object.keys(actual).sort()));
  for(const [name,b]of Object.entries(rows)){
    const a=actual[name];
    ck("actual Git "+name,a&&a.sha===b.git_blob_sha1&&a.mode==="100644"&&b.mode==="100644"&&a.size===b.bytes);
    ck("pinned exact bytes "+name,b.sha256===(name==="gate_pins.json"?fp(c.texts[name]).sha256:p.files[name]));
  }
  for(const [name,t]of Object.entries(c.texts)){
    const b=fp(t),a=rows[name];ck("whole critical body "+name,a&&["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]));
  }
  const code=req.code_files||req.approved_code_files;
  ck("complete approved code map",code.length===e.code&&Object.keys(r.approved_code_sha256).length===e.code&&eq(r.approved_code_sha256,req.approved_code_sha256)&&code.every(n=>fp(c.texts[n]).sha256===r.approved_code_sha256[n]&&p.files[n]===r.approved_code_sha256[n]));
  ck("exact workflow approval",fp(c.texts["WORKFLOW.yml"]).sha256===r.approved_workflow_sha256&&p.files["WORKFLOW.yml"]===r.approved_workflow_sha256);
  ck("exact accepted-input handoff",p.files[e.handoff]===r.approved_input_handoff_sha256);
  const m=J("accepted_imports.json"),old=J(e.baseline+"/accepted_imports.json"),last=m.imports.at(-1),admission=J(e.admission_file);
  ck("old accepted inputs exactly preserved",old.imports.length===e.accepted_old&&m.imports.length===e.scope.accepted_inputs&&eq(m.imports.slice(0,e.accepted_old),old.imports));
  ck("one genuine original admission appended",last.original_acceptance.commit===e.admission_commit&&admission.accepted_modules===1&&admission.accepted_endpoints===1&&admission.accepted_inputs_before===e.accepted_old&&admission.branch_closure_count_after===e.scope.accepted_inputs);
  ck("exact accepted original object",last.object.sha256===e.new_input_object_sha&&last.object.bytes===e.new_input_object_bytes);
  if(e.new_input_source_sha)ck("exact accepted original source",last.source.sha256===e.new_input_source_sha);
  ck("original receipt matches held native admission",fp(c.texts[e.admission_file]).sha256===c.original_admission_binding.sha256&&fp(c.texts[e.admission_file]).bytes===c.original_admission_binding.bytes);
  const cl=J("EXACT_SOURCE_CLOSURE.json"),es=J("ENDPOINTS.json").endpoints;
  ck("complete exact source graph",cl.total_nodes===e.nodes&&Object.keys(cl.graph).length===e.nodes&&cl.project_edges===e.edges&&cl.standard_edges===5&&cl.accepted_inputs===e.scope.accepted_inputs&&cl.new_modules===e.scope.new_modules&&cl.endpoints===e.scope.new_endpoints);
  ck("exact ordered targets and endpoints",p.targets.length===e.scope.new_modules&&es.length===e.scope.new_endpoints&&eq(p.targets.map(t=>t.module),es.map(t=>t.module)));
  const available=new Set(m.imports.map(x=>x.module));
  for(let i=0;i<p.targets.length;i++){
    const t=p.targets[i],end=es[i],a=p.source_authorities[t.module],sr=J(a.file),source=c.texts[t.source_file],audit=c.texts[t.audit_file];
    ck("sequential dependency "+t.module,!available.has(t.module)&&t.source_imports.every(x=>available.has(x)));
    available.add(t.module);
    ck("genuine source identity "+t.module,sr.status==="PASS_UNCOMPILED"&&sr.module===t.module&&sr.endpoint===t.endpoints[0]&&sr.original_binders===17&&sr.original_premises===14&&sr.conclusion_implications===5&&(sr.native_acceptance===null||sr.native_acceptance===false));
    ck("whole source review binding "+t.module,fp(c.texts[a.file]).sha256===a.sha256&&fp(c.texts[a.file]).bytes===a.bytes);
    ck("full original source and audit types "+t.module,source.includes(sr.complete_source_type)&&audit.includes(sr.complete_literal_audit_type)&&end.literal_type===sr.complete_source_type&&end.audit_literal_type===sr.complete_literal_audit_type);
    ck("exact current source/audit bytes "+t.module,fp(source).sha256===t.source_sha256&&fp(source).bytes===t.source_bytes&&fp(audit).sha256===t.audit_sha256&&fp(audit).bytes===t.audit_bytes);
    ck("no proof escape "+t.module,!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(source)&&!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(audit));
    ck("single original endpoint "+t.module,t.endpoints.length===1&&end.endpoint===t.endpoints[0]&&end.original_binders===17&&end.original_premises===14&&end.conclusion_implications===5);
  }
  const native=J("NATIVE_BODY_BINDING.json"),body=c.texts[native.current_file],before=c.texts[native.baseline_file];
  function extract(s){const a=s.indexOf(native.begin_marker),b=s.indexOf(native.end_marker,a);if(a<0||b<0)throw Error("Native unit markers missing");return s.slice(a,b);}
  const unit=extract(body),oldunit=extract(before);
  ck("unchanged bounded native unit",unit===oldunit&&fp(unit).bytes===3921&&fp(unit).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
  ck("exact inherited runtime",eq(p.runtime,c.original_runtime)&&p.runtime.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&p.runtime.checker_binary_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&p.runtime.actual_runtime_entry_count===5151);
  ck("fixed runtime inventory",p.runtime.inventory.sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&p.files[p.runtime.inventory.file]===p.runtime.inventory.sha256);
  ck("whole controller and workflow inverses checked",c.inverse.whole_forward_inverse&&c.inverse.controller===(c.kind==="three"?8:15)&&c.inverse.workflow===(c.kind==="three"?8:9));
  const claim=c.live_claim;
  ck("fresh actual owned fence",claim.taskId===e.task&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.status==="active"&&claim.fence===e.fence&&p.native_task_fence===e.fence&&claim.updatedAt<=c.observed_at_ms&&claim.expiresAt>c.observed_at_ms&&claim.expiresAt-claim.updatedAt===900000);
  ck("unused exact first-push route",c.unused_branch.error_code==="NOT_FOUND"&&p.proposed_branch===e.branch&&p.proposed_workflow===".github/workflows/"+e.branch.replace("research/","research-")+".yml");
  ck("actual independent DATA checks",c.independent_checks.status.startsWith("PASS")&&c.independent_checks.failed_count===0&&c.independent_checks.check_count===c.expected_independent_check_count&&c.independent_checks.author_check_count===e.author_checks&&c.independent_checks.author_report_exact_reproduced===true);
  ck("whole genuine review packet read",c.review_reads.length===c.expected_review_file_count&&c.review_reads.every(x=>x.whole_body_read&&x.bytes>=0&&typeof x.sha256==="string"&&typeof x.git_blob_sha1==="string"));
  ck("review has no native admission",r.native_acceptance===null||r.native_acceptance===false);
  const failed=checks.filter(x=>!x.passed);
  return {schema:1,status:failed.length?"FAIL_ROOT_CURRENT_NATIVE_CONTROL_AUTHENTICATION":"PASS_ROOT_CURRENT_NATIVE_CONTROL_AUTHENTICATION",kind:c.kind,check_count:checks.length,failed,checks,scope:e.scope,live_claim:claim,observed_at_ms:c.observed_at_ms,original_provider_requests:0,native_processes:0,qualification:"Control authentication only. Whole critical and genuine review bodies were read; other inherited or binary rows are authenticated through their exact actual Git identities and genuine immutable review bindings. Native admission requires the actual original compilation, official replay and full imported audit."};
}

