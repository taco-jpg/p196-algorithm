function verifyRootNativeControl(c, fp) {
  const cases={"departure54":{"commit":"fcc3f7bec77b576160a325b6bb81131437ad66fd","tree":"6ff1049f2cff7d0acb063eef803ee128d473d670","packet":"37fb94be67b0965a56ac266407481db5703c482a","parent":"7eba07a590e6dcf19890edfc1b4631cb06f7d73a","status":"PASS_FOURTEEN_FIRST_DEPARTURE_ZERO_EXCLUSION54_SOURCE_CONTROL_REVIEW_INACTIVE","scope":{"accepted_inputs":54,"new_modules":2,"new_endpoints":2,"native_stages":6},"files":2870,"code":7,"fence":2,"task":"p196-r64-fourteen-first-departure-zero-exclusion-native-54-2-2","branch":"research/f86-fourteen-first-departure-zero-exclusion-native-20261225","baseline":"original53","accepted_old":53,"nodes":56,"edges":92,"admission_file":"admitted_fifteenth/ROOT_NATIVE_ACCEPTANCE.json","admission_commit":"1977277128bb8d9d11e9682f1daced59f68da2ab","new_input_source_sha":"355417f57566cd8866c35595f420408ef2d5e22a7bd367ab11ab35b655f7bd3c","new_input_object_sha":"aa6c91bda0a71e4c3d84cb0a398277cad3d229bd903ebbe08a9e1bdf01625558","new_input_object_bytes":2092800,"handoff":"ACCEPTED54_HANDOFF.json","author_checks":11540,"inverse_controller":9,"inverse_workflow":8,"inverse_config":16}};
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
  ck("inactive scope",p.enabled===false&&eq(p.new_scope,e.scope)&&eq(r.approved_scope,e.scope)&&eq(req.scope||req.approved_scope,e.scope));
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
  ck("genuine original Fifteenth admission retained",last.original_acceptance.commit===e.admission_commit&&admission.accepted_modules===1&&admission.accepted_endpoints===1&&admission.accepted_inputs_before===53&&admission.branch_closure_count_after===54);
  ck("original Fifteenth object unchanged",last.object.sha256===e.new_input_object_sha&&last.object.bytes===e.new_input_object_bytes&&last.object.git_blob_sha1==="c6eb60a9cd374256fd690390757bebaa290f99af");
  ck("original Fifteenth source unchanged",last.source.sha256===e.new_input_source_sha&&last.source.bytes===16321);
  ck("accepted successful prefix restore only",m.old_source_compilations===0&&m.old_replays===0&&m.canonical_key_updates===0&&last.original_acceptance.trace_sha256===null&&last.original_acceptance.canonical_replay_key===null&&!p.targets.some(x=>x.module===last.module)&&J(e.handoff).original53_records_and_providers_unchanged===true);
  ck("old53 providers unchanged",Object.entries(old.providers).every(([k,v])=>eq(m.providers[k],v)));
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
  function extract(s){const a=s.indexOf(native.begin_marker||native.start),b=s.indexOf(native.end_marker||native.end,a);if(a<0||b<0)throw Error("Native unit markers missing");return s.slice(a,b);}
  const unit=extract(body),oldunit=extract(before);
  ck("unchanged bounded native unit",unit===oldunit&&fp(unit).bytes===3921&&fp(unit).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
  ck("exact inherited runtime",eq(p.runtime,c.original_runtime)&&p.runtime.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&p.runtime.checker_binary_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&p.runtime.actual_runtime_entry_count===5151);
  ck("fixed runtime inventory",p.runtime.inventory.sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&p.files[p.runtime.inventory.file]===p.runtime.inventory.sha256);
  ck("whole controller and workflow inverses checked",c.inverse.whole_forward_inverse&&c.inverse.controller===e.inverse_controller&&c.inverse.workflow===e.inverse_workflow&&c.inverse.config===e.inverse_config);
  const claim=c.live_claim;
  ck("fresh actual owned fence",claim.taskId===e.task&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.status==="active"&&claim.fence===e.fence&&p.native_task_fence===e.fence&&claim.updatedAt<=c.observed_at_ms&&claim.expiresAt>c.observed_at_ms&&claim.expiresAt-claim.updatedAt===900000);
  ck("unused exact first-push route",c.unused_branch.error_code==="NOT_FOUND"&&p.proposed_branch===e.branch&&p.proposed_workflow===".github/workflows/"+e.branch.replace("research/","research-")+".yml");
  ck("actual independent DATA checks",c.independent_checks.status.startsWith("PASS")&&c.independent_checks.failed_count===0&&c.independent_checks.check_count===c.expected_independent_check_count&&c.independent_checks.author_check_count===e.author_checks&&c.independent_checks.author_report_exact_reproduced===true);
  ck("whole genuine review packet read",c.review_reads.length===c.expected_review_file_count&&c.review_reads.every(x=>x.whole_body_read&&x.bytes>=0&&typeof x.sha256==="string"&&typeof x.git_blob_sha1==="string"));
  ck("review has no native admission",r.native_acceptance===null||r.native_acceptance===false);
  const failed=checks.filter(x=>!x.passed);
  return {schema:1,status:failed.length?"FAIL_ROOT_CURRENT_NATIVE_CONTROL_AUTHENTICATION":"PASS_ROOT_CURRENT_NATIVE_CONTROL_AUTHENTICATION",kind:c.kind,check_count:checks.length,failed,checks,scope:e.scope,live_claim:claim,observed_at_ms:c.observed_at_ms,original_provider_requests:0,native_processes:0,qualification:"Control authentication only. Whole critical and genuine review bodies were read; other inherited or binary rows are authenticated through their exact actual Git identities and genuine immutable review bindings. Native admission requires the actual original compilation, official replay and full imported audit."};
}

