function verifyFresh2HostRoot(input,U) {
  const checks=[];
  function check(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function identity(name,body,pin){const r=U.rawIdentity(U.utf8Encode(body));check(name+" complete byte identity",r.bytes===pin.bytes&&r.sha256===pin.sha256&&r.computed_git_blob===(pin.git_blob||pin.computed_git_blob));}
  for(const [name,row] of Object.entries(input.fixed))identity(name,row.body,row.identity);
  const host=input.fixed.host.body, workflow=input.fixed.workflow.body;
  const spec=JSON.parse(input.fixed.spec.body), inactive=JSON.parse(input.fixed.inactive.body);
  check("all future activation authority remains null",inactive.state==="INACTIVE_SOURCE_ONLY"&&["base_commit","root_host_review","fresh_carrier_clearance"].every(k=>inactive[k]===null));
  check("sole reviewed branch",spec.branch==="research/serotine90-zero-gap-predecessor-20261224");
  check("whole compact exact artifact",spec.parent.artifact.id===17951617177&&spec.parent.artifact.bytes===622486777&&spec.parent.artifact.sha256==="5f130206584b02d846e1f8cba1adbcba82095bae6e1a15538a3f13d7b3d599a3");
  check("selection authority has no invented prehash",spec.parent.selection_record===null&&spec.parent.selection_identity_mode==="FIXED_MEMBER_OF_AUTHENTICATED_COMPACT_ZIP");
  check("primary binding literal source identity",spec.parent.primary_binding_record.git_blob==="033691bdcc963099ab0754ec3067e1ce2d5011cc"&&spec.parent.primary_binding_record.bytes===106759);
  check("original input cardinality",spec.parent.selected_files===211&&spec.parent.regular_files===212);
  check("parent original execution",spec.parent.source_commit==="24480b4b14d9c3e90f155ced1e959dbd8e7308a2"&&spec.parent.run_id===52048424960&&spec.parent.job_id===160933437764&&spec.parent.attempt===1);
  check("new two modules full2/63 six stages",spec.counts.new_source_compiles===2&&spec.counts.new_object_replays===2&&spec.counts.new_full_audits===2&&spec.counts.new_full_endpoints===2&&spec.counts.explicit_arguments===63&&spec.counts.native_stages===6);
  check("complete exact context25/60 to27/66",spec.counts.parent_objects===25&&spec.counts.parent_context_files===60&&spec.counts.final_objects===27&&spec.counts.final_context_files===66);
  check("no accepted dependency executions",["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles","canonical_ledger_entries_added"].every(k=>spec.counts[k]===0));
  check("one current job and one compact transfer",spec.counts.current_job_metadata_requests===1&&spec.counts.compact_archive_endpoint_requests===1&&spec.counts.compact_storage_transfers===1&&spec.counts.historical_archive_requests===0);
  check("eleven complete imported source inputs",input.sources.length===11&&spec.source_files.length===11);
  for(const row of input.sources){identity(row.path,row.body,row.identity);const selected=spec.source_files.find(x=>x.path===row.path);check(row.path+" exact host pin",!!selected&&selected.computed_git_blob===row.identity.computed_git_blob&&selected.bytes===row.identity.bytes&&selected.sha256===row.identity.sha256);}
  const component=input.sources.find(x=>x.path.endsWith("/fresh2.py")).body;
  const scope=JSON.parse(input.sources.find(x=>x.path.endsWith("/scope.json")).body);
  check("corrected unchanged controller pin",spec.component.controller.computed_git_blob==="b4e2995be267cdf4e78021758f8340a33b4337f2");
  check("resolved checked_pin alias",component.includes("checked_pin = valid_pin"));
  check("full32 exact source and audit",scope.targets[0].source.git_blob==="33a66f183d07ce8a219b345ea4e3015cdb785efc"&&scope.targets[0].audit.git_blob==="1c7db0451fd060fa8ec62f8bc21d113a1d06b0cc");
  check("full31 exact source and audit",scope.targets[1].source.git_blob==="9004e7b8edf4694d12c615b54ad865fe5803e371"&&scope.targets[1].audit.git_blob==="ed4f2dc30090563e935726d511e5d5187fad9187");
  check("public arities32/31",same(scope.targets.map(x=>x.full_statements[0].explicit_arguments),[32,31]));
  check("all four full source/audit bodies present",scope.targets.every(t=>[t.source,t.audit].every(p=>input.sources.some(x=>x.identity.computed_git_blob===p.git_blob))));
  check("three accepted dependency pairs",scope.dependency_closure.length===3&&scope.infrastructure.length===0);
  check("scope budgets exactly inherited",same(scope.limits,spec.native_limits)&&same(scope.preparation_limits,spec.preparation_limits));
  check("finite native resource caps",spec.native_limits.overall_wall_seconds===1800&&spec.native_limits.overall_cpu_seconds===1800&&spec.native_limits.per_audit_wall_seconds===60&&spec.native_limits.virtual_memory_bytes===8589934592&&spec.native_limits.threads===1);
  check("workflow source pins",workflow.includes(input.fixed.host.identity.computed_git_blob)&&workflow.includes(input.fixed.spec.identity.computed_git_blob));
  check("reviewed two-path activation gate",host.includes('changed == {w["active_path"]: "A", w["activation_path"]: "M"}')&&host.includes('== [source["source_commit"], activation["base_commit"]]'));
  check("all source frozen to clean base",host.includes('["show", activation["base_commit"] + ":" + path]')&&host.includes('Reviewed source changed after the clean base'));
  check("preflight has no acquisition",host.indexOf('if args == ["preflight"]:')<host.indexOf('host.run()')&&host.includes('provider_requests_before_source_gate=0'));
  check("runtime current job binds before sole acquisition",host.includes('self.current_job(token)\n        self.acquire(token)\n        self.execute_component()'));
  check("component native scope remains sequential",component.includes('for kind in ("compile", "replay", "audit"):')&&component.includes('len(self.stage_records) == 6'));
  check("unchanged component full acceptance checks",component.includes('all(r["status"] == "PASS" for r in self.stage_records)')&&component.includes('len(self.objects) == 27 and len(final) == 66'));
  check("whole compact preserved and selected set validated",host.includes('prepared.authenticate().materialize_runtime()')&&host.includes('whole_compact_carrier_custody=str(self.out / self.spec["paths"]["archive"])'));
  check("protected original source through native",host.includes('gate.protected_inputs[str(path)] = protected'));
  check("complete failure collection",workflow.includes('if: always()')&&workflow.includes('include-hidden-files: true')&&host.includes('UNVERIFIED_DIAGNOSTIC_BYTES')&&host.includes('native_acceptance_claimed_by_collector": False'));
  check("owned input and child renamed once",host.includes('os.rename(path, target)')&&host.includes('fallback_upload_paths'));
  check("no ref or native action during source review",input.operations.native===0&&input.operations.provider===0&&input.operations.refs===0);
  return {schema:"p196-root179-fresh2-host-static-checks-v1",status:"PASS",checks:checks.length,failures:0,results:checks,qualification:"Static complete-source and selected-scope review only. Native compilation and original-stage admission remain pending."};
}