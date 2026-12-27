function verifyCompact25FreshTwoHost(input) {
 const U=new Function(input.utility.body+";return P196RawDataBytes;")();
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
 const stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x);
 const eq=(a,b)=>stable(a)===stable(b),pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob??r.computed_git_blob});
 const checks=[],check=(name,ok)=>checks.push({name,pass:Boolean(ok)});
 const files=Object.fromEntries(input.files.map(r=>[r.path,r])),dir=input.directory,file=n=>files[dir+"/"+n];
 const spec=JSON.parse(file("host-spec.json").body),code=file("fresh2_host.py").body,wf=file("workflow.inactive.yml").body,a=JSON.parse(file("run-activation.json").body);
 const cd=spec.component.directory,c=files[cd+"/fresh2.py"].body,s=JSON.parse(files[cd+"/scope.json"].body),t=JSON.parse(files[cd+"/run-binding.inactive.json"].body);
 const transport=file("helpers/custody_transport.py").body,r=JSON.parse(input.actual320_review.body),ix=JSON.parse(input.selected_component_index.body);
 check("input schema",input.schema==="p196-compact25-fresh2-actions-author-input-v1");
 check("byte utility exact",id(input.utility.body).computed_git_blob===input.utility.git_blob);
 check("15 distinct complete files",input.files.length===15&&Object.keys(files).length===15);
 for(const row of input.files) {
  check("selected identity "+row.path,eq(pin(id(row.body)),pin(row.record)));
  check("safe relative path "+row.path,!row.path.startsWith("/")&&!row.path.includes("\\")&&!row.path.split("/").some(p=>!p||p==="."||p===".."));
 }
 for(const name of ["actual320_review","actual320_index","selected_component_index"])check("exact metadata "+name,eq(pin(id(input[name].body)),pin(input[name].record)));
 for(const row of ix.publication_files.filter(x=>Object.hasOwn(files,x.path)))check("unchanged corrected component "+row.path,eq(pin(files[row.path].record),pin(row)));
 check("component b4/889/805",id(c).computed_git_blob==="b4e2995be267cdf4e78021758f8340a33b4337f2"&&id(files[cd+"/scope.json"].body).computed_git_blob==="889d096e4c244ab96239003edff580196c223449"&&id(files[cd+"/run-binding.inactive.json"].body).computed_git_blob==="805dd75bd48ac58ed7d474d9cee80fbf94b71a3d");
 check("helper alias retained",c.includes("checked_pin = valid_pin"));
 check("11 pinned source rows",spec.source_files.length===11&&spec.source_files.every(x=>Object.hasOwn(files,x.path)&&eq(pin(files[x.path].record),pin(x))));
 for(const[k,p]of[["controller","fresh2.py"],["spec","scope.json"],["binding_template","run-binding.inactive.json"]])check("component pin "+k,eq(pin(spec.component[k]),pin(files[cd+"/"+p].record)));
 check("template current authority NULL",t.source_commit===null&&t.run_id===null&&t.base_commit===null&&s.future_current_execution===null);
 check("two full endpoints32/31",s.targets.length===2&&s.targets.map(x=>x.full_statements[0].explicit_arguments).join(",")==="32,31"&&s.targets.every(x=>x.full_statements.length===1));
 for(const row of s.targets) {
  const f=row.full_statements[0],src=files[cd+"/"+row.source.path].body,audit=files[cd+"/"+row.audit.path].body;
  check("exact target "+row.module,id(src).computed_git_blob===row.source.git_blob&&id(audit).computed_git_blob===row.audit.git_blob);
  check("full public/audit/call "+row.module,src.includes(f.public_header+" := by")&&audit.includes(f.full_header+f.header_delimiter)&&audit.includes(f.full_call)&&f.argument_names.length===f.explicit_arguments);
 }
 for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])check("actual320 "+k,spec.parent[k]===r.original_execution[k]);
 check("compact observed descriptor",spec.parent.artifact.id===r.output_evidence.compact.artifact_id&&spec.parent.artifact.bytes===r.output_evidence.compact.bytes&&spec.parent.artifact.sha256===r.output_evidence.compact.sha256);
 check("compact211/212/bytes",spec.parent.selected_files===211&&spec.parent.regular_files===212&&spec.parent.selected_bytes===622352851);
 check("primary observed descriptor",spec.parent.primary_artifact.id===r.output_evidence.primary.artifact_id&&spec.parent.primary_artifact.bytes===r.output_evidence.primary.bytes&&spec.parent.primary_artifact.sha256===r.output_evidence.primary.sha256&&eq(pin(spec.parent.primary_binding_record),pin(r.output_evidence.primary.binding_record)));
 check("no invented selection prehash",spec.parent.selection_record===null&&spec.parent.selection_identity_mode==="FIXED_MEMBER_OF_AUTHENTICATED_COMPACT_ZIP"&&r.output_evidence.compact.selection_record===null);
 check("parent25 differs from interop27",s.counts.retained_parent_objects===25&&r.scope.final_objects===27&&t.parent.source_commit==="103f220a8b01f6adac22aab770041b0fb2965356");
 check("actual parent authorities",spec.parent.root_custody_review==="6444be764fb34dca51c023dca78d1976549ca4df"&&spec.parent.independent_execution_review===input.actual320_review.record.computed_git_blob);
 check("future source/base/run unbound",Object.values(spec.future).every(x=>x===null));
 check("only compact320 permitted",spec.parent.artifact.id===17951617177&&!spec.forbidden_artifact_ids.includes(17951617177)&&[17951910982,17949691791,17786433755].every(x=>spec.forbidden_artifact_ids.includes(x)));
 check("limits unchanged",eq(spec.native_limits,s.limits)&&eq(spec.preparation_limits,s.preparation_limits));
 check("six stages and no old work",spec.counts.native_stages===6&&spec.counts.new_source_compiles===2&&spec.counts.new_object_replays===2&&spec.counts.new_full_audits===2&&["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles","canonical_ledger_entries_added"].every(k=>spec.counts[k]===0));
 check("25/60 to27/66",spec.counts.parent_objects===25&&spec.counts.parent_context_files===60&&spec.counts.final_objects===27&&spec.counts.final_context_files===66);
 check("transport finite1200/900/300",spec.limits.prepare_wall_seconds===1200&&spec.limits.download_wall_seconds===900&&spec.limits.collection_wall_seconds===300);
 check("transport unchanged",id(transport).computed_git_blob==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5");
 check("five inherited methods",eq(spec.reused_transport_methods,["remaining","auth_headers","current_job","response_parent","acquire"]));
 for(const row of input.inverse.inherited_methods){check("literal inherited "+row.name,transport.includes(row.text)&&eq(pin(row.helper),pin(file("helpers/custody_transport.py").record)));check("no override "+row.name,!new RegExp("^    def "+row.name+"\\(","m").test(code.slice(code.indexOf("class FreshTwoHost"),code.indexOf("def collect(spec):"))));}
 const codeClauses=[
 ["one current metadata then one compact download",'self.current_job(token)\n        self.acquire(token)\n        self.execute_component()'],
 ["unchanged native component",'self.component.FreshTwo(self.scope, self.scope_raw, binding, bound_raw, prepared)'],
 ["member/runtime authority before native",'prepared.authenticate().materialize_runtime()'],
 ["full pre-native source identity",'expected_record(current, expected, "pre-native source " + relative)'],
 ["source protected through native",'self.g.require_identity(protected, self.component.pin(expected), "protected current source " + relative)'],
 ["component validates binding",'self.component.check_binding(binding, self.scope)'],
 ["inactive template required",'binding["state"] == "INACTIVE_SOURCE_ONLY_FUTURE_COMPACT25_UNBOUND"'],
 ["inactive compact data required",'compact["status"] == "UNBOUND_NO_COMPACT_ARCHIVE_OBSERVED"'],
 ["actual numeric job bound",'run_id=self.source["run_id"], job_id=self.job_id, attempt=1'],
 ["GITHUB_JOB key bound",'job_name=self.spec["workflow"]["job_key"]'],
 ["fixed selection mode propagated",'selection_identity_mode=parent["selection_identity_mode"]'],
 ["current original binding retained",'receipts/current-component-binding.json'],
 ["materialized binding retained",'receipts/materialized-component-binding.json'],
 ["native original binding retained",'binding.root.original.json'],
 ["native finally closes originals",'finally:\n                try:\n                    gate.close_receipt(failure)'],
 ["preparation failure retained",'component-preparation-failure.json'],
 ["input custody relocation",'("input", "materialized_input_directory", "materialized_input_output")'],
 ["child custody relocation",'("child", "child_work_directory", "child_directory")'],
 ["same-device one rename",'os.rename(path, target)'],
 ["unknown counter remains unknown",'files, unverified, errors, counts = {}, {}, [], None'],
 ["counter-known reported",'"request_counts_known": counts is not None'],
 ["unverified bytes retained",'UNVERIFIED_DIAGNOSTIC_BYTES'],
 ["fallback upload explicit",'"fallback_upload_paths": fallback'],
 ["collector makes no acceptance",'"native_acceptance_claimed_by_collector": False'],
 ["collector runs no native",'"collector_native_processes": 0'],
 ["whole compact custody",'"whole_compact_verified": verified'],
 ["carried R95 retained",'files.get("input/runtime-cache/exact-r95.zip")'],
 ["exact2 activation delta",'changed == {w["active_path"]: "A", w["activation_path"]: "M"}'],
 ["sole clean parent",'== [source["source_commit"], activation["base_commit"]]'],
 ["reviewed workflow equality",'active == inactive'],
 ["host AST gate",'ast.parse(own_raw.decode("utf-8")'],
 ["all Python source AST gate",'ast.parse(body.decode("utf-8")']
 ];
 for(const[name,text]of codeClauses)check(name,code.includes(text));
 check("only delegated gate no old native call",!code.includes("self.stage(")&&!code.includes("authenticate_parent_and_original(")&&!code.includes("authenticate_retained311(")&&!code.includes("load_modules_and_scope("));
 check("preparation completed before native",code.indexOf("prepared.authenticate().materialize_runtime()")<code.indexOf("gate.run()")&&code.includes("self.remaining()\n            self.parent_validated = True"));
 check("small counter read before archive hash",code.indexOf("small-request-counter")<code.indexOf("for directory, dirs, names in os.walk(out"));
 check("single endpoint/transfer guards",transport.includes('self.counts["parent_archive_endpoint_requests"] == 0')&&transport.includes('self.counts["parent_archive_endpoint_requests"] = 1')&&transport.includes('self.counts["parent_storage_transfers"] = 1'));
 check("partial bytes retained until verified",transport.includes('partial = self.out / self.spec["paths"]["partial"]')&&transport.includes('partial.rename(final)')&&transport.indexOf('total == art["bytes"] and digest.hexdigest() == art["sha256"]')<transport.indexOf('partial.rename(final)',transport.indexOf("    def acquire(")));
 check("host spec pin",code.includes('SPEC_GIT = "'+file("host-spec.json").record.computed_git_blob+'"'));
 check("activation pins",a.controller_git_blob===file("fresh2_host.py").record.computed_git_blob&&a.spec_git_blob===file("host-spec.json").record.computed_git_blob&&a.workflow_git_blob===file("workflow.inactive.yml").record.computed_git_blob);
 check("activation NULL base/review/clearance",a.state==="INACTIVE_SOURCE_ONLY"&&a.base_commit===null&&a.root_host_review===null&&a.fresh_carrier_clearance===null);
 check("branch/path-only trigger",wf.includes("branches:\n      - "+spec.branch)&&wf.includes("paths:\n      - "+spec.workflow.active_path)&&!wf.includes("workflow_dispatch"));
 check("workflow source pin preflight precedes run",wf.includes(file("fresh2_host.py").record.computed_git_blob)&&wf.includes(file("host-spec.json").record.computed_git_blob)&&wf.indexOf(" preflight")<wf.indexOf(" run\n"));
 check("no elan or old build",!wf.includes("elan")&&!wf.includes("lake build")&&!wf.includes("serotine90-retained317-r95-interoperability.yml"));
 check("60 minutes8GiB1thread",wf.includes("timeout-minutes: 60")&&wf.includes("ulimit -v 8388608")&&wf.includes('LEAN_NUM_THREADS: "1"')&&wf.includes('KERNEL_REPLAY_JOBS: "1"'));
 check("always collect/upload",wf.includes("id: collect\n        if: always()")&&wf.includes("id: primary\n        if: always()"));
 check("hidden files kept",wf.includes("include-hidden-files: true"));
 check("all3 output fallback paths",["p196-compact25-fresh2-host-evidence","p196-original18-standalone","p196-fresh2-compact25-input"].every(x=>wf.includes("/"+x)));
 check("no extra companion step",!wf.includes("compact_selection")&&!wf.includes("Select the authenticated compact25 companion"));
 check("source preflight before any run",code.indexOf("source_preflight(spec, raw)")<code.indexOf("host.run()"));
 for(const m of code.matchAll(/\bspec((?:\["[^"]+"\])+)/g)){
  const keys=[...m[1].matchAll(/\["([^"]+)"\]/g)].map(x=>x[1]);let value=spec,ok=true;
  for(const key of keys){if(value===null||typeof value!=="object"||!Object.hasOwn(value,key)){ok=false;break;}value=value[key];}
  check("actual host spec access "+keys.join("."),ok);
 }
 for(const m of code.matchAll(/\bparent\["([^"]+)"\]/g))check("actual compact parent access "+m[1],Object.hasOwn(spec.parent,m[1]));
 let copies=0,created=0,count=0;
 for(const row of input.inverse.files){
  check("inverse selected body "+row.path,row.after===files[row.path].body&&eq(pin(row.after_record),pin(files[row.path].record)));
  let text=row.before??"";
  for(const stage of row.stages){check("forward span "+row.path,text.slice(stage.start_utf16,stage.start_utf16+stage.before.length)===stage.before);text=text.slice(0,stage.start_utf16)+stage.after+text.slice(stage.start_utf16+stage.before.length);count++;}
  check("whole forward "+row.path,text===row.after);
  for(const stage of [...row.stages].reverse()){check("reverse span "+row.path,text.slice(stage.start_utf16,stage.start_utf16+stage.after.length)===stage.after);text=text.slice(0,stage.start_utf16)+stage.before+text.slice(stage.start_utf16+stage.after.length);}
  check("whole inverse "+row.path,text===(row.before??""));
  if(row.before===null)created++;else{copies++;check("literal copied body "+row.path,row.before===row.after&&eq(pin(row.before_record),pin(row.after_record)));}
 }
 check("15pairs11copies4creations",input.inverse.files.length===15&&copies===11&&created===4&&count===4);
 const d=input.inverse.preflight_derivation;let transformed=d.before;
 check("preflight donor pin",eq(pin(id(d.donor_body)),pin(d.donor_record)));
 check("preflight donor range",d.donor_body.slice(d.donor_start_utf16,d.donor_start_utf16+d.before.length)===d.before);
 for(const stage of d.stages){check("preflight forward span",transformed.slice(stage.start_utf16,stage.start_utf16+stage.before.length)===stage.before);transformed=transformed.slice(0,stage.start_utf16)+stage.after+transformed.slice(stage.start_utf16+stage.before.length);}
 check("full preflight forward",transformed===d.after&&code.slice(d.selected_start_utf16,d.selected_start_utf16+d.after.length)===d.after);
 for(const stage of [...d.stages].reverse()){check("preflight reverse span",transformed.slice(stage.start_utf16,stage.start_utf16+stage.after.length)===stage.after);transformed=transformed.slice(0,stage.start_utf16)+stage.before+transformed.slice(stage.start_utf16+stage.after.length);}
 check("full preflight inverse",transformed===d.before&&d.stages.length===8);
 const loader=input.inverse.literal_loader_derivation;
 check("literal loader donor/current",d.donor_body.slice(loader.donor_start_utf16,loader.donor_start_utf16+loader.text.length)===loader.text&&code.slice(loader.selected_start_utf16,loader.selected_start_utf16+loader.text.length)===loader.text);
 check("no execution authority claimed",input.qualifications.source_only&&input.qualifications.actual_component_execution===false&&input.qualifications.provider_acquisitions===0&&input.qualifications.reference_updates===0);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-compact25-two-fresh-actions-source-checks-v1",status:failed.length?"FAIL_SOURCE_ONLY":"PASS_SOURCE_ONLY",check_count:checks.length,failed_count:failed.length,checks,scope:spec.counts,qualification:{python_or_ast_execution:false,native_execution:false,provider_requests:0,ref_updates:0,current_activation_unbound:true,component_author255_reexecuted:false}};
}
