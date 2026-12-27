function verifyFreshTwoHostIndependent(input) {
 const A=JSON.parse(input.author_input.body),U=Function(A.utility.body+";return P196RawDataBytes;")();
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob??r.computed_git_blob});
 const stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x);
 const eq=(a,b)=>stable(a)===stable(b),exact=(raw,rec)=>eq(pin(id(raw)),pin(rec));
 const checks=[],check=(name,ok)=>checks.push({name,pass:Boolean(ok)}),all=(s,ns)=>ns.every(n=>s.includes(n)),count=(s,n)=>s.split(n).length-1;
 const files=Object.fromEntries(A.files.map(r=>[r.path,r])),file=n=>files[A.directory+"/"+n];
 const H=file("fresh2_host.py").body,S=JSON.parse(file("host-spec.json").body),W=file("workflow.inactive.yml").body,B=JSON.parse(file("run-activation.json").body),T=file("helpers/custody_transport.py").body;
 const C=JSON.parse(files[S.component.directory+"/scope.json"].body),R=JSON.parse(input.actual320_root.body),P=JSON.parse(A.actual320_review.body),p=S.parent;
 check("complete focused input",input.schema==="p196-fresh2-actions-focused-peer-input-v1");
 check("whole author input",exact(input.author_input.body,input.author_input.record)&&id(input.author_input.body).computed_git_blob==="8546777007a17e360c5c1f032aa56e1cfe93f4ba");
 check("whole author verifier/checks",exact(input.author_verifier.body,input.author_verifier.record)&&exact(input.author_checks.body,input.author_checks.record));
 check("author296 reproduced once byte-exactly",input.author_reproduction.executions===1&&input.author_reproduction.byte_exact===true&&input.author_reproduction.result_body===input.author_checks.body&&JSON.parse(input.author_checks.body).check_count===296&&JSON.parse(input.author_checks.body).failed_count===0);
 check("all15 complete runtime bodies",A.files.length===15&&new Set(A.files.map(r=>r.path)).size===15&&A.files.every(r=>exact(r.body,r.record)));
 check("selected final quartet",id(H).computed_git_blob==="46da8a3302d7983133bea3f07e028e78d926bd56"&&id(file("host-spec.json").body).computed_git_blob==="f3a9bc9ec15c077a54b961cb7905ebfe6447adb2"&&id(W).computed_git_blob==="4a74c70135fe41c27677ae03382247e71eeaa97b"&&id(file("run-activation.json").body).computed_git_blob==="2e40777bfb268733746e79639b296c0f9d621399");
 check("b4e/889/805 component literal",id(files[S.component.directory+"/fresh2.py"].body).computed_git_blob==="b4e2995be267cdf4e78021758f8340a33b4337f2"&&id(files[S.component.directory+"/scope.json"].body).computed_git_blob==="889d096e4c244ab96239003edff580196c223449"&&id(files[S.component.directory+"/run-binding.inactive.json"].body).computed_git_blob==="805dd75bd48ac58ed7d474d9cee80fbf94b71a3d");
 check("component108 reference unchanged",S.component.independent_index==="9a63b92a1e0844d37bc9eade70b4a55402ee1de1");
 check("actual320 Root and peer exact",exact(input.actual320_root.body,input.actual320_root.record)&&id(input.actual320_root.body).computed_git_blob==="6444be764fb34dca51c023dca78d1976549ca4df"&&exact(A.actual320_review.body,A.actual320_review.record)&&id(A.actual320_review.body).computed_git_blob==="91c2535de85a205d6962d02ebae8493c020fc493");
 check("actual320 execution joins",["source_commit","base_commit","run_id","job_id","attempt"].every(k=>p[k]===R[k]&&p[k]===P.original_execution[k]));
 const c=R.artifact_delivery.compact25,d=R.artifact_delivery.primary;
 check("sole observed compact artifact",p.artifact.id===17951617177&&p.artifact.id===c.id&&p.artifact.bytes===c.size_in_bytes&&"sha256:"+p.artifact.sha256===c.digest&&p.artifact.bytes===P.output_evidence.compact.bytes&&p.artifact.sha256===P.output_evidence.compact.sha256);
 check("separate complete primary identity",p.primary_artifact.id===d.id&&p.primary_artifact.bytes===d.size_in_bytes&&"sha256:"+p.primary_artifact.sha256===d.digest&&p.primary_artifact.id!==p.artifact.id);
 check("primary binding full3 independently observed",eq(pin(p.primary_binding_record),pin(R.artifact_delivery.custody_console.binding_record))&&eq(pin(p.primary_binding_record),pin(P.output_evidence.primary.binding_record)));
 check("selected211/regular212/622352851 bytes",p.selected_files===211&&p.regular_files===212&&p.selected_bytes===622352851&&p.selected_files===P.output_evidence.compact.selected_files&&p.regular_files===P.output_evidence.compact.zip_files);
 check("fixed selector no fabricated prehash",p.selection_record===null&&p.selection_identity_mode==="FIXED_MEMBER_OF_AUTHENTICATED_COMPACT_ZIP");
 check("old artifact requests excluded",S.forbidden_artifact_ids.includes(d.id)&&S.forbidden_artifact_ids.includes(C.admitted_parent.artifact_id)&&!S.forbidden_artifact_ids.includes(c.id));
 check("exact2/full32+31/63/six",eq(S.component.unchanged_scope,{new_modules:2,full_endpoints:2,explicit_arguments:63,native_stages:6})&&C.targets.map(r=>r.full_statements[0].explicit_arguments).join(",")==="32,31");
 check("exact25/60 to27/66",S.counts.parent_objects===25&&S.counts.parent_context_files===60&&S.counts.final_objects===27&&S.counts.final_context_files===66);
 check("old-native and ledger counters zero",["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles","canonical_ledger_entries_added","historical_archive_requests"].every(k=>S.counts[k]===0));
 check("all resource limits literal",eq(S.native_limits,C.limits)&&eq(S.preparation_limits,C.preparation_limits)&&S.limits.prepare_wall_seconds===1200&&S.limits.download_wall_seconds===900&&S.limits.collection_wall_seconds===300);
 check("11 complete source-preflight bodies",S.source_files.length===11&&S.source_files.every(r=>files[r.path]&&exact(files[r.path].body,r)));
 check("component input/runtime/work path joins",S.paths.materialized_input_directory===C.paths.input_directory&&S.paths.runtime_directory===C.paths.runtime_directory&&files[S.component.directory+"/helpers/standalone_gate.py"].body.includes('WORK_NAME = "'+S.paths.child_work_directory+'"'));
 check("inactive NULL source/authority",B.state==="INACTIVE_SOURCE_ONLY"&&B.base_commit===null&&B.root_host_review===null&&B.fresh_carrier_clearance===null&&Object.values(S.future).every(v=>v===null));
 check("final controller/spec/workflow pins",B.controller_git_blob===id(H).computed_git_blob&&B.spec_git_blob===id(file("host-spec.json").body).computed_git_blob&&B.workflow_git_blob===id(W).computed_git_blob);
 check("all new/inherited literal spec paths exist",input.literal_key_scan.every(r=>r.missing===null));
 check("bare-call aliases resolved",input.bare_name_scan.unresolved.length===0);
 const clauses=[
 ["source gate before intake","provider_requests_before_source_gate=0"],
 ["current clean parent",'== [source["source_commit"], activation["base_commit"]]'],
 ["exact two activation paths",'changed == {w["active_path"]: "A", w["activation_path"]: "M"}'],
 ["literal active/inactive workflow","active == inactive and active_record == inactive_record"],
 ["all Python sources parsed",'ast.parse(body.decode("utf-8")'],
 ["component imported before intake","component = verified_module("],
 ["current metadata then one acquisition","self.current_job(token)\n        self.acquire(token)\n        self.execute_component()"],
 ["component strict binding","self.component.check_binding(binding, self.scope)"],
 ["numeric current job",'run_id=self.source["run_id"], job_id=self.job_id, attempt=1'],
 ["component GITHUB_JOB key",'job_name=self.spec["workflow"]["job_key"]'],
 ["full primary pin propagated",'primary_binding_record=parent["primary_binding_record"]'],
 ["fixed selector propagated",'selection_record=parent["selection_record"]'],
 ["selected member counts propagated",'selected_files=parent["selected_files"], archive_files=parent["regular_files"]'],
 ["member/runtime preparation","prepared.authenticate().materialize_runtime()"],
 ["physical input path",'prepared.root == self.tmp / self.spec["paths"]["materialized_input_directory"]'],
 ["physical runtime path",'prepared.runtime == self.tmp / self.spec["paths"]["runtime_directory"]'],
 ["whole physical archive path",'prepared.archive == self.out / self.spec["paths"]["archive"]'],
 ["all host sources protected","gate.protected_inputs[str(path)] = protected"],
 ["current original binding protected","gate.protected_inputs[str(binding_path)] = self.g.file_record"],
 ["native originals closed in finally","finally:\n                try:\n                    gate.close_receipt(failure)"],
 ["whole archive retained on preparation failure",'"whole_compact_remains_at": str(self.prepared.archive)'],
 ["host failure closes receipt","finally:\n        host.close(failure)"],
 ["counter initially unknown","files, unverified, errors, counts = {}, {}, [], None"],
 ["counter knowledge explicit",'"request_counts_known": counts is not None'],
 ["one relocation per physical tree","os.rename(path, target)"],
 ["failed relocation upload retained","fallback.append(str(path))"],
 ["failed hash bytes remain","UNVERIFIED_DIAGNOSTIC_BYTES"],
 ["partial inventory distinguished","PARTIAL_OUTPUT_INVENTORY"],
 ["collector no acceptance",'"native_acceptance_claimed_by_collector": False'],
 ["collector no native",'"collector_native_processes": 0'],
 ["real final acceptance path",'files.get("child/evidence/fresh2-acceptance.json")'],
 ["carried runtime ZIP",'files.get("input/runtime-cache/exact-r95.zip")']
 ];
 for(const [name,text]of clauses)check(name,H.includes(text));
 check("only one delegated component run",count(H,"self.component.FreshTwo(")===1&&count(H,"gate.run()")===1&&!H.includes("self.stage(")&&!H.includes("super().__init__")&&!H.includes("load_modules_and_scope("));
 check("safe loader full bytes/epoch and AST",all(H,["stat.S_ISREG(before.st_mode)",'ast.parse(raw.decode("utf-8", errors="strict")','exec(compile(raw, str(path), "exec"), module.__dict__)']));
 const methods=Object.fromEntries(A.inverse.inherited_methods.map(r=>[r.name,r.text]));
 check("five literal transport methods",eq(S.reused_transport_methods,["remaining","auth_headers","current_job","response_parent","acquire"])&&A.inverse.inherited_methods.length===5&&A.inverse.inherited_methods.every(r=>T.includes(r.text)));
 check("one exact current attempts endpoint",S.current_job_metadata.endpoint_template.endsWith("/attempts/1/jobs?per_page=100")&&all(methods.current_job,['self.counts["current_job_metadata_requests"] == 0','data["total_count"] == 1','len(data["jobs"]) == 1','job["run_id"] == self.source["run_id"]','"status": "in_progress"']));
 check("single artifact and storage counters",all(methods.response_parent,['self.job_id is not None','self.counts["parent_archive_endpoint_requests"] == 0','self.counts["parent_archive_endpoint_requests"] = 1','self.counts["parent_storage_transfers"] = 1','str(self.spec["parent"]["artifact"]["id"])']));
 check("strict HTTPS redirect/no bearer at storage",all(methods.response_parent,["error.code == 302",'parts.scheme == "https"',"parts.username is None and parts.password is None",'headers={"User-Agent": "p196-original18-remaining5"}']));
 check("exact bytes/SHA before completed rename",methods.acquire.indexOf("fd = os.open(partial")<methods.acquire.indexOf("self.response_parent(token)")&&methods.acquire.indexOf('total == art["bytes"] and digest.hexdigest() == art["sha256"]')<methods.acquire.indexOf("partial.rename(final)")&&!methods.acquire.includes("unlink("));
 check("counter read precedes large collection",H.indexOf("read_json(events[-1]")<H.indexOf("file_record(path, maximum")&&H.includes('observed[k] in (0, 1)'));
 check("safe bounded one-use collection",all(H,["not binding_path.exists() and not binding_path.is_symlink()","path.stat().st_dev == out.stat().st_dev","safe_relative(member)",'total <= spec["limits"]["collection_total_bytes"]']));
 check("workflow exact job identities",W.startsWith("name: "+S.workflow.name+"\n")&&W.includes("  "+S.workflow.job_key+":\n")&&W.includes("    name: "+S.workflow.job_name)&&B.job_key===S.workflow.job_key);
 check("workflow exact source pins before run",W.includes(id(H).computed_git_blob)&&W.includes(id(file("host-spec.json").body).computed_git_blob)&&W.indexOf(" preflight")<W.indexOf(" run\n"));
 check("read-only permissions/clean checkout",all(W,["contents: read","actions: read","persist-credentials: false","fetch-depth: 2"])&&!W.includes("contents: write")&&!W.includes("actions: write"));
 check("workflow finite resource boundary",all(W,["timeout-minutes: 60","ulimit -v 8388608",'LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"']));
 check("always collect/upload all hidden roots",count(W,"if: always()")===2&&W.includes("include-hidden-files: true")&&[S.paths.output_directory,S.paths.child_work_directory,S.paths.materialized_input_directory].every(p=>W.includes("$"+"{{ runner.temp }}/"+p)));
 check("fixed branch/path only trigger",W.includes("      - "+S.branch)&&W.includes("      - "+S.workflow.active_path)&&W.includes("  cancel-in-progress: false"));
 let valid=true,copies=0,created=0;
 for(const r of A.inverse.files){let x=r.before??"";for(const s of r.stages){if(x.slice(s.start_utf16,s.start_utf16+s.before.length)!==s.before)valid=false;x=x.slice(0,s.start_utf16)+s.after+x.slice(s.start_utf16+s.before.length);}if(x!==r.after||x!==files[r.path].body)valid=false;for(const s of [...r.stages].reverse()){if(x.slice(s.start_utf16,s.start_utf16+s.after.length)!==s.after)valid=false;x=x.slice(0,s.start_utf16)+s.before+x.slice(s.start_utf16+s.after.length);}if(x!==(r.before??""))valid=false;if(r.before===null)created++;else{copies++;if(r.before!==r.after)valid=false;}}
 check("all15 inverse pairs both directions",valid&&A.inverse.files.length===15&&copies===11&&created===4);
 const d0=A.inverse.preflight_derivation;let x=d0.before;for(const s of d0.stages){if(x.slice(s.start_utf16,s.start_utf16+s.before.length)!==s.before)valid=false;x=x.slice(0,s.start_utf16)+s.after+x.slice(s.start_utf16+s.before.length);}
 check("eight exact preflight transformations",valid&&d0.stages.length===8&&x===d0.after&&H.slice(d0.selected_start_utf16,d0.selected_start_utf16+d0.after.length)===d0.after);
 check("no native/provider/ref review action",input.operations.python_execution===0&&input.operations.lean_execution===0&&input.operations.provider_requests===0&&input.operations.reference_updates===0);
 const failed=checks.filter(r=>!r.pass);return {schema:"p196-fresh2-actions-focused-peer-checks-v1",status:failed.length?"FAIL_SOURCE_REVIEW":"PASS_SOURCE_REVIEW",check_count:checks.length,failed_count:failed.length,checks,scope:S.counts,qualification:{source_only:true,component108_not_reexecuted:true,root59_not_reexecuted:true,actual320_carrier_not_acquired:true,python_execution:0,lean_execution:0,provider_requests:0,reference_updates:0}};
}
