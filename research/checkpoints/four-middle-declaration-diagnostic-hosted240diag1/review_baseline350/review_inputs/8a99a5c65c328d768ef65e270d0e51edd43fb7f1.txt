function verify240DiagnosticControls(B,W,R,V,oldMeta,meta,target,markerSource,originalSource,fullAudit,delta,metadataInverse,H){
 const rows=[],check=(name,pass)=>rows.push({name,pass:!!pass});
 function section(raw,start,end){const a=raw.indexOf(start),b=raw.indexOf(end,a+start.length);if(a<0||b<0)throw Error("Missing section");return raw.slice(a,b);}
 let r=B;for(const g of delta.runner_groups){check("runner forward exact:"+g.name,r.split(g.before).length-1===g.occurrences);r=r.split(g.before).join(g.after);}
 check("complete runner forward",r===R);
 r=R;for(const g of [...delta.runner_groups].reverse()){if(r.split(g.after).length-1!==g.occurrences)throw Error("Inverse selector");r=r.split(g.after).join(g.before);}
 check("complete runner inverse",r===B);
 let w=W;for(const g of delta.workflow_groups){check("workflow forward exact:"+g.name,w.split(g.before).length-1===g.occurrences);w=w.split(g.before).join(g.after);}
 check("complete workflow forward",w===V);
 w=V;for(const g of [...delta.workflow_groups].reverse()){if(w.split(g.after).length-1!==g.occurrences)throw Error("Workflow inverse selector");w=w.split(g.after).join(g.before);}
 check("complete workflow inverse",w===W);
 const spans=[
 ["accepted closure validator","def validate_closed_manifest(","def parse_queries("],
 ["query parser","def parse_queries(","class Run:"],
 ["download boundary","    def download(","    def native_environment("],
 ["native environment","    def native_environment(","    def stop_group("],
 ["process group cleanup primitive","    def stop_group(","    def stage("],
 ["source fetch and provider restoration","    def fetch_source(","    def execute("],
 ["failure visibility helper","def emit_leaf_failure_excerpt(","def emit_public_admitted_evidence("],
 ["public evidence helper","def emit_public_admitted_evidence(","def main():"]
 ];
 for(const [name,a,b] of spans)check("whole unchanged:"+name,section(B,a,b)===section(R,a,b));
 check("whole original runtime setup unchanged",section(B,'        pins_path = self.work / "STANDARD_LIBRARY_PINS.json"','        verified_paths = []')===section(R,'        pins_path = self.work / "STANDARD_LIBRARY_PINS.json"','        require(len(TARGETS) == 1,'));
 const e=section(R,"    def execute(self):","    def prepare_diagnostic_inputs(");
 check("exactly one diagnostic leaf stage",e.split('"leaf", "diagnostic_compile"').length-1===1);
 check("no diagnostic replay/audit call",!e.includes('"_default_same_object_replay"')&&!e.includes('"_full_literal_audit"'));
 check("no component prefix admission appended",!R.includes('self.report["component_verified_prefix"].append'));
 check("accepted modules unconditionally empty",R.includes('self.report["accepted_modules"] = []')&&!R.includes('self.report["accepted_modules"] = list(prefix)'));
 check("generated object quarantine",R.includes('self.evidence / "diagnostic_objects"')&&R.includes('record["quarantined_diagnostic_only"] = True'));
 check("one compile attempt guard",R.includes('self.report["diagnostic_compile_attempts"] == 0')&&R.includes('self.report["diagnostic_compile_attempts"] = 1'));
 check("cumulative120 constant",R.includes("DIAGNOSTIC_COMPILE_SECONDS = 120"));
 check("compile CPU120 within original600",R.includes('cpu_limit = DIAGNOSTIC_COMPILE_SECONDS if diagnostic else LIMITS["cpu_seconds"]')&&R.includes('resource.setrlimit(resource.RLIMIT_CPU, (cpu_limit, cpu_limit))')&&R.includes('"cpu_seconds": 600'));
 check("fixed deadline and lease/reserve bound",R.includes('deadline = min(deadline, self.diagnostic_deadline_ns,\n                                   self.diagnostic_lease_deadline_ns,\n                                   self.start_ns + RUNNER_BUDGET_NS - FINAL_RESERVE_NS)'));
 check("deadline checked before process launch",R.includes('"Diagnostic cumulative budget expired before process launch"'));
 check("same fixed41 marker inventory",R.includes('len(events) == 41')&&R.includes('list(range(41))'));
 check("whole inverse checked before providers",R.indexOf("self.prepare_diagnostic_inputs(commit, source_root)")<R.indexOf("self.restore_providers(objects)")&&R.includes('require(restored.encode("utf-8") == original,'));
 check("fresh marker absence guard",R.includes('"Fresh diagnostic marker file already exists"'));
 check("complete bounded raw progress archived",R.includes("DIAGNOSTIC_MARKER_BYTES = 65536")&&R.includes('exact_write(destination, raw, before["permissions"])'));
 check("no synthetic observed markers",R.includes("expected.startswith(raw)")&&R.includes('raw.count(b"\\n")'));
 check("whole source and audit retained",H.fingerprint(markerSource).git_blob_sha1==="3bd4266476987d0fc840278b6d13752b6a06149e"&&H.fingerprint(originalSource).git_blob_sha1==="8bc1ea9df234dd34f460f7bfb9fd663ff0742e15"&&H.fingerprint(fullAudit).git_blob_sha1==="fc750bfe4e75a970124aa9688e42231a51908825");
 check("instrumented45 commands match target",H.canon(markerSource.split("\n").filter(x=>x.trimStart().startsWith("#")))===H.canon(target.source_commands)&&target.source_commands.length===45);
 check("original4 queries retained",target.source_queries.length===4&&target.audit_queries.length===4);
 check("actual797 exact diagnostic fence2",R.includes('task["agentNumber"] == 797')&&R.includes('task["taskId"] == DIAGNOSTIC_TASK_ID and task["fence"] == 2'));
 check("no operative activation file created",!Object.prototype.hasOwnProperty.call(meta,"ACTIVATION.json"));
 const I=JSON.parse(meta["INPUT_BINDINGS.json"]),A=JSON.parse(meta["ACTIVATION.TEMPLATE.json"]),C=JSON.parse(meta["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),oldC=JSON.parse(oldMeta["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),G=JSON.parse(meta["SOURCE_IMPORT_CLOSURE.json"]),oldG=JSON.parse(oldMeta["SOURCE_IMPORT_CLOSURE.json"]);
 check("current target equals input target",H.canon(I.ordered_targets)==H.canon([target]));
 check("all fresh execution authority null",A.enabled===false&&A.task===null&&A.activation_id===null&&A.current_control_review_pin===null&&A.prior_accounting===null&&A.approved_preparation_commit===null);
 check("current fence2 metadata",A.required_fence===2&&I.authority.required_fence===2);
 check("one120 zero-admission grant",A.diagnostic_scope.cumulative_compile_seconds===120&&A.diagnostic_scope.compile_count===1&&A.diagnostic_scope.default_replay_count===0&&A.diagnostic_scope.full_literal_audit_count===0&&A.diagnostic_scope.admitted_components===0&&A.diagnostic_scope.diagnostic_object_admission===false);
 check("six exact count joins",H.canon(I.count_joins)===H.canon({historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}));
 check("same36 providers",C.objects.length===36&&H.canon(C.objects)===H.canon(oldC.objects));
 check("same accepted import graph",H.canon(C.accepted_imports)===H.canon(oldC.accepted_imports)&&H.canon(G.topological_order)===H.canon(oldG.topological_order));
 check("same72 carrier parts and81937768 bytes",C.objects.reduce((n,r)=>n+r.parts.length,0)===72&&C.objects.reduce((n,r)=>n+r.expected_object.bytes,0)===81937768);
 check("all current run pins bound",I.pins.runner.git_blob_sha1===H.fingerprint(R).git_blob_sha1&&I.pins.workflow.git_blob_sha1===H.fingerprint(V).git_blob_sha1&&I.pins.activation_template.git_blob_sha1===H.fingerprint(meta["ACTIVATION.TEMPLATE.json"]).git_blob_sha1);
 check("template exact script and workflow pins",A.approved_runner_sha256===H.fingerprint(R).sha256&&A.approved_workflow_sha256===H.fingerprint(V).sha256);
 check("closed manifest pin current",H.canon(A.closed_manifest_pin)===H.canon([H.fingerprint(meta["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,H.fingerprint(meta["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
 check("same8GiB750/30 resource ceiling",A.limits.memory_bytes===8589934592&&A.limits.cpu_seconds===600&&A.runner_budget_seconds===750&&I.final_reserve_seconds===30&&I.job_minutes===14&&I.step_minutes===13);
 check("workflow no permissions expansion",V.includes("permissions: {}")&&V.includes("timeout-minutes: 14")&&V.includes("timeout-minutes: 13"));
 check("workflow mandatory artifact preservation",V.includes("if: always()")&&V.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02")&&V.includes("if-no-files-found: error"));
 check("new alias current review required",V.includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")')&&I.required_peer_alias==="CURRENT_CONTROL_REVIEW.json");
 const ac=JSON.parse(meta["CURRENT_PREPARATION_ACCOUNTING.json"]);
 check("full original240 whole cost closed once",ac.original240.whole_seconds==="629.656233649"&&ac.original240.leaf_seconds_included_not_added==="600.028005673"&&ac.original240.counted_once_by_Root===true);
 check("current observation and unknown historical remainder",ac.known_lower_bound_seconds==="10015.0597478219926"&&ac.all_column50_seconds===null&&ac.prior_consumed_seconds===null&&ac.old70705==="INTERRUPTED_UNKNOWN"&&ac.unknown_remainder==="UNQUANTIFIED");
 for(const r of metadataInverse)check("metadata exact forward/inverse:"+r.path,r.forward===true&&r.whole_raw_inverse===true);
 return {schema:"p196-240diag1-current-author-comparisons-v1",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),rows,old_suites_repeated:0,native_execution:0};
}
