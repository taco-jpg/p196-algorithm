function verifyCompleted306RelayPeer(x){
 const i=JSON.parse(x.author_input_text),U=new Function(i.utility+";return P196RawDataBytes;")();
 const id=t=>U.rawIdentity(U.utf8Encode(t)),canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),out=[];
 const ok=(n,b)=>{if(!b)throw Error(n);out.push({name:n,status:"PASS"});};
 const F=Object.fromEntries(i.files.map(f=>[f.name,f])),c=F["relay_log.py"].after,w=F["workflow.inactive.yml"].after,s=JSON.parse(F["relay-spec.json"].after),a=JSON.parse(F["run-activation.json"].after);
 for(const f of i.files)ok("complete empty-to-selected inverse "+f.name,f.before===""&&eq(id(f.after),f.after_identity));
 for(const[k,n]of[["controller_git_blob","relay_log.py"],["spec_git_blob","relay-spec.json"],["workflow_git_blob","workflow.inactive.yml"]])ok("exact activation pin "+k,a[k]===id(F[n].after).computed_git_blob);
 ok("inactive authority",a.state==="INACTIVE_SOURCE_ONLY"&&["base_commit","root_review","fresh_log_clearance","allow_issue505_recovery_comment"].every(k=>a[k]===null));
 ok("spec source and workflow pins",c.includes('SPEC_GIT = "'+a.spec_git_blob+'"')&&w.includes(a.controller_git_blob)&&w.includes(a.spec_git_blob));
 for(const[n,r]of Object.entries(i.observations))ok("exact saved observation "+n,id(r.raw).computed_git_blob===r.pin);
 const J=JSON.parse(i.observations.jobs.raw),j=J.jobs[0],o=s.old_run;
 ok("complete original attempt singleton",J.total_count===1&&J.jobs.length===1);
 ok("actual306 identity and terminal fields",Object.entries({id:o.job_id,run_id:o.run_id,run_attempt:1,head_sha:o.head_sha,head_branch:s.branch,workflow_name:o.workflow_name,name:o.job_name,status:"completed",conclusion:"failure",completed_at:o.completed_at}).every(([k,v])=>j[k]===v)&&o.run_id===52030181685&&o.job_id===160874489354&&o.head_sha==="8445c9ee93a6a9a60a0f672fe8fac4637aade881");
 const O=JSON.parse(x.original302_spec_text),pin=r=>({bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.computed_git_blob});
 ok("original302 binding and failed stage12 pins",eq(pin(s.original_binding),pin(O.original.binding))&&eq(s.fixed_member_pins["child/evidence/stage-results/12-compile.json"],O.original.stage_rows.find(r=>r.name==="12-compile").record));
 ok("nine exact selected raw paths",eq(s.selected_members,x.expected_selected_members));
 ok("literal original producer protocol",id(i.producer.raw).computed_git_blob==="70f5e0b2796d6cabaefbd4f1403ab0d5fe9c8d09"&&i.producer.raw.includes("ORIGINAL302_RAW_CHUNK ")&&s.chunk_schema==="p196-original302-diagnostic-raw-chunk-v1"&&s.chunk_raw_bytes===49152);
 const rules=[
 ["activation scope",['changed == {w["active_path"], w["activation_path"]}','git("rev-parse", "HEAD^") == activation["base_commit"]','activation["allow_issue505_recovery_comment"] is True']],
 ["fresh exact attempt gates sole log",['"/attempts/1/jobs?per_page=100", 1)','all(job.get(key) == value for key, value in expected.items())','need(self.metadata_verified, "Completed exact-job metadata must precede the one log request")']],
 ["one log and operation counters",['"/actions/jobs/" + str(old["job_id"]) + "/logs", 1)','need(self.counts[kind] < limit','self.save_json(stem + ".intent.json"']],
 ["bounded API routes",['("POST", "/issues/505/comments", 1)','("POST", "/git/blobs")','re.fullmatch("/git/blobs/[0-9a-f]{40}", path)','raise Rejected("Unapproved API operation")']],
 ["safe storage redirect",['class NoRedirect','urllib.request.ProxyHandler({}), NoRedirect()','parts.scheme == "https"','parts.username is None and parts.password is None','parts.port in (None, 443)','urllib.request.Request(url, headers={"Accept-Encoding": "identity",']],
 ["single storage transfer",['need(self.counts["log_storage_transfer"] == 0','self.counts["log_storage_transfer"] = 1']],
 ["bounded streamed partial log",['target = cap if declared is None else min(cap, declared)','response.read(min(65536, target - length))','output.flush()','"BOUNDED_PARTIAL_JOB_LOG"','need(self.log_complete,']],
 ["strict JSON and base64",['need(key not in answer, "Duplicate JSON key")','parse_constant=bad','base64.b64decode(encoded, validate=True)','base64.b64encode(block).decode("ascii") == encoded']],
 ["exact chunk joins",['type(row["part"]) is int','type(row["offset"]) is int','row["offset"] == (row["part"]-1)*width','row["part"] not in group["blocks"]','set(group["blocks"]) != set(range(1, group["parts"]+1))','identity(block) == chunk_record','identity(raw) == group["record"]']],
 ["selected bounds",['whole["bytes"] <= self.limits["selected_file_bytes"]','total <= self.limits["selected_total_bytes"]','rel(name)']],
 ["original binding joins",['candidate["source_commit"] == self.spec["original_source"]','str(candidate["run_id"]) == str(self.spec["original_run"])','str(candidate["attempt"]) == "1"','name in binding["files"] and identity(raw) == pin(binding["files"][name])']],
 ["honest missing and unauthenticated members",['"MISSING_INCOMPLETE_OR_REJECTED"','"REJECTED_FIXED_PIN_MISMATCH"','"LOGGED_CHUNKS_ONLY"','"PINNED_ORIGINAL_BINDING"']],
 ["complete Git readbacks",['parsed.get("size") == len(raw)','decoded == raw and identity(decoded) == record','"EXACT_READBACK_CREATE_OUTCOME_UNCONFIRMED"']],
 ["token and exception secrecy",['self.token.encode() not in raw','self.token not in comment','"signed_url_saved": False','external exception text withheld.']],
 ["whole and all-selected status",['if self.metadata_verified and self.log_complete and whole_ok and selected_ok and published_ok','"HONEST_PARTIAL_LOG_OR_SELECTED_RAW_RECOVERY"']],
 ["one bounded comment",['if row["status"].startswith("EXACT_READBACK"):','len(comment.encode()) <= self.limits["comment_bytes"]','self.api("issue_comment", "/issues/505/comments", "POST"']],
 ["local partial custody",['self.save_json("receipts/publications.json"','relay.save_json("receipts/final-local-status.json"','self.save_json("receipts/request-counts.json"']]
 ];
 for(const[n,parts]of rules)ok(n,parts.every(p=>c.includes(p)));
 ok("raw log saved to Git before parsing",c.indexOf("self.publish(log_path.name, raw)")<c.indexOf("self.decode_log(raw)"));
 ok("counters persist before network",c.indexOf("self.counts[kind] += 1")<c.indexOf("response = self.opener.open(request"));
 ok("no archive cancellation or ref route",!c.includes('"/artifacts/')&&!c.includes('"/cancel')&&!c.includes('"/git/refs'));
 ok("exact resource and publication bounds",s.limits.log_bytes===25165824&&s.limits.selected_file_bytes===4194304&&s.limits.selected_total_bytes===8388608&&s.limits.blob_creates===16&&s.limits.blob_readbacks===16&&s.limits.comment_bytes===16384&&s.limits.issue_comments===1);
 ok("hard360 plus internal320/350",w.includes("timeout --signal=TERM --kill-after=10s 350s")&&c.includes("limit = 350 if self.finalizing else 320")&&s.limits.os_timeout_seconds===360);
 ok("permissions trigger isolation and always-upload",["contents: write","issues: write","actions: read","cancel-in-progress: false","persist-credentials: false","if: always()","timeout-minutes: 12"].every(p=>w.includes(p))&&!w.includes("workflow_dispatch")&&!w.includes("schedule:"));
 const P=Object.fromEntries(i.amendment.pairs.map(p=>[p.name,p]));
 for(const p of i.amendment.pairs){ok("amendment original "+p.name,eq(id(p.before),p.before_identity));ok("amendment selected "+p.name,eq(id(p.after),p.after_identity));}
 const d=i.amendment.source_span;
 ok("only optional parsed-prefix BOM correction",P.source.before.split(d.before).length===2&&P.source.before.replace(d.before,d.after)===c&&P.source.after===c&&d.after.includes('prefix = prefix[3:].strip()'));
 ok("workflow only pin and deadline changes",P.workflow.before.replace(P.source.before_identity.computed_git_blob,P.source.after_identity.computed_git_blob).replace(i.amendment.timeout.before,i.amendment.timeout.after)===w&&P.workflow.after===w);
 const A=JSON.parse(P.activation.before);A.controller_git_blob=id(c).computed_git_blob;A.workflow_git_blob=id(w).computed_git_blob;
 ok("activation only exact source/workflow pin changes",JSON.stringify(A,null,2)+"\n"===P.activation.after&&P.activation.after===F["run-activation.json"].after);
 const H=JSON.parse(i.observations.failures.raw);
 ok("prior two zero-byte tools and unknown underlying attempts",H.nonterminal.root_bytes===0&&H.terminal.root_bytes===0&&s.lineage.prior_root_log_tool_calls===2&&s.lineage.underlying_prior_provider_attempts==="UNKNOWN");
 ok("no native archive or acceptance claim",Object.values(s.claims).every(v=>v===false)&&s.lineage.original302_archive_requests===0&&s.lineage.original306_archive_requests===0);
 ok("author42 exact once",x.author_reproduction.status==="EXACT_ONCE"&&x.author_reproduction.checks===42&&x.author_reproduction.result_text===x.author_checks_text);
 const IX=JSON.parse(x.author_index_text);
 ok("all four final runtime publication paths match complete bodies",IX.runtime_files.length===4&&i.files.every(f=>IX.runtime_files.some(r=>r.path===f.path&&eq(pin(r),f.after_identity))));
 ok("complete nine-path author publication scope",IX.runtime_files.length+IX.metadata_files.length+1===9&&IX.publication_index_path.endsWith("/INDEX.json"));
 for(const [label,raw]of [["CompleteSourceInput.json",x.author_input_text],["VerifySource.js",x.author_verifier_text],["SourceChecks.json",x.author_checks_text]])ok("author publication identity "+label,IX.metadata_files.some(r=>r.path.endsWith("/"+label)&&eq(pin(r),id(raw))));
 const D=JSON.parse(x.full_amendment_text);
 ok("complete original correction inverse identity",IX.metadata_files.some(r=>r.path.endsWith("/FullCorrectionInverse.json")&&r.git_blob===id(x.full_amendment_text).computed_git_blob));
 ok("complete correction inverse equals embedded three pairs and spans",eq(D.pairs,i.amendment.pairs)&&eq(D.source_span,i.amendment.source_span)&&eq(D.timeout,i.amendment.timeout));
 return {schema:"p196-original306-log-relay-independent-source-review-v1",status:"PASS_SOURCE_ONLY",count:out.length,failed:0,checks:out,provider_requests:0,native_execution:false,python_execution:false,ref_mutations:0,source_edits_by_reviewer:0,closed_findings:["BOM parser-only normalization","350s TERM plus10s KILL hard360"],actual_log_or_stage12_recovery_observed:false};
}