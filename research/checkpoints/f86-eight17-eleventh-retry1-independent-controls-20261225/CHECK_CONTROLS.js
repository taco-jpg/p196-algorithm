function checkControls(i, fingerprint) {
 const checks=[],c=(name,passed)=>checks.push({name,passed:passed===true});
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),b=i.bodies,j=p=>JSON.parse(b[p]);
 const cache=new Map(),fp=s=>{if(!cache.has(s))cache.set(s,fingerprint(s));return cache.get(s);};
 const p=j("gate_pins.json"),old=j("prior/eleventh_first32f/gate_pins.json");
 const h={...p.files,"gate_pins.json":fp(b["gate_pins.json"]).sha256},oh={...old.files,"gate_pins.json":fp(b["prior/eleventh_first32f/gate_pins.json"]).sha256};
 const rows=i.packet_tree.tree.filter(x=>x.type==="blob"),t=new Map(rows.map(x=>[x.path,x])),orows=i.baseline_tree.tree.filter(x=>x.type==="blob"),ot=new Map(orows.map(x=>[x.path,x]));
 c("exact_candidate_commit_tree_parent",i.candidate_commit.sha==="760adc8a864801de3c971d27535cd01cba602bf4"&&i.candidate_commit.commit.tree.sha==="32a2141a98c55e9f28b62eb367d24acbcdd6e403"&&eq(i.candidate_commit.parents.map(x=>x.sha),["b430ad508efc9bfc1238cffa102896e6627ae174"]));
 c("complete_current_actual_tree",i.packet_tree.sha==="6f5eb6a3ac70e6864f1f61f08a5fe7be436894a6"&&!i.packet_tree.truncated&&i.packet_tree.tree.length===1573&&rows.length===1264);
 c("complete_original_actual_tree",i.baseline_tree.sha==="d0151662c2854d62d4bc028650cbfbe337ef441a"&&!i.baseline_tree.truncated&&orows.length===1192);
 for(const [level,child]of[["root","research"],["research","checkpoints"]]){
  const n=i["candidate_"+level],o=i["parent_"+level];
  c("unchanged_siblings_"+level,n.truncated===false&&o.truncated===false&&eq(n.tree.filter(x=>x.path!==child),o.tree.filter(x=>x.path!==child)));
  c("actual_tree_link_"+level,n.tree.find(x=>x.path===child).sha===i["candidate_"+child].sha&&o.tree.find(x=>x.path===child).sha===i["parent_"+child].sha);
 }
 const name="f86-eight17-eleventh-correlated-retry1-native-20261225",entry=i.candidate_checkpoints.tree.filter(x=>x.path===name);
 c("one_new_packet_only",!i.candidate_checkpoints.truncated&&!i.parent_checkpoints.truncated&&entry.length===1&&entry[0].sha===i.packet_tree.sha&&eq(i.candidate_checkpoints.tree.filter(x=>x.path!==name),i.parent_checkpoints.tree));
 c("pins_exact_complete_paths",Object.keys(p.files).length===1263&&eq(Object.keys(h).sort(),rows.map(x=>x.path).sort()));
 const fresh=[],inherited=[];
 for(const x of rows){
  if(typeof b[x.path]==="string"){const f=fp(b[x.path]);c("whole:"+x.path,x.mode==="100644"&&x.sha===f.git_blob_sha1&&x.size===f.bytes&&h[x.path]===f.sha256);fresh.push({path:x.path,...f});}
  else{const o=ot.get(x.path);c("inherited:"+x.path,!!o&&x.mode==="100644"&&x.sha===o.sha&&x.mode===o.mode&&x.size===o.size&&h[x.path]===oh[x.path]);inherited.push({path:x.path,bytes:x.size,sha256:h[x.path],git_blob_sha1:x.sha,mode:x.mode,authority:"Prior genuine e39 complete review and actual unchanged baseline tree"});}
 }
 c("98_fresh_1166_inherited",fresh.length===98&&inherited.length===1166);
 const changed=Object.keys(oh).filter(k=>oh[k]!==h[k]),added=Object.keys(h).filter(k=>oh[k]===undefined);
 c("all90_changes_read_in_full",changed.length===18&&added.length===72&&changed.concat(added).every(k=>typeof b[k]==="string"));
 const preserve=j("RETRY1_BASELINE_PRESERVATION.json");
 c("1192_unique_original_recovery_rows",preserve.rows.length===1192&&new Set(preserve.rows.map(x=>x.original_path)).size===1192);
 for(const x of preserve.rows){const o=ot.get(x.original_path),n=t.get(x.preserved_path);c("recover:"+x.original_path,!!o&&!!n&&o.sha===n.sha&&o.size===n.size&&o.mode===n.mode&&x.git_blob_sha1===o.sha&&x.bytes===o.size&&x.mode===o.mode&&x.sha256===oh[x.original_path]&&x.sha256===h[x.preserved_path]);}
 for(const path of["SOURCE_MANIFEST.json","BODY_BINDINGS.json"]){const m=j(path),rs=m.files;
  c("manifest_paths:"+path,rs.length===(path==="SOURCE_MANIFEST.json"?1260:1261)&&m.file_count===rs.length&&new Set(rs.map(x=>x.path)).size===rs.length&&eq(rs.map(x=>x.path).sort(),rows.filter(x=>!m.excluded_recursive_and_mutable_metadata.includes(x.path)).map(x=>x.path).sort()));
  for(const x of rs){const r=t.get(x.path);c("manifest:"+path+":"+x.path,!!r&&r.sha===x.git_blob_sha1&&r.size===x.bytes&&r.mode===x.mode&&h[x.path]===x.sha256);}
 }
 const oldReview=j("prior/first_activation0b/INDEPENDENT_CONTROL_REVIEW.json");
 c("genuine_prior_e39_review_exact",fp(b["prior/first_activation0b/INDEPENDENT_CONTROL_REVIEW.json"]).sha256==="817bdceaab344fa24c99f2fe872a5fede41062a27e2e2bbeb0a8c14c8587759d"&&oldReview.candidate.commit==="32f5fc988cffc25ec19d48788748bb3cedd0299d"&&oldReview.candidate.packet_tree===i.baseline_tree.sha);
 c("all1190_prior_immutable_approvals",eq(oldReview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(old.files).filter(([k])=>k!=="INDEPENDENT_CONTROL_REVIEW.json"))));
 function subst(path,before,after,n){const d=j(path);let f=before,r=after;c("delta_groups:"+path,d.groups===n&&d.substitutions.length===n);
  for(const s of d.substitutions){c("forward_pre:"+s.id,f.split(s.old).length-1===s.count&&fp(f).sha256===s.before_sha256);f=f.split(s.old).join(s.new);c("forward_post:"+s.id,fp(f).sha256===s.after_sha256);}
  for(const s of[...d.substitutions].reverse()){c("inverse_pre:"+s.id,r.split(s.new).length-1===s.count&&fp(r).sha256===s.after_sha256);r=r.split(s.new).join(s.old);c("inverse_post:"+s.id,fp(r).sha256===s.before_sha256);}
  c("complete_inverse:"+path,f===after&&r===before);
 }
 subst("CONTROLLER_DELTA.json",b["prior/eleventh_first32f/run_gate.py"],b["run_gate.py"],7);
 subst("WORKFLOW_DELTA.json",b["prior/eleventh_first32f/WORKFLOW.yml"],b["WORKFLOW.yml"],2);
 const cd=j("CONFIG_DELTA.json"),f=JSON.parse(JSON.stringify(old)),r=JSON.parse(JSON.stringify(p));
 c("configuration_six_groups",cd.changes.length===6&&cd.non_file_change_count===6);
 for(const s of cd.changes){c("config_pre:"+s.field,eq(f[s.field],s.old)&&eq(r[s.field],s.new));f[s.field]=s.new;r[s.field]=s.old;}
 f.files=p.files;r.files=old.files;c("complete_configuration_inverse",JSON.stringify(f,null,2)+"\n"===b["gate_pins.json"]&&JSON.stringify(r,null,2)+"\n"===b["prior/eleventh_first32f/gate_pins.json"]);
 const run=b["run_gate.py"],prior=b["prior/eleventh_first32f/run_gate.py"],suffix=run.slice(run.indexOf("def bind_restored(")),start=run.indexOf("        def stage(");
 c("same15986_restoration_main_suffix",suffix===prior.slice(prior.indexOf("def bind_restored("))&&fp(suffix).bytes===15986&&fp(suffix).sha256==="47775b268f437c2a4b1620991f7bc1948431988d5dc7f054bece0fc85a839a4f");
 c("same3921_native_stage",start>=0&&fp(run.slice(start,start+3921)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 for(const k of["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"])c("unchanged_helper:"+k,fp(b[k]).sha256===old.files[k]&&p.files[k]===old.files[k]);
 c("same43_manifest_complete",j("accepted_imports.json").imports.length===43&&fp(b["accepted_imports.json"]).sha256==="d0d9099352b95367715245643f167fc7896b79f7c7eb7a2820038c2245dd445e"&&p.files["accepted_imports.json"]===old.files["accepted_imports.json"]);
 c("same_scope_runtime_limits",eq(p.new_scope,{accepted_inputs:43,new_modules:1,new_endpoints:1,native_stages:3})&&eq(p.closure,old.closure)&&eq(p.runtime,old.runtime)&&eq(p.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
 const target=p.targets[0],sr=j("source_repair_review/INDEPENDENT_SOURCE_REVIEW.json"),hist=j("source_reviews/OuterElevenTenEightSeventeenEleventhSupport.json"),ep=j("ENDPOINTS.json").endpoints[0],source=b[target.source_file],audit=b[target.audit_file],auth=p.source_authorities[target.module];
 c("genuine_b430_source_review_exact",fp(b["source_repair_review/INDEPENDENT_SOURCE_REVIEW.json"]).sha256==="bd4e053e1661a1b939a66c408d6fbeba9462377a2f9342bfa3af391ed70c4677"&&auth.review_commit==="b430ad508efc9bfc1238cffa102896e6627ae174"&&auth.sha256===p.files[auth.file]&&auth.bytes===fp(b[auth.file]).bytes);
 c("source_review_actual_schema",sr.schema===1&&sr.status==="PASS_ELEVENTH43_PROJECTION_NORMALIZATION_SOURCE_REVIEW_UNCOMPILED"&&sr.candidate.commit===sr.candidate_commit&&sr.candidate_commit===auth.candidate_commit&&sr.candidate.sole_parent==="5b5c9fdc598b41f54396b1462fdd04f1845d8283");
 c("one_source_audit_complete_identity",p.targets.length===1&&fp(source).bytes===32087&&fp(source).sha256===target.source_sha256&&target.source_sha256===sr.source.sha256&&target.source_bytes===sr.source.bytes&&fp(audit).bytes===2476&&fp(audit).sha256===target.audit_sha256&&target.audit_sha256===sr.audit.sha256&&target.audit_bytes===sr.audit.bytes&&source===b["source_repair/draft/OuterElevenTenEightSeventeenEleventhSupport.lean.txt"]&&audit===b["source_repair/draft/FullTypeAudit.lean.txt"]);
 c("original17_14_complete_type_and_literal_audit",sr.original_binders===17&&sr.original_premises===14&&sr.new_premises===0&&sr.complete_source_type===sr.full_type&&sr.full_type===hist.full_type&&sr.full_type===ep.full_declaration&&sr.complete_literal_audit_type===sr.full_literal_type&&sr.full_literal_type===hist.full_literal_type&&sr.full_literal_type===ep.audit_literal_type&&eq(sr.public_telescope,hist.public_telescope)&&sr.full_audit_text===audit&&hist.full_audit_text===audit);
 c("same33_literal_support",eq(sr.literal_support,ep.literal_support)&&sr.literal_support.length===33&&new Set(sr.literal_support.map(JSON.stringify)).size===33);
 c("source_scope_not_native_approval",sr.module===target.module&&sr.endpoint===target.endpoints[0]&&eq(sr.scope,{accepted_inputs:43,new_modules:1,endpoints:1})&&eq(sr.exact_source_scope,{new_modules:1,endpoints:1})&&sr.approval_limits.source_review_only===true&&sr.approval_limits.control_review===false&&sr.approval_limits.native_activation===false);
 c("273_checks23_bodies_current_review",sr.independent_data_checks.count===273&&sr.independent_data_checks.all_passed===true&&sr.independent_data_checks.whole_bodies===23&&sr.independent_data_checks.whole_bytes===463220&&sr.independent_data_checks.actual_recursive_tree_entries===28&&sr.independent_data_checks.actual_tree_nontruncated===true);
 const rb=j("source_repair_review/INDEPENDENT_BODY_BINDINGS.json"),rc=j("source_repair_review/INDEPENDENT_DATA_CHECKS.json");
 c("complete_actual_repair_rows_and_checks",rb.length===23&&rc.length===273&&rc.every(x=>x.passed===true)&&fp(b["source_repair_review/INDEPENDENT_BODY_BINDINGS.json"]).sha256==="49578a6403f6693f80d595c318e9b590f090442567b576966fd0246c48e5a045"&&fp(b["source_repair_review/INDEPENDENT_DATA_CHECKS.json"]).sha256==="db394038729f4919843bfeeaa85acc3740acd01f07218ed6b1dca198d7d197ce");
 for(const x of rb){const id=fp(b["source_repair/"+x.path]);c("repair_body:"+x.path,id.bytes===x.bytes&&id.sha256===x.sha256&&id.git_blob_sha1===x.git_blob_sha1&&x.mode==="100644"&&p.files["source_repair/"+x.path]===x.sha256);}
 const sd=j("source_repair/EXACT_SOURCE_DELTA.json"),original=b["source_repair/original/OuterElevenTenEightSeventeenEleventhSupport.lean.txt"];let sf=original,si=source;
 for(const [n,s]of sd.spans.entries()){c("source_forward_unique:"+n,sf.split(s.old).length===2);sf=sf.replace(s.old,s.new);}
 for(const [n,s]of [...sd.spans].reverse().entries()){c("source_inverse_unique:"+n,si.split(s.new).length===2);si=si.replace(s.new,s.old);}
 c("four_source_spans182_bytes",sd.spans.length===4&&sd.byte_increase===182&&sf===source&&si===original&&fp(original).sha256===hist.source.sha256);
 const headers=s=>{const a=[...s.matchAll(/^(?:private )?(?:theorem|lemma|def|structure|abbrev|instance)\b/gm)];return a.map((m,n)=>{const part=s.slice(m.index,a[n+1]?.index??s.length);const cuts=[part.indexOf(":="),part.indexOf(" where")].filter(x=>x>=0);return cuts.length?part.slice(0,Math.min(...cuts)):part;});};
 c("all48_headers_identical",headers(source).length===48&&eq(headers(source),headers(original)));
 c("source_preservation_schema",sr.preservation.spans===4&&sr.preservation.added_bytes===182&&sr.preservation.all_edits_inside_one_private_proof===true&&sr.preservation.complete_forward_and_inverse===true&&sr.preservation.all48_headers_including2structures_identical===true&&sr.preservation.full_type_and_audit_unchanged===true&&sr.preservation.finite_model_and_certificate_text_unchanged===true&&sr.preservation.imports_options_resources_unchanged===true&&sr.preservation.accepted43_manifest_sha256===p.files["accepted_imports.json"]);
 const failed=j("source_repair/original_failure/run.json");
 c("original_failed_compile_no_accepted_object",failed.status==="failed"&&failed.targets.length===0&&failed.stages.length===1&&failed.stages[0].stage==="compile"&&failed.stages[0].returncode===1&&fp(b["source_repair/original_failure/compile.log"]).sha256===sr.native_evidence.original_log_identity.sha256);
 c("original_failure_evidence_exact",Object.keys(b).filter(k=>k.startsWith("first_failure_51902583816/")).length===13&&fp(b["first_failure_51902583816/ORIGINAL_FAILURE_CAPTURE.json"]).sha256==="27f776c1e8996cb2a0010a87a5caeeea08b4ef036df0e8d537c6f3db5c37a117"&&fp(b["first_failure_51902583816/ORIGINAL_JOB_LOG.txt"]).sha256==="fadb7122aef2cdf7c65bf2bdb7c41e6b22f42dc85b7f7763713763b1e3b403e5");
 c("honest_native_custody_qualification",sr.native_evidence.original_run===51902583816&&sr.native_evidence.original_job===160469256939&&sr.native_evidence.original_compile_exit===1&&sr.native_evidence.repaired_source_compiled===false&&sr.native_evidence.repaired_source_officially_replayed===false&&sr.native_evidence.full_literal_audit_executed===false&&sr.native_evidence.failed_recovery_sorryAx_rejected===true&&sr.native_evidence.original_zip_whole_custody_pending_offline===true);
 const req=j("CONTROL_REVIEW_REQUIREMENTS.json"),pending=j("INDEPENDENT_CONTROL_REVIEW.json");
 c("disabled_pending_exact_review_descriptor",p.enabled===false&&eq(Object.keys(p.control_review).sort(),["file","sha256"])&&p.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&p.control_review.sha256===p.files[p.control_review.file]&&pending.status==="PENDING_INDEPENDENT_CONTROL_REVIEW");
 c("required_approval_schema_and_limits",req.required_status==="PASS_EIGHT17_ELEVENTH43_SOURCE_CONTROL_REVIEW_INACTIVE"&&eq(req.approved_scope,p.new_scope)&&eq(req.approved_limits,p.limits)&&req.approved_workflow_sha256===fp(b["WORKFLOW.yml"]).sha256&&req.approved_input_handoff_sha256===p.files["ACCEPTED43_HANDOFF.json"]&&req.approved_immutable_input_count===1262&&req.packet_file_count===1264&&eq(req.genuine_source_authorities,p.source_authorities)&&eq(req.native_source_audits,p.targets));
 for(const[k,v]of Object.entries(req.approved_code_sha256))c("actual_code_hash:"+k,fp(b[k]).sha256===v&&p.files[k]===v);
 c("four_code_hashes",Object.keys(req.approved_code_sha256).length===4);
 c("exact_retry_route_and_schema",p.proposed_branch==="research/f86-eight17-eleventh-correlated-retry1-native-20261225"&&p.proposed_workflow===".github/workflows/research-f86-eight17-eleventh-correlated-retry1-native-20261225.yml"&&run.includes("BRANCH = '"+p.proposed_branch+"'")&&b["WORKFLOW.yml"].includes("branches: ["+p.proposed_branch+"]")&&run.includes(p.schema)&&b["WORKFLOW.yml"].includes(p.schema));
 const claim=j("READINESS_AND_FINALIZATION.json").claim_issuance;
 c("historical_fence1_issuance_not_fresh_authority",claim.taskId==="p196-r64-eight17-eleventh-native-43-1-1"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===1&&p.native_task_fence===1&&claim.expiresAt-claim.updatedAt===900000);
 c("author_no_native_model_provider_action",Object.values(j("AUTHOR_PREPARATION_OBSERVATIONS.json").actions).every(v=>v===0)&&Object.values(req.author_actions).every(v=>v===0));
 return {status:checks.every(x=>x.passed)?"PASS":"FAIL",checks,failures:checks.filter(x=>!x.passed),fresh,inherited,coverage:{current_files:1264,fresh_complete_bodies:fresh.length,fresh_bytes:fresh.reduce((s,x)=>s+x.bytes,0),prior_approved_unchanged_identities:inherited.length,changed_complete_bodies:90,approved_immutable_files:1262},execution:{data_only:true,Python_AST:false,controller:false,helpers:false,Lean:false,model:false,original_provider:false,native:false}};
}

