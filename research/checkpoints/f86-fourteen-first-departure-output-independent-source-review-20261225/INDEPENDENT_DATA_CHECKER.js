function verifyFirstDepartureOutputRepair(files,supp,g,author,H){
 const records=[],ck=(name,ok,detail=null)=>records.push({name,passed:!!ok,detail}),same=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint;
 const src="draft/OuterElevenTenEightSeventeenFourteenNineFirstDeparture.lean.txt",old=files["original/Source.lean.txt"],next=files[src],audit=files["draft/FullTypeAudit.lean.txt"],scope=JSON.parse(files["REPAIR_SCOPE.json"]),ops=JSON.parse(files["REPAIR_OPERATIONS.json"]),prior=JSON.parse(supp["authority/PriorSourceReview.json"]);
 ck("candidate_exact",g.commit.sha==="3eace8e1e0403e68addb29a4ec0f254998597f6c"&&g.commit.tree.sha==="223e3390fc29d342345534b1da0dba9c835a6d0e");
 ck("sole_failure_parent",same(g.commit.parents.map(p=>p.sha),["3e7211b1dcae99ffd0e6d4a4843ed9fe207716d8"]));
 const blobs=g.tree.tree.filter(r=>r.type==="blob");ck("seventeen_complete_current_files",blobs.length===17&&Object.keys(files).length===17&&!g.tree.truncated);
 for(const r of blobs){const id=fp(files[r.path]);ck("actual_current_body:"+r.path,id.bytes===r.size&&id.git_blob_sha1===r.sha&&r.mode==="100644",id);}
 const computed=H.buildGitTree(blobs.map(r=>({path:r.path,file:r.path,bytes:r.size,mode:r.mode,git_blob_sha1:r.sha})),H);ck("complete_packet_reconstruction",computed.sha===g.tree.sha&&g.tree.sha==="c81c59263da322d1c0cebb1af537dd4e6fbbdc43");
 ck("exact_additive_candidate",g.delta.files.length===17&&g.delta.files.every(r=>r.status==="added"&&r.deletions===0)&&same(g.delta.files.map(r=>r.filename).sort(),blobs.map(r=>g.root+"/"+r.path).sort()));
 ck("source_scope_identity",same(fp(next),scope.source)&&fp(next).sha256==="cadd1294c6a1d51d5b18911baee9c065cea16822488aa443b45a24a9f7892795");
 ck("audit_scope_identity",same(fp(audit),scope.audit)&&fp(audit).sha256==="2b09a25df596f913775c758ecd7352ea5f713228ef2ce257eb8377d464424757");
 ck("exact_original_failure_source",fp(old).sha256==="ec060231d13966016d36cbe3814133848363ee749957b6b81da7b6ce227c0dbc");
 ck("literal_audit_byte_exact",audit===files["original/Audit.lean.txt"]);
 ck("only_two_qualifications_one_comment",ops.length===3&&same(ops.map(o=>o.kind),["identifier_qualification","identifier_qualification","provenance_comment"]));
 ck("first_qualification_exact",ops[0].replacement===ops[0].old.replace("output q i","DecimalDigits.output q i"));
 ck("second_qualification_exact",ops[1].replacement===ops[1].old.replace("output e i","DecimalDigits.output e i"));
 let a=old;for(let i=0;i<ops.length;i++){ck("forward_unique:"+i,a.split(ops[i].old).length===2);a=a.replace(ops[i].old,ops[i].replacement);}ck("whole_forward_exact",a===next);
 a=next;for(let i=ops.length-1;i>=0;i--){ck("inverse_unique:"+i,a.split(ops[i].replacement).length===2);a=a.replace(ops[i].replacement,ops[i].old);}ck("whole_inverse_exact",a===old);
 const parse=s=>{const m=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)];return m.map((x,i)=>{const end=i+1<m.length?m[i+1].index:s.length,b=s.slice(x.index,end),h=b.slice(0,b.indexOf(" :="));return {name:x[3],kind:x[2],private:!!x[1],body:b,header:h,start:x.index};});};
 const before=parse(old),after=parse(next),decls=JSON.parse(files["original/PROOF_TYPES.json"]).declarations;
 ck("same_thirty_declaration_names",before.length===30&&after.length===30&&same(before.map(d=>d.name),after.map(d=>d.name))&&same(after.map(d=>d.name),decls.map(d=>d.name)));
 for(let i=0;i<after.length;i++){const d=after[i],b=before[i],expected=d.name==="growth_identity"?b.header.replace("output q i","DecimalDigits.output q i"):b.header;ck("exact_intended_header:"+d.name,d.header===expected);let inv=d.body;if(d.name==="growth_identity")inv=inv.replace("DecimalDigits.output q i","output q i");if(d.name==="matched_e_step")inv=inv.replace("DecimalDigits.output e i","output e i");ck("whole_declaration_inverse:"+d.name,inv===b.body);}
 const short=prior.endpoint.split(".").at(-1),pub=after.find(d=>d.name===short),type=pub.header.slice(("theorem "+short).length);
 ck("full_public_source_type",type===prior.complete_source_type);
 ck("full_public_suffix_unchanged",next.slice(pub.start)===old.slice(before.find(d=>d.name===short).start));
 const ast=audit.indexOf("example")+7,aend=audit.indexOf(" :=\n  "+prior.endpoint,ast),atype=audit.slice(ast,aend);
 ck("full_literal_audit_type",aend>ast&&atype===prior.complete_literal_audit_type);
 ck("audit_full_application",audit.includes(prior.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree")&&!audit.includes("intro t ht d L"));
 ck("original_contract_counts",prior.original_binders===17&&prior.original_premises===14&&prior.conclusion_implications===5);
 const prefix=type.slice(0,type.indexOf(" :\n"));let depth=0,groups=[],start=-1;for(let i=0;i<prefix.length;i++){if(prefix[i]==="("){if(depth===0)start=i;depth++;}else if(prefix[i]===")"){depth--;if(depth===0)groups.push(prefix.slice(start,i+1));}}const names=groups.map(s=>/^\((\w+)\s*:/.exec(s)?.[1]);
 ck("seventeen_binders_reparsed",same(names,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
 ck("same_imports",same(old.match(/^import .+$/gm),next.match(/^import .+$/gm)));
 ck("same_opens",same(old.match(/^open .+$/gm),next.match(/^open .+$/gm)));
 ck("same_options",same(old.match(/^set_option .+$/gm),next.match(/^set_option .+$/gm)));
 const stripped=next.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no_bare_output",!/(?<![\w.])output\b/.test(stripped));
 ck("no_proof_escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(stripped));
 ck("no_warning_suppression",!/set_option\s+linter\./.test(stripped));
 const copies=JSON.parse(files["original/EXACT_COPIES.json"]).copies;
 ck("fifteen_original_copy_records",copies.length===15);
 for(const c of copies){const provider=supp[c.provider==="Fourth"?"reference/FourthSource.lean.txt":"reference/AcceptedNineCorridor.lean.txt"];ck("whole_provider_copy:"+c.name,provider.split(c.text).length===2&&old.split(c.text).length===2&&["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(c.text)[k]===c[k]));let text=c.text;if(c.name==="growth_identity")text=text.replace("output q i","DecimalDigits.output q i");if(c.name==="matched_e_step")text=text.replace("output e i","DecimalDigits.output e i");ck("current_copy_or_qualified_inverse:"+c.name,next.split(text).length===2);}
 const foundation=supp["reference/Foundation.lean.txt"],basic=supp["reference/Basic.lean.txt"],manifest=JSON.parse(supp["authority/PriorSourceManifest.json"]);
 const aliases=[["reference/Basic.lean.txt","reference/accepted_sources/P196/Actual196NongrowthAdjacency/Basic.lean.txt"],["reference/Foundation.lean.txt","reference/accepted_sources/P196/Foundations/LychrelDigitSums.lean.txt"],["reference/FourthSource.lean.txt","pending/Fourth/Source.lean.txt"],["authority/PriorSourceClosure.json","EXACT_SOURCE_CLOSURE.json"]];
 for(const[p,oldp]of aliases){const r=manifest.rows.find(r=>r.path===oldp);ck("prior_manifest_join:"+p,!!r&&["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(supp[p])[k]===r[k]));}
 ck("intended_output_definition",foundation.includes("def output (q : Nat → Nat) (i : Nat) : Nat :=\n  (q i + carry q i) % 10"));
 ck("actual_parent_namespace_collision",basic.includes("namespace P196.Actual196NongrowthAdjacency")&&basic.includes("def output (x : Nat) (p q : State) : Nat :="));
 ck("current_namespace_is_nested",next.includes("namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenNineFirstDeparture"));
 ck("growth_uses_original_overflow_api",foundation.includes("theorem next_column_overflow_interior")&&after.find(d=>d.name==="growth_identity").body.includes("next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg"));
 ck("growth_uses_original_column_api",after.find(d=>d.name==="growth_identity").body.includes("have hc := column_equation q i")&&foundation.includes("theorem column_equation"));
 const cadm=JSON.parse(supp["authority/AcceptedNineCorridor_NATIVE_ADMISSION.json"]),ci=fp(supp["reference/AcceptedNineCorridor.lean.txt"]);
 ck("accepted_corridor_exact_source",cadm.status==="ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL3_TYPE_AXIOM"&&cadm.source.sha256===ci.sha256&&cadm.source.bytes===ci.bytes&&cadm.source.git_blob===ci.git_blob_sha1);
 ck("genuine_prior_review_identity",fp(supp["authority/PriorSourceReview.json"]).git_blob_sha1===g.prior_report_readback.git_blob_sha1&&g.prior_report_readback.commit==="4494a723f36c218fbd2cea8fe4afb872a3564f74");
 ck("prior_review_source_join",prior.candidate.commit==="86bfd375d17df6295aea2c01f46fb1957249c530"&&prior.status==="PASS_UNCOMPILED"&&prior.source.sha256===fp(old).sha256&&prior.audit.sha256===fp(audit).sha256);
 const actual=JSON.parse(files["original/run.json"]),projection=JSON.parse(supp["authority/OriginalProjectionReceipt.json"]),log=files["original/compile.log"];
 ck("actual_failure_commit",g.failure_commit.sha===scope.actual_failure.commit&&g.failure_commit.tree.sha===scope.actual_failure.tree&&same(g.failure_commit.parents.map(p=>p.sha),[scope.actual_failure.parent]));
 ck("held_projection_authority",fp(supp["authority/OriginalProjectionReceipt.json"]).git_blob_sha1===scope.actual_failure.blobs["ORIGINAL_PROJECTION_RECEIPT.json"]&&projection.status==="PASS_ROOT_COMPLETE_ORIGINAL_LOG1_PROJECTION");
 const prefix0="r64-fourteen-first-departure-zero-exclusion-native/",joins=[["original/Source.lean.txt",prefix0+"lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenFourteenNineFirstDeparture.lean"],["original/Audit.lean.txt",prefix0+"lean/Audits/OuterElevenTenEightSeventeenFourteenNineFirstDeparture.lean"],["original/compile.log",prefix0+"evidence/OuterElevenTenEightSeventeenFourteenNineFirstDeparture.compile.log"],["original/run.json",prefix0+"evidence/run.json"]];
 for(const[p,q]of joins){const r=projection.files[q];ck("original_projection_body:"+p,!!r&&["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(files[p])[k]===r[k])&&scope.actual_failure.blobs["projected_originals/"+q]===r.git_blob_sha1);}
 ck("actual_run_identity",projection.run_id===52032595975&&projection.job_id===160882392092&&projection.attempt===1&&actual.source_commit===projection.actual_head&&actual.source_commit==="efa1e15406cf1a6f769a479aec0f32d1ca5c2e2a");
 ck("one_failed_compile_no_successors",actual.status==="failed"&&actual.stages.length===1&&actual.stages[0].stage==="compile"&&actual.stages[0].returncode===1&&actual.native_processes_started===1&&actual.targets.length===0);
 ck("exact_failure_duration_and_log",actual.stages[0].seconds===122.149421106&&actual.stages[0].log_sha256===fp(log).sha256&&fp(log).bytes===3090);
 ck("observed_name_collision_and_cascade",log.includes("output q")&&log.includes("application type mismatch")&&log.includes("Nat → Nat")&&log.includes("unknown identifier 'growth_identity'"));
 ck("compiler_recovery_sorryAx_rejected",log.includes("sorryAx")&&projection.accepted_new_endpoints===0&&projection.proof_status.includes("not admitted"));
 ck("accepted54_postcheck_preserved",actual.stages[0].postcheck.status==="passed"&&actual.stages[0].postcheck.accepted_import_count===54&&actual.stages[0].postcheck.actual_link_count===54&&Object.keys(actual.stages[0].postcheck.new_object_hashes).length===0);
 ck("runtime5151_postcheck_preserved",actual.stages[0].postcheck.runtime.status==="passed"&&actual.stages[0].postcheck.runtime.actual_entries===5151&&actual.stages[0].postcheck.runtime.missing.length===0&&actual.stages[0].postcheck.runtime.extra.length===0&&actual.stages[0].postcheck.runtime.changed.length===0);
 ck("no_accepted_rerun_in_original",actual.old_source_compilations===0&&actual.old_replays===0&&actual.canonical_key_updates===0);
 ck("original_counters_and_zip_gap_exact",projection.original_request_slots.LOG===1&&projection.original_request_slots.ART===0&&projection.full_zip_acquired===false&&projection.full_zip_crc_validation_claimed===false);
 ck("seven_recorded_missing_stage_or_object_files",projection.completion.missing_files.length===7&&projection.completion.missing_files.every(r=>r.reason==="absent_from_preserved_original"));
 const closure=JSON.parse(supp["authority/PriorSourceClosure.json"]),graph=closure.graph,nodes=Object.keys(graph),target=prior.module;
 ck("historical_closure_preserved",closure.accepted_inputs===51&&closure.pending_inputs===2&&closure.new_modules===1&&nodes.length===54&&closure.total_nodes===54);
 ck("same_target_import",same(graph[target],next.match(/^import (.+)$/m)?.slice(1)));
 ck("exact_project_std_edge_counts",Object.values(graph).flat().filter(n=>n.startsWith("P196.")).length===90&&Object.values(graph).flat().filter(n=>n.startsWith("Std")).length===5);
 const ix=new Map(closure.topological_order.map((n,i)=>[n,i]));ck("54_topological_nodes",ix.size===54);
 for(const[n,ds]of Object.entries(graph)){ck("original_native_graph_join:"+n,same(ds,actual.source_graph[n]));for(const d of ds)if(d.startsWith("P196."))ck("dependency_order:"+n+"<-"+d,ix.has(d)&&ix.get(d)<ix.get(n));}
 const reached=new Set(),visit=n=>{if(reached.has(n))return;reached.add(n);for(const d of graph[n]??[])if(d.startsWith("P196."))visit(d);};visit(target);ck("minimal_reachable_cone",same([...reached].sort(),nodes.slice().sort()));
 ck("no_Corridor_import",!nodes.includes("P196.Direct196Nongrowth.OneLowTwoBackNineCorridor"));
 const admission=JSON.parse(supp["authority/FourthPruningFifth_NATIVE_ADMISSION.json"]),adid=fp(supp["authority/FourthPruningFifth_NATIVE_ADMISSION.json"]),later=prior.later_dependency_admission;
 ck("genuine_later_receipt_exact",admission.status==="GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION"&&admission.accepted_modules===3&&admission.accepted_endpoints===3&&adid.git_blob_sha1===later.receipt.git_blob_sha1&&adid.sha256===later.receipt.sha256&&adid.bytes===later.receipt.bytes);
 for(const p of later.targets){const x=admission.targets.find(t=>t.module===p.module);ck("later_admitted_dependency:"+p.module,!!x&&same(x.source,p.source)&&same(x.audit,p.audit)&&same(x.object,p.object)&&x.original_binders===17&&x.original_premises===14);ck("admission_mode_and_nulls:"+p.module,!!x&&x.object.original_zip_mode===33188&&x.object.original_permission_mode===420&&x.trace_sha256===null&&x.canonical_replay_key===null);}
 ck("minimal_current53_cone_not_cohort54",later.later_minimal_cone.accepted===53&&later.later_minimal_cone.target_uncompiled===1&&later.later_minimal_cone.Fifth_included===false&&!nodes.some(n=>n.endsWith("FourteenFourFifteenthSupport")));
 const recipe=JSON.parse(files["DATA_INPUT_RECIPE.json"]);for(const p of recipe.files)ck("author_complete_input:"+p,typeof files[p]==="string");
 ck("exact_65_author_records",author.checks===65&&same(author,JSON.parse(files["AUTHOR_DATA_CHECKS.json"])));
 for(const r of author.records)ck("reproduced_author:"+r.name,r.passed===true);
 const correction=JSON.parse(files["author_history/SELECTOR_CORRECTION.json"]),initial=files["author_history/INITIAL_DATA_CHECKER.js"];
 ck("author_selector_only_correction",initial.split(correction.change.before).length===2&&initial.replace(correction.change.before,correction.change.after)===files["AUTHOR_DATA_CHECKER.js"]&&correction.proof_source_changes_after_first_DATA_attempt===0&&correction.native_execution===false);
 const claim=JSON.parse(files["CURRENT_SOURCE_CLAIM.json"]);
 ck("frozen_source_ownership_snapshot",claim.taskId==="p196-r64-fourteen-nine-first-departure-source"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===3&&claim.updatedAt===1798333147080&&claim.expiresAt===1798334047080&&claim.resultEventId===null);
 ck("source_pending_not_execution_approval",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.independent_review==="PENDING"&&scope.native_compilation==="PENDING"&&scope.main_mutation===false);
 const failed=records.filter(r=>!r.passed);
 return {schema:1,status:failed.length?"FAIL_INDEPENDENT_SOURCE_DATA":"PASS_INDEPENDENT_SOURCE_DATA",check_count:records.length,records,failed,source:fp(next),audit:fp(audit),complete_source_type:type,complete_literal_audit_type:atype,qualification:"Independent pure DATA checks plus separately recorded source/API review. No Lean, project helper, native model, original provider or ref action. This is source-only review, not native acceptance."};
}
