function(I){
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource")),checks=[];
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),ck=(name,pass)=>checks.push({name,pass:!!pass}),f=n=>I.files[n],j=n=>JSON.parse(f(n).text);
 for(const[n,v]of Object.entries(I.files)){const p=G.textPin(v.text);ck("Git "+n,p.git_blob===v.pin.git_blob);ck("SHA256 "+n,p.sha256===v.pin.sha256);ck("bytes "+n,p.bytes===v.pin.bytes);}
 const P=j("Publication"),A=j("Author"),F=j("FreezeReceipt"),C=j("ActualCommit"),D=j("Descriptor"),R=j("Required105"),M=j("ActualModules"),S=j("SourcePlan"),V=j("SourceValidation"),ST=j("StagingReview"),CH=j("ChangedFiles"),CI=j("CommitIntent"),PR=j("Prepare"),FC=j("FreezeCommand"),UP=j("UploadReceipt"),API=j("SourceAPI"),SG=j("SourceGenuine"),prefix="reports/research/EightUpperTailTenSixth625Source02/52318949287",source=f("Source").text,target=D.targets[0],module=target.module,rows=new Map(P.files.map(x=>[x.path,x]));
 ck("producer tuple",P.original_run===52318949287&&P.original_job===161808424814&&P.original_head==="54f117716a845ac29ee8b839fea440f7187489de"&&P.original_attempt===1);
 ck("executed first collector",P.publisher_run===52328056734&&P.publisher_commit==="b230648aae46fbd49dbc89df44ff363391107a1f");
 ck("complete original375",P.files.length===375&&P.complete_member_count===375);
 ck("collector no proof or ref",["proof_calls","intake_calls","source_helper_calls","commit_writes","ref_writes"].every(k=>P[k]===0));
 ck("receipt before data",eq(P.artifacts.map(x=>x.artifact_id),[18060586959,18060102499]));
 for(const x of P.artifacts){const q=A.selected_originals.find(y=>y.id===x.artifact_id);ck("archive "+x.artifact_id,!!q&&x.bytes===q.bytes&&x.sha256===q.sha256&&x.status==="EXACT_ARCHIVE_AND_MEMBERS_PREPARED");}
 for(const n of I.original_roles){const p=f(n).pin;ck("original custody "+n,P.files.some(x=>x.git_blob_sha===p.git_blob&&x.sha256===p.sha256&&x.bytes===p.bytes));}
 ck("upload selected data",UP.ACTUAL_ARTIFACT_ID==="18060102499"&&UP.ACTUAL_ARTIFACT_DIGEST===A.selected_originals[1].sha256);
 ck("actual stages pass",["ARCHIVE_OUTCOME","FREEZE_OUTCOME","PREPARE_OUTCOME","RESTORE_OUTCOME"].every(k=>UP[k]==="success")&&UP.FALLBACK_OUTCOME==="skipped");
 ck("no upload acceptance",UP.new_acceptance_claimed===false&&UP.new_targets_uncompiled===true&&UP.proof_actions===0);
 ck("frozen source",eq(f("Source").pin,A.source.pin)&&eq(f("Source").pin,SG.current));
 ck("frozen plan",F.source_plan.bytes===f("SourcePlan").pin.bytes&&F.source_input_plan_sha256===f("SourcePlan").pin.sha256);
 ck("Sixth625 map",eq(f("ActualModules").pin,A.accepted_input.map)&&Object.keys(M).length===625);
 ck("Sixth625 receipt",eq(f("ActualReceipt").pin,A.accepted_input.receipt));
 ck("Sixth625 plan",eq(f("ActualPins").pin,A.accepted_input.plan));
 ck("required105",eq(f("Required105").pin,A.required105)&&R.count===105&&Object.keys(R.records).length===105);
 for(const[name,record]of Object.entries(R.records))ck("complete record "+name,eq(record,M[name])&&eq(ST.accepted_dependency_bindings[name],record));
 ck("target not accepted",!Object.hasOwn(M,module));

 const seen=new Set(),active=new Set(),topo=[];let cycle=false,missing=false;
 function visit(n){if(seen.has(n))return;if(active.has(n)){cycle=true;return;}if(!M[n]){missing=true;return;}active.add(n);for(const c of M[n].imports||[])if(c.startsWith("P196."))visit(c);active.delete(n);seen.add(n);topo.push(n);}
 for(const n of target.imports)if(n.startsWith("P196."))visit(n);
 ck("actual closure",!cycle&&!missing&&seen.size===105&&eq([...seen].sort(),Object.keys(R.records).sort()));
 ck("serialized required set",R.ordered_required_modules.length===105&&eq([...R.ordered_required_modules].sort(),[...seen].sort()));
 const pos=new Map(R.ordered_required_modules.map((n,i)=>[n,i])),serialized_order_is_topological=[...seen].every(n=>(M[n].imports||[]).filter(c=>c.startsWith("P196.")).every(c=>pos.get(c)<pos.get(n)));
 ck("single target",S.target_order.length===1&&S.target_order[0]===module&&Object.keys(S.modules).length===1&&D.targets.length===1);
 for(const k of ["module","path","sha256","bytes","imports","endpoints","classification","definition_only","options"])ck("target "+k,eq(target[k],S.modules[module][k]));
 ck("source identity",target.git_blob===f("Source").pin.git_blob&&target.sha256===f("Source").pin.sha256&&target.bytes===f("Source").pin.bytes);
 ck("endpoint order",eq(target.endpoints,A.source.public_endpoints.map(x=>x.name))&&target.endpoints.length===2);
 ck("source imports",eq([...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),target.imports));
 ck("source options",eq([...source.matchAll(/^set_option .+$/gm)].map(x=>x[0]),target.options));
 ck("source API",eq(API.source,f("Source").pin)&&API.public_endpoint_names.length===2);
 for(const t of target.intended_types){ck("preserved statement "+t.name,source.split(t.source_header).length===2&&t.source_header.replace(/\s*:=\s*$/,"")===t.statement&&eq(G.textPin(t.statement),t.statement_pin));const q=API.own_declarations.find(x=>x.name===t.name);ck("API type "+t.name,!!q&&q.header===t.source_header);}
 ck("genuine source-only",SG.status==="GENUINE_PASS_SOURCE_API_PHYSICAL_CUSTODY_UNCOMPILED"&&SG.summary.failed===0&&SG.summary.source_corrections_requested===0&&SG.native_result===null&&SG.accepted_theorem_credit===0);
 ck("input identity",eq(F.actual_input,A.accepted_input.identity)&&eq(PR.accepted_input,F.actual_input)&&eq(ST.native_input,F.actual_input)&&eq(S.native_input,F.actual_input)&&eq(j("ActualInputBindings"),F.actual_input));
 ck("freeze scope",F.target_count===1&&F.proof_modules===1&&F.literal_modules===0&&F.printed_endpoints===2&&F.required_project_dependencies===105&&F.all_new_targets_uncompiled===true&&F.new_acceptance_claimed===false);
 ck("no proof calls",["compiler_invocations","checker_invocations","original_intake_main_invocations"].every(k=>F[k]===0&&PR[k]===0&&FC[k]===0)&&F.predicate_or_graph_queries===0&&F.remote_ref_mutations===0);
 ck("maintenance no proof calls",V.builds===0&&V.replays===0&&V.axiom_audits===0&&V.selected_proof_modules===0);
 ck("staging no proof/query",ST.compiler_invoked===false&&ST.checker_invoked===false&&ST.intake_main_invoked===false&&ST.predicate_evaluated===false&&ST.new_acceptance_claimed===false);
 ck("sources preserved",F.all_preexisting_sources_preserved===true&&ST.all_accepted_source_files_preserved===true&&CH.all_preexisting_sources_preserved===true);

 ck("LOCAL metadata",C.source_commit===F.source_commit&&C.source_tree===F.source_tree&&C.parent_commit===F.parent_commit&&C.local_branch===F.branch&&CI.tree===F.source_tree&&CI.parent===F.parent_commit);
 ck("distinct base/prerequisite",S.base_commit==="8a4befbde3cb808e83ac470d0ae6cdf4e139331d"&&F.parent_commit==="8e23fccf16d0e1326d8f7c7d0a2a8791f3c67d65"&&F.bundle_base==="d788998ed6ac44d7ec5c3549ab48990e47ec417d");
 ck("LOCAL unaccepted",C.status==="LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED"&&C.new_acceptance_claimed===false&&C.remote_ref_mutations===0);
 ck("receipt hashes",F.changed_files_sha256===f("ChangedFiles").pin.sha256&&F.source_validation_sha256===f("SourceValidation").pin.sha256&&F.staging_review_sha256===f("StagingReview").pin.sha256);
 for(const x of CH.files){const actual=rows.get(prefix+"/original_output/freeze/changed_files/"+x.path);ck("frozen file "+x.path,!!actual&&actual.sha256===x.sha256&&actual.bytes===x.bytes);}
 for(const x of ST.writes){const actual=rows.get(prefix+"/original_output/freeze/changed_files/"+x.path);ck("staged write "+x.path,!!actual&&actual.sha256===x.sha256&&actual.bytes===x.bytes);}
 ck("change counts",ST.writes.length===28&&CH.files.length===31);
 const bundle=rows.get(prefix+"/original_output/freeze/"+F.bundle.path),delta=rows.get(prefix+"/original_output/freeze/SOURCE_DELTA.patch");
 ck("opaque original bundle",!!bundle&&bundle.sha256===F.bundle.sha256&&bundle.bytes===F.bundle.bytes);
 ck("original source delta",!!delta&&delta.sha256===F.source_delta_sha256);
 ck("preparation limits",eq(FC.limits,{address_space_bytes:8589934592,cpu_affinity_count:1,cpu_seconds:1200,wall_seconds:1260})&&eq(PR.limits,FC.limits));
 ck("strict proof limits",S.limits.address_space_bytes===8589934592&&S.limits.cpu_affinity_count===1&&S.limits.threads===1&&S.limits.proof_action_cpu_seconds===1200&&S.limits.proof_action_wall_seconds===1210);
 ck("three exact refined arms retained",target.intended_types[1].statement.includes("(capCell k R 9 6=13 ∧ sixthLastLowAtNine k R=1 ∧ fifthLastLowAtEleven k R=1)")&&target.intended_types[1].statement.includes("(capCell k R 9 6=14 ∧ sixthLastLowAtNine k R=0 ∧ sixthLastLowAtTen k R=1)")&&target.intended_types[1].statement.includes("(capCell k R 9 6=18 ∧ sixthLastLowAtNine k R=0 ∧ fifthLastLowAtEleven k R=1)"));
 const failures=checks.filter(c=>!c.pass);
 return{schema:"p196.e8.upper-tail-source02-actual-freeze-independent-checks.v1",status:failures.length?"FAIL":"PASS_SOURCE_FREEZE_ONLY",checks,check_count:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,derived_topological_order:topo,serialized_order_is_topological,source:f("Source").pin,plan:f("SourcePlan").pin,LOCAL_source:C,opaque_bundle:{git_blob:bundle?.git_blob_sha,sha256:bundle?.sha256,bytes:bundle?.bytes,path:bundle?.path},opaque_body_reads:0,LOCAL_remote_GETs:0,compiler_calls:0,replay_calls:0,new_kernel_credit:0};
}
