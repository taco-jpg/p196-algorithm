function decls(t){const ms=[...t.matchAll(/^(private )?(theorem|def|abbrev|lemma) ([A-Za-z0-9_]+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:t.length;const block=t.slice(m.index,end).split(/^#print axioms/m)[0].replace(/\nend [^\n]*\n?$/,"");const split=block.indexOf(":=");const head=block.slice(0,split);let dep=0,colon=-1;for(let j=0;j<head.length;j++){if("([{".includes(head[j]))dep++;if(")]}".includes(head[j]))dep--;if(head[j]===":"&&dep===0)colon=j;}return {name:m[3],private:!!m[1],block,header:head,type:head.slice(colon+1).trim(),telescope:head.slice(m[0].length,colon),proof:block.slice(split+2)};});}

function strip(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}function splitTop(s,sep){let d=0,a=[],last=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(d===0&&s.startsWith(sep,i)){a.push(s.slice(last,i).trim());last=i+sep.length;i+=sep.length-1;}}a.push(s.slice(last).trim());return a;}function args(t){let d=0,start=0,out=[];for(let i=0;i<t.length;i++){if(t[i]==="("){if(d===0)start=i+1;d++;}if(t[i]===")"){d--;if(d===0){const a=t.slice(start,i).match(/^\s*([^:]+):/);if(a)out.push(...a[1].trim().split(/\s+/));}}}return out;}

function custody(files,H,remote,check){
const ROOT="research/checkpoints/f86-one-ten-eight-seventeen-complete-state-phase-b-attachment-source176",MAIN="ccb095d79b6a31a0b6a2d95c00db8a82333f0a29",SIDE="6ed84c58e27ec16fda897e3d6d3468e3ca22babe";
const json=p=>JSON.parse(files[p]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), fpEq=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
const rows=remote.current_packet.tree.filter(x=>x.type==="blob"), names=Object.keys(files).filter(p=>!p.startsWith("readback/")).sort();
check("whole_main_count",names.length===38);
check("actual_packet_complete",rows.length===38&&!remote.current_packet.truncated);
check("exact_current_paths",eq(names,rows.map(x=>x.path).sort()));
for(const r of rows){const f=H.fingerprint(files[r.path]);check("whole_current:"+r.path,f.git_blob_sha1===r.sha&&f.bytes===r.size&&f.mode===r.mode,{binding:f});}
check("reconstructed_current_packet",H.buildGitTree(rows.map(x=>({path:x.path,mode:x.mode,git_blob_sha1:x.sha})),H).sha==="3b209cff04c07e83c0e65ac3665951605a8fba54");
const raw=remote[MAIN+"/raw"],delta=remote[MAIN+"/delta"],sr=remote[SIDE+"/raw"],sd=remote[SIDE+"/delta"];
check("current_raw_commit",raw.sha===MAIN&&raw.tree.sha==="50bafeff3581957ba828e56fdb232bf7c50bf01f"&&raw.parents.length===1&&raw.parents[0].sha==="e763d46448380014d9675c7939a161c5fd19a65c");
check("exact_current_additions",delta.files.length===38&&delta.files.every(x=>x.status==="added"&&x.filename.startsWith(ROOT+"/")&&H.fingerprint(files[x.filename.slice(ROOT.length+1)]).git_blob_sha1===x.sha));
check("author_sidecar_raw",sr.sha===SIDE&&sr.parents.length===1&&sr.parents[0].sha===MAIN&&sr.tree.sha==="dbc9cbabe7c117d2dee37512cdf8416ab1d26c27");
check("author_sidecar_three_additions",sd.files.length===3&&sd.files.every(x=>x.status==="added"&&x.filename.startsWith(ROOT+"-readback/")));
for(const x of sd.files){const p="readback/"+x.filename.slice((ROOT+"-readback/").length);check("whole_author_sidecar:"+p,H.fingerprint(files[p]).git_blob_sha1===x.sha);}
const rb=json("readback/SOURCE_READBACK.json"),dep=json("CURRENT_DEPENDENCY_BINDINGS.json");
check("author_readback_current_candidate",rb.candidate.commit===MAIN&&rb.candidate.tree===raw.tree.sha&&rb.candidate.packet_tree===remote.current_packet.sha&&rb.candidate.root===ROOT);
check("author_coverage_count",rb.coverage.length===38&&rb.counts.files===38);
check("author_coverage_all_hashes",rows.every(x=>rb.coverage.some(y=>JSON.stringify(y).includes(x.sha))));
for(const [p,b]of Object.entries(dep.exact_reference_bindings))check("reference_identity:"+p,fpEq(H.fingerprint(files[p]),b));
check("parent_packet_complete",remote.parent_packet.sha===dep.parent.packet_tree&&!remote.parent_packet.truncated);
check("parent_raw",remote.parent_raw.sha===dep.parent.commit&&remote.parent_raw.tree.sha===dep.parent.tree&&remote.parent_raw.parents.length===1&&remote.parent_raw.parents[0].sha===dep.parent.parent);
check("parent_readback_raw",remote.parent_readback_raw.sha===dep.parent.readback.commit&&remote.parent_readback_raw.tree.sha===dep.parent.readback.tree&&remote.parent_readback_raw.parents.length===1&&remote.parent_readback_raw.parents[0].sha===dep.parent.commit);
for(const [p,b]of Object.entries(dep.exact_reference_bindings).filter(([p,b])=>b.commit===dep.parent.commit&&b.file)){
const row=remote.parent_packet.tree.find(r=>r.type==="blob"&&r.path===b.file), f=H.fingerprint(files[p]);check("actual_checked_parent_path:"+p,!!row&&row.sha===f.git_blob_sha1&&row.size===f.bytes&&row.mode===f.mode);}
check("parent_review_raw",remote.parent_review_raw.sha===dep.parent.source_review);
}

function interfaces(files,H,remote,check,parse,typesHelper){
const {strip,splitTop,args}=typesHelper,ds=p=>parse(files[p]),last=p=>ds(p).at(-1),json=p=>JSON.parse(files[p]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),normal=s=>s.replace(/\s+/g," ").trim();
const fpEq=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
const generic="draft/OneTenEightSeventeenFullPhaseBExit.lean",ga="draft/OneTenEightSeventeenFullPhaseBExitAudit.lean",actual="draft/SeventeenOneU26OneVariablePhaseBExit.lean",aa="draft/SeventeenOneU26OneVariablePhaseBExitAudit.lean";
const pg="reference/ParentSource/OneTenEightSeventeenFullPhase.lean",pga="reference/ParentSource/OneTenEightSeventeenFullPhaseAudit.lean",pa="reference/ParentSource/SeventeenOneU26OneVariablePhaseExit.lean",paa="reference/ParentSource/SeventeenOneU26OneVariablePhaseExitAudit.lean";
const g=last(generic),gl=last(ga),a=last(actual),al=last(aa),gp=last(pg),gap=last(pga),ap=last(pa),aap=last(paa),composition=json("SOURCE_COMPOSITION.json"),types=json("PUBLIC_TYPES.json");
for(const [p,n]of [[generic,31],[ga,31],[actual,50],[aa,50]]){const d=last(p);
check("single_public_declaration:"+p,ds(p).length===1&&!d.private);
check("argument_count:"+p,args(d.telescope).length===n,{arity:n});
check("no_proof_escape:"+p,!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(files[p]));
check("explicit_elaboration_options:"+p,files[p].includes("set_option autoImplicit false")&&files[p].includes("set_option Elab.async false"));}
for(const[x,p,label]of [[g,gp,"generic_source"],[gl,gap,"generic_literal"]]){const parts=splitTop(x.type,"∧"),newBody=strip(parts[1]);
check(label+"_unchanged_telescope",x.telescope===p.telescope);
check(label+"_two_top_conjuncts",parts.length===2);
check(label+"_entire_parent_first_conjunct",strip(parts[0])===p.type.trim());
check(label+"_same_complete_selected_witness",newBody.startsWith(p.type.trim()+" ∧"));
const tail=newBody.slice(p.type.trim().length+2).trim(),guard=splitTop(strip(tail),"→");check(label+"_conclusion_guard",guard.length===2&&strip(guard[0])==="P j=8 ∨ P j=17");}
for(const[x,p,label]of [[a,ap,"actual_source"],[al,aap,"actual_literal"]]){const xp=splitTop(x.type,"→"),pp=splitTop(p.type,"→"),xc=splitTop(strip(xp.at(-1)),"∧"),pc=splitTop(strip(pp.at(-1)),"∧"),xt=splitTop(strip(xc[1]),"→"),pt=splitTop(strip(pc[1]),"→");
check(label+"_unchanged_telescope",x.telescope===p.telescope);
check(label+"_exact_twelve_leading_guards",xp.length===13&&pp.length===13&&eq(xp.slice(0,12),pp.slice(0,12)));
check(label+"_two_top_conjuncts",xc.length===2);
check(label+"_entire_parent_first_conjunct",strip(xc[0])===strip(pp.at(-1)));
check(label+"_exact_five_later_guards",xt.length===6&&pt.length===6&&eq(xt.slice(0,5),pt.slice(0,5)));
check(label+"_same_complete_selected_witness",xt.at(-1).startsWith(pt.at(-1)+" ∧"));
const tail=xt.at(-1).slice(pt.at(-1).length+2).trim(),guard=splitTop(strip(tail),"→");check(label+"_conclusion_guard",guard.length===2&&strip(guard[0])==="P j=8 ∨ P j=17");}
const supplier=last("reference/PhaseB/EightSeventeenExitPorts.lean"),sl=last("reference/PhaseB/EightSeventeenExitPortsAudit.lean");
check("supplier_19_arguments",args(supplier.telescope).length===19&&args(sl.telescope).length===19);
const shifted=supplier.type.trim().replace(/\bi\b/g,"j"),shiftedLiteral=sl.type.trim().replace(/\bi\b/g,"j");
check("source_return_template",composition.new_phase_b_result_at_same_j===shifted);
check("expanded_literal_return_template",composition.new_phase_b_literal_result_at_same_j===shiftedLiteral);
function newReturn(x,p,isActual){let old,w;if(isActual){const xp=splitTop(x.type,"→"),pp=splitTop(p.type,"→"),xc=splitTop(strip(xp.at(-1)),"∧"),pc=splitTop(strip(pp.at(-1)),"∧");w=splitTop(strip(xc[1]),"→").at(-1);old=splitTop(strip(pc[1]),"→").at(-1);}else{w=strip(splitTop(x.type,"∧")[1]);old=p.type.trim();}return strip(splitTop(strip(w.slice(old.length+2).trim()),"→")[1]);}
check("generic_full_supplier_return",newReturn(g,gp,false)===shifted);
check("actual_full_supplier_return",newReturn(a,ap,true)===shifted);
check("generic_full_supplier_literal_return",newReturn(gl,gap,false)===shiftedLiteral);
check("actual_full_supplier_literal_return",newReturn(al,aap,true)===shiftedLiteral);
const phaseArgs=["P","U","W","L","j","hP","hU","hT","hR","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR","(states j after (Nat.le_refl j)).1","phaseB","notNine"];
check("supplier_actual_argument_map",eq(composition.supplier_application_arguments.map(x=>x.supplied),phaseArgs));
check("supplier_formal_argument_map",eq(composition.supplier_application_arguments.map(x=>x.formal),args(supplier.telescope)));
const call="exact P196.Research.EightSeventeenExitPorts.same_eight_seventeen_non_nine_exit_ports "+phaseArgs.join(" ");
for(const[d,label]of [[g,"generic"],[a,"actual"]]){
check(label+"_exact_supplier_call",normal(d.proof).endsWith(call));
check(label+"_single_parent_application",(d.proof.match(/have previous :=/g)||[]).length===1);
check(label+"_single_exit_destruct",(d.proof.match(/obtain ⟨j,after/g)||[]).length===1);
check(label+"_same_witness_constructor",d.proof.includes("refine ⟨j,after,ancestorRoom,room,notNine,states,nines,swaps,\n    ancestorAfter,qNotThree,qNotEight,qNotTwelve,qNotSeventeen,phaseA,?_⟩"));
check(label+"_whole_previous_first",d.proof.includes("refine ⟨previous,?_⟩"));
check(label+"_no_new_induction_search",!/\b(induction|omega|decide|aesop|cases|by_contra)\b/.test(d.proof));}
check("actual_existing_selected_j",a.proof.includes(":= previous.2 q4215 q4415 u4 q483 q4910"));
check("generic_exact_parent_call",normal(g.proof).includes("same_complete_two_phase_first_exit "+args(gp.telescope).join(" ")+" refine"));
check("actual_exact_parent_call",normal(a.proof).includes("same_u26_one_variable_phase_first_exit "+args(ap.telescope).join(" ")+" h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40 refine"));
check("actual_exact_head_copy",files[pa].includes(composition.exact_copied_head_proof)&&a.proof.includes(composition.exact_copied_head_proof)&&fpEq(H.fingerprint(composition.exact_copied_head_proof),composition.exact_copied_head_binding));
check("generic_audit_application",normal(gl.proof)==="by exact P196.Research.OneTenEightSeventeenFullPhaseBExit."+g.name+" "+args(g.telescope).join(" "));
check("actual_audit_application",normal(al.proof)==="by exact P196.Research.SeventeenOneU26OneVariablePhaseBExit."+a.name+" "+args(a.telescope).join(" "));
for(const[k,x,l,paths]of [["generic",g,gl,[generic,ga]],["actual",a,al,[actual,aa]]]){const t=types[k];
check(k+"_metadata_source_type",t.complete_source_type===x.header.slice(("theorem "+x.name).length).trimEnd()&&t.full_type===t.complete_source_type&&t.source_header===x.header.trimEnd());
check(k+"_metadata_literal_type",t.complete_literal_audit_type===l.header.slice(("theorem "+l.name).length).trimEnd()&&t.full_literal_type===t.complete_literal_audit_type&&t.audit_header===l.header.trimEnd());
check(k+"_metadata_telescope",t.public_telescope===x.telescope&&eq(t.argument_names,args(x.telescope))&&t.additional_public_premises===0);
check(k+"_metadata_sources",fpEq(t.source_binding,H.fingerprint(files[paths[0]]))&&fpEq(t.audit_binding,H.fingerprint(files[paths[1]])));}
}

function status(files,H,remote,check){
const json=p=>JSON.parse(files[p]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),fpEq=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
const dep=json("CURRENT_DEPENDENCY_BINDINGS.json"),pReview=json("reference/ParentReview/SOURCE_REVIEW.json"),native=json("reference/ParentChecked/LEAN_VERIFICATION.json"),scope=json("SOURCE_SCOPE.json"),types=json("PUBLIC_TYPES.json"),author=json("AUTHOR_DATA_REPORT.json"),manifest=json("MANIFEST.json");
check("prior_review_candidate",pReview.candidate===dep.parent.source_commit&&pReview.readback===dep.parent.source_readback&&pReview.status==="PASS_INDEPENDENT_SOURCE_REVIEW_UNCOMPILED");
check("prior_review_interfaces",pReview.interfaces.generic_arguments===31&&pReview.interfaces.actual_arguments===50&&pReview.interfaces.outer_guards===12&&pReview.interfaces.retained_later_guards===5&&pReview.interfaces.additional_actual_caller_premises===0);
check("checked_parent_status",native.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT");
check("checked_parent_six_stages",native.stages.length===6&&native.stages.every(x=>x.returncode===0&&!x.timed_out)&&native.native_processes_started===6);
check("checked_parent_exact_stage_sequence",eq(native.stages.map(x=>x.stage),["compile","official_replay","literal_audit","compile","official_replay","literal_audit"]));
check("checked_parent_exact_objects",eq(native.generated_objects,dep.parent.objects));
check("checked_parent_source_identity",native.source_commit===dep.parent.source_commit&&native.source_readback===dep.parent.source_readback);
check("checked_parent_charges_retained",native.stages.every((x,i)=>String(x.seconds)===dep.parent.stage_charges[i].seconds));
const failed=json("reference/PhaseBPartialFailure/LEAN_VERIFICATION.json");
check("phase_b_exact_saved_failure_report",fpEq(H.fingerprint(files["reference/PhaseBPartialFailure/LEAN_VERIFICATION.json"]),dep.phase_b.native_report));
check("phase_b_frozen_three_stage_status",failed.stages.length===3&&failed.stages[0].returncode===0&&failed.stages[1].returncode===0&&failed.stages[2].returncode===-9&&failed.stages[2].timed_out===true);
check("phase_b_publication_time_not_accepted",dep.phase_b.native_acceptance===false&&scope.phase_b_audit_status==="COMPILE_AND_REPLAY_PASS_LITERAL_AUDIT_TIMEOUT_NOT_ACCEPTED");
check("phase_b_exact_source",fpEq(H.fingerprint(files["reference/PhaseB/EightSeventeenExitPorts.lean"]),dep.phase_b.source));
check("phase_b_exact_frozen_failed_audit",fpEq(H.fingerprint(files["reference/PhaseB/EightSeventeenExitPortsAudit.lean"]),dep.phase_b.audit));
check("phase_b_proposal_not_used",dep.phase_b.audit_only_proposal.proposal_body_used===false&&dep.phase_b.audit_only_proposal.native_acceptance_inferred===false);
check("source_only_status",scope.status==="SOURCE_ONLY_UNCOMPILED"&&types.status==="SOURCE_ONLY_UNCOMPILED");
check("no_added_original_premise",scope.additional_public_premises===0&&types.no_original_caller_premise_added===true);
check("original_boundary_unchanged",scope.upstream_original_17_14_five_edited===false&&scope.full_original196_endpoint_compiled===false);
check("no_admission_new_object",scope.native_acceptance===false&&scope.control_approval===false&&scope.new_object===null&&scope.canonical_pool_admission===false&&types.new_object===null);
check("no_author_native_reruns",scope.native_runs===0&&scope.parent_stages_rerun===0&&scope.historical_checker_runs===0&&scope.finite_enumeration_runs===0);
check("no_provider_original_calls",scope.original_provider_calls===0&&scope.decoder_calls===0&&scope.verifier_calls===0);
check("no_unproved_closure_realizability",scope.global_branch_closure===false&&scope.realizability_claim===false&&scope.P196==="UNDECIDED");
check("full_histories_retained",scope.current_column_history_seconds==="1102.1589683719926"&&scope.separate_root_phase_b_component_seconds==="184.989905597"&&scope.history_reset===false);
check("saved_author144_not_rerun",author.checks.length===144&&author.passed===144&&author.failed===0&&author.native_runs===0&&author.historical_suites_rerun===0);
check("complete_manifest",manifest.total_files===38&&manifest.author_checks===144&&manifest.author_failures===0&&manifest.native_runs===0);
}

function lateSupplier(files,H,remote,check){
const main="fd92d6574acda6ddb6fd339ce1f8c8ea11e83097",side="4efec38107817d4caad1e0f45cfc0c8e90c595da",root="research/checkpoints/f86-phase-b-exit-audit-continuation-checked177";
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),j=k=>JSON.parse(files[k].text),n=j("LEAN_VERIFICATION.json"),a=j("ROOT_ACTUAL_REVIEW.json"),e=j("OBJECT_ENCODING.json"),s=j("SOURCE_READBACK.json");
check("late_supplier_main_raw",remote.main_raw.sha===main&&remote.main_raw.tree.sha==="bc06d210519f672dcc46acf9ea9f670c0ee80b8f"&&remote.main_raw.parents.length===1&&remote.main_raw.parents[0].sha==="548597ad12723d4c19842f2be4ded5db308f6531");
check("late_supplier_exact_40_additions",remote.main_delta.files.length===40&&remote.main_delta.files.every(x=>x.status==="added"&&x.filename.startsWith(root+"/")));
check("late_supplier_side_raw",remote.side_raw.sha===side&&remote.side_raw.parents.length===1&&remote.side_raw.parents[0].sha===main);
for(const[k,v]of Object.entries(files)){const delta=k==="SOURCE_READBACK.json"?remote.side_delta:remote.main_delta,row=delta.files.find(x=>x.filename===v.path);check("late_whole_binding:"+k,!!row&&row.status==="added"&&H.fingerprint(v.text).git_blob_sha1===row.sha,{binding:H.fingerprint(v.text)});}
check("late_supplier_same_source",n.source_commit==="02f3e333f11766a3a210bb6a4f2f98a521c0224f"&&a.compiled_source===n.source_commit&&remote.main_delta.files.find(x=>x.filename===root+"/source/EightSeventeenExitPorts.lean").sha==="a1e345b9d64a3a04a5debc0e6109de8915495e3e");
check("late_supplier_only_audit_corrected",n.audit_commit==="5f6617b0370f5f80c4b25cc1ae5c70f90842d74e"&&a.corrected_audit_source===n.audit_commit&&remote.main_delta.files.find(x=>x.filename===root+"/source/EightSeventeenExitPortsAudit.lean").sha==="344394c0075f04bfe1ef81acd4620ace3e628a8d");
check("late_supplier_original_failure_unchanged",n.failed_attempt_commit==="5272074785a530d9ba92bbfceacfd8c7382c8690"&&remote.main_delta.files.find(x=>x.filename===root+"/original_failure/LEAN_VERIFICATION.json").sha==="7762c99e70cce32324fa5a70d65760f782f2e1e7");
check("late_supplier_current_audit_pass",n.status==="PASS_SAVED_COMPILE_REPLAY_AND_CURRENT_LITERAL_AUDIT"&&n.stages.length===1&&n.stages[0].stage==="literal_audit"&&n.stages[0].returncode===0&&!n.stages[0].timed_out);
check("late_supplier_no_compile_replay_repeat",n.source_compile_processes_started===0&&n.official_replay_processes_started===0&&n.native_processes_started===1&&a.source_compiles_total===1&&a.official_replays_total===1);
check("late_supplier_same_object",eq(n.generated_objects.EightSeventeenExitPorts,a.same_object)&&eq(a.same_object,e.raw_object)&&a.same_object.bytes===2037368&&a.same_object.sha256==="d54b178cf5aefd428eae9ecbf6cf56c5ef5f78f8bd8d07b3610a3a2c97083d5d");
check("late_supplier_16_ordered_segments",e.segments.length===16&&e.whole_roundtrip_exact===true);
check("late_supplier_full_history",n.prior_consumed_seconds==="184.989905597"&&n.current_charge_seconds==="6.552067045"&&n.all_component_seconds==="191.541972642"&&a.all_component_seconds===n.all_component_seconds&&s.all_component_seconds===n.all_component_seconds);
check("late_supplier_full_readback",s.candidate.commit===main&&s.candidate.tree===remote.main_raw.tree.sha&&s.files.length===40&&s.object_whole_roundtrip_exact===true);
check("late_supplier_axiom_report",n.stages[0].query_reports.length===1&&n.stages[0].query_reports[0].name==="P196.Research.EightSeventeenExitPortsAudit.literal_same_eight_seventeen_non_nine_exit_ports"&&eq(n.stages[0].query_reports[0].axioms,["Classical.choice","Quot.sound","propext"]));
check("late_supplier_complete_literal_log",files["01_literal_audit_continuation.log"].text.trim()==="'P196.Research.EightSeventeenExitPortsAudit.literal_same_eight_seventeen_non_nine_exit_ports' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]");
check("late_supplier_conditional_scope",a.public_arity===19&&a.canonical_pool_admission===false&&a.full_original196_endpoint_compiled===false&&a.P196==="UNDECIDED"&&a.old_timeout_cause==="UNESTABLISHED");
}

function reviewPhaseBAttachment176(files,H,remote,lateFiles,lateRemote){const checks=[],check=(id,pass,detail={})=>checks.push({id,pass:!!pass,...detail});const helper={strip,splitTop,args};custody(files,H,remote,check);interfaces(files,H,remote,check,decls,helper);status(files,H,remote,check);lateSupplier(lateFiles,H,lateRemote,check);return {schema:1,status:checks.every(x=>x.pass)?'PASS_INDEPENDENT_SOURCE_ATTACHMENT_REVIEW':'FAIL_INDEPENDENT_SOURCE_ATTACHMENT_REVIEW',checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,author144_rerun:false,native_runs:0,provider_original_calls:0};}
