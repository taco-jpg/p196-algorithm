function checkTupleRepair(I,H,L){
const checks=[],ck=(name,pass,evidence=null)=>checks.push({name,pass:!!pass,evidence}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.git_blob===p.git_blob&&h.sha256===p.sha256;};
const before=I.source_before,after=I.source_after,audit=I.audit_after,bd=L.declarationList(before),ad=L.declarationList(after);
const module=I.public_api.module,fqn=module+"."+I.public_api.endpoint,changed="growing_four_even_third";
ck("before21431_pin",pin(before,I.before_pin)&&I.before_pin.bytes===21431);
ck("after21441_pin",pin(after,I.after_pin)&&I.after_pin.bytes===21441);
ck("audit3465_pin",pin(audit,I.audit_pin)&&I.audit_pin.bytes===3465);
ck("source_delta10",H(after).bytes-H(before).bytes===10);
ck("exact17_headers",bd.length===17&&ad.length===17);
for(let i=0;i<bd.length;i++){
 ck("same_declaration_order."+bd[i].name,bd[i].name===ad[i].name);
 ck("same_raw_type."+bd[i].name,bd[i].raw_type===ad[i].raw_type);
 if(bd[i].name!==changed)ck("same_whole_declaration."+bd[i].name,bd[i].whole===ad[i].whole);
}
const old=bd.find(x=>x.name===changed),now=ad.find(x=>x.name===changed);
ck("single_private_body_change",bd.filter((x,i)=>x.whole!==ad[i].whole).length===1&&old.private&&now.private);
ck("changed_private_frame_exact",old.whole===I.delta.before_whole&&now.whole===I.delta.after_whole&&old.body===I.delta.before_body&&now.body===I.delta.after_body);
let forward=before;for(const r of I.delta.exact_replacements){ck("unique_before_line"+r.line,forward.split(r.before).length===2);forward=forward.replace(r.before,r.after);}
ck("whole_forward",forward===after);
let inverse=after;for(const r of [...I.delta.exact_replacements].reverse()){ck("unique_after_line"+r.line,inverse.split(r.after).length===2);inverse=inverse.replace(r.after,r.before);}
ck("whole_inverse",inverse===before);
ck("exact_two_replacements",I.delta.exact_replacements.length===2);
ck("line207_exact",after.split("\n")[206].trim()===I.delta.exact_replacements[0].after);
ck("line212_exact",after.split("\n")[211].trim()===I.delta.exact_replacements[1].after);
ck("first_branch_arithmetic_proof",now.body.includes("Or.inl ⟨rfl,by omega,hx0,hl0⟩"));
ck("second_branch_arithmetic_proof",now.body.includes("Or.inr ⟨rfl,by omega,hx9,hl1,ht1⟩"));
ck("surviving_v_cases_retained",now.body.includes("rcases hvCases with hv0 | hv1")&&now.body.includes("subst v"));
ck("first_branch_numeric_facts_retained",now.body.includes("have hx0 : x = 0 := by omega")&&now.body.includes("have hl0 : l = 0 := by omega"));
ck("second_branch_numeric_facts_retained",now.body.includes("have hx9 : x = 9 := by omega")&&now.body.includes("have ht1 : t = 1 := by omega"));
ck("same_low_and_backward_quotients",old.raw_type.includes("_hlow : l = (x+u)/10")&&old.raw_type.includes("_hback : v = (x+t)/10")&&old.raw_type===now.raw_type);
const pub=ad.filter(x=>!x.private),oldPub=bd.filter(x=>!x.private),examples=L.auditList(audit);
ck("single_public_theorem",pub.length===1&&pub[0].name===I.public_api.endpoint);
ck("public_proof_unchanged",pub[0].body===oldPub[0].body);
ck("full_public_type_unchanged",pub[0].raw_type===I.public_api.raw&&pub[0].raw_type===oldPub[0].raw_type);
ck("raw2911_trim2905",H(pub[0].raw_type).bytes===2911&&H(pub[0].raw_type.trim()).bytes===2905);
ck("thirteen_full_arguments",eq(L.binderInfo(pub[0].raw_type).arguments,["k","W","b","c","d","hk","hcanon","hW","hbb","hcb","h0","h1","h2"]));
ck("audit_unchanged",I.audit_before===audit);
ck("literal_full_audit_type",examples.length===1&&examples[0].raw_type===pub[0].raw_type);
ck("literal_audit_application",L.normalize(examples[0].body)===L.normalize("by exact "+fqn+" "+I.public_api.arguments.join(" ")));
ck("same_imports",eq(before.match(/^import .*$/gm),after.match(/^import .*$/gm))&&eq(after.match(/^import .*$/gm),["import P196.Foundations.LychrelDigitSums"]));
ck("same_options",eq(before.match(/^set_option .*$/gm),after.match(/^set_option .*$/gm)));
ck("same_axiom_print",eq(before.match(/^#print axioms .*$/gm),after.match(/^#print axioms .*$/gm)));
ck("strict_standalone_audit",audit.includes("open DecimalDigits FoldedDecimal Lychrel196")&&audit.includes("set_option autoImplicit false")&&audit.includes("set_option Elab.async false"));
ck("no_new_placeholder",!/\b(sorry|admit|native_decide)\b|^axiom\b/m.test(after));
ck("pair_actual_parent",eq(I.pair_metadata.parents.map(x=>x.sha),[I.retirement_metadata.sha]));
ck("pair_actual_identity",I.source_origin.commit===I.pair_metadata.sha&&I.audit_origin.commit===I.pair_metadata.sha);
ck("pair_exact_two_additions",I.pair_delta.length===2&&I.pair_delta.every(x=>x.status==="added")&&eq(I.pair_delta.map(x=>x.path).sort(),[I.source_origin.path,I.audit_origin.path].sort()));
for(const [role,x,s]of[["before",I.source_before_read,before],["source",I.current_source_read,after],["audit",I.current_audit_read,audit]]){
 ck("full_read."+role,x.complete&&x.content===s&&pin(s,x));
 ck("path_bound."+role,x.binding.entry.sha===x.git_blob&&x.binding.entry.size===x.bytes);
}
for(const [path,x]of Object.entries(I.evidence))ck("saved_evidence."+path,x.complete&&pin(x.content,x)&&x.binding.entry.sha===x.git_blob&&x.binding.entry.size===x.bytes&&x.commit===I.retirement_metadata.sha);
const diag=JSON.parse(I.evidence["DIAGNOSTIC_DELTA.json"].content),result=JSON.parse(I.evidence["TRANSCRIPT_RESULT.json"].content),latch=JSON.parse(I.evidence["LATCHES.json"].content),terminal=JSON.parse(I.evidence["TERMINAL_PIN.json"].content);
ck("measured_source_exact",pin(before,diag.source_pin)&&diag.source_commit==="947d2544425875425be2e75d8d23eb31f0cfd5df");
ck("measured_two_error_locations",eq(diag.failed_lines,[207,212])&&diag.diagnostic_excerpt.includes(":207:50: error")&&diag.diagnostic_excerpt.includes(":212:50: error"));
ck("measured_two_quotient_goals",diag.diagnostic_excerpt.includes("(x + t) / 10 = 0")&&diag.diagnostic_excerpt.includes("(x + t) / 10 = 1"));
ck("measured_return_one_no_overflow",diag.compile_returncode===1&&diag.stack_overflow_reported===false&&diag.object_present===false);
ck("failed_sorryAx_preserved",diag.diagnostic_excerpt.includes("sorryAx")&&diag.failed_stage_unapproved_axiom.includes("no acceptance"));
ck("saved_result53_not_reparsed",result.checks_passed===53&&result.checks_failed===0&&result.status==="TRANSCRIPT_VALID_NO_ACCEPTED_MODULE");
ck("saved_no_acceptance",result.accepted.length===0&&result.accepted_module_count===0&&result.accepted_endpoint_count===0);
ck("saved_failed_only_selected_module",eq(result.partition.failed,[module])&&result.partition.unattempted.length===0);
ck("saved_before_and_after_source_hashes",result.stages.length===1&&result.stages[0].source_hashes_before[module]===I.before_pin.sha256&&result.stages[0].source_hashes_after[module]===I.before_pin.sha256);
ck("saved_no_object",result.stages[0].object_hashes_after[module]===null);
ck("retirement_actual_native_parent",eq(I.retirement_metadata.parents.map(x=>x.sha),[result.identity.head]));
ck("original_closed_once",latch.terminal.state==="CLOSED"&&latch.terminal.count===1&&eq(latch.terminal.pin,terminal));
ck("parser_closed_once",latch.parser.state==="CLOSED"&&latch.parser.count===1);
ck("artifact_payloads_unread",latch.artifacts.length===3&&latch.artifacts.every(x=>x.state==="UNREAD"&&x.requests===0));
ck("prior_review_complete_pin",pin(I.prior_genuine.content,I.prior_genuine));
const prior=JSON.parse(I.prior_genuine.content);
ck("prior_review21431_not_new_approval",prior.source.bytes===21431&&prior.source.sha256===I.before_pin.sha256&&prior.native_acceptance===false);
ck("source_status_pending",I.status==="SOURCE_ONLY_UNCOMPILED_NATIVE_PENDING");
for(const [key,value]of Object.entries(I.operations))ck("operations."+key,value===0);
return {schema:"incoming.four-even-tuple.author-checks.v1",status:checks.every(x=>x.pass)?"PASS_STATIC_NARROW_SOURCE_DELTA":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,native_executed:false,scalar_census_executed:false};
}
