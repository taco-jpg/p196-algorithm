function checkFourTuple(C,H,U){
const checks=[],add=(name,ok,evidence)=>checks.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})}),eq=U.same;
const F={...C.files,...(C.successor_files||{})},id=C.identity,M=JSON.parse(F["AUTHOR_INPUTS_MANIFEST.json"]),it=M.parts.map(p=>F[p.path]).join(""),I=JSON.parse(it);
const S=F["sources/FourElevenEvenThirdIncomingProfile.lean.txt"],A=F["sources/ImportedAudit.lean.txt"],old=I.source_before,delta=JSON.parse(F["REPAIR_DELTA.json"]),before=U.declarations(old),after=U.declarations(S),pub=after.filter(x=>!x.private),module=I.public_api.module,ep=module+"."+I.public_api.endpoint;
const recs={before_source:I.source_before_read,before_audit:I.audit_before_read,current_source:I.current_source_read,current_audit:I.current_audit_read,prior_genuine:I.prior_genuine,...I.evidence};
for(const x of C.reads){const t=C.files[x.path],p=H(t),b=x.binding;add("complete_base_text:"+x.path,b.commit===id.docs&&b.path===id.prefix+"/"+x.path&&b.entry.sha===p.git_blob&&b.entry.size===p.bytes);}
for(const x of C.final_reads){const b=x.binding,name=b.path.slice(id.prefix.length+1),p=H(C.files[name]);add("complete_author_recovery_text:"+name,b.commit===id.final&&b.entry.sha===p.git_blob&&b.entry.size===p.bytes);}
for(const x of C.origin_bindings){const rec=recs[x.name],p=H(rec.content),b=x.binding;add("actual_inherited_origin:"+x.name,rec.commit===b.commit&&rec.path===b.path&&p.git_blob===b.entry.sha&&p.bytes===b.entry.size&&rec.sha256===p.sha256);}
add("complete_source_identity",S===I.source_after&&H(S).bytes===21441&&H(S).sha256==="3f1f4ce028a38c8edca061888691f8e923085355675b5a494cb39e01ae772964");
add("complete_old_source_identity",old===I.source_before_read.content&&H(old).bytes===21431&&H(old).sha256==="7a2b3e4b881f16d7a720a56841a420c19ff66dd6dbd576c21dfcaac9026d00ab");
add("audit_unchanged",A===I.audit_before&&A===I.audit_after&&H(A).git_blob==="c3ec913f781262975aee59c6d45ff577f34aa550"&&H(A).bytes===3465);
add("17_declaration_names",before.length===17&&after.length===17&&eq(before.map(x=>x.name),after.map(x=>x.name)));
for(const d of after){const b=before.find(x=>x.name===d.name);add("declaration_type_exact:"+d.name,d.raw_type===b.raw_type);if(d.name!=="growing_four_even_third")add("other_complete_declaration_exact:"+d.name,d.text===b.text);}

add("exact_two_private_terms",delta.exact_replacements.length===2&&eq(delta.exact_replacements.map(x=>x.line),[207,212])&&delta.changed_declaration==="growing_four_even_third");
let forward=old,back=S;
for(const [i,p]of delta.exact_replacements.entries()){add("unique_exact_before_"+i,forward.split(p.before).length===2);forward=forward.replace(p.before,p.after);add("expected_term_repair_"+i,p.after===p.before.replace("⟨rfl,rfl,","⟨rfl,by omega,"));add("same_reported_source_line_"+i,S.split("\n")[p.line-1].trim()===p.after);}
for(const p of [...delta.exact_replacements].reverse()){add("unique_exact_after_"+p.line,back.split(p.after).length===2);back=back.replace(p.after,p.before);}
add("complete_forward_inverse",forward===S&&back===old);add("exact_plus10",H(S).bytes-H(old).bytes===10);add("line_count_unchanged",S.split("\n").length===old.split("\n").length);
const currentPrivate=after.find(x=>x.name==="growing_four_even_third"),oldPrivate=before.find(x=>x.name==="growing_four_even_third");
add("whole_private_frame",delta.before_whole.trimEnd()===oldPrivate.text&&delta.after_whole.trimEnd()===currentPrivate.text&&old.includes(delta.before_whole)&&S.includes(delta.after_whole));
add("full_public_declaration_unchanged",pub.length===1&&pub[0].text===before.filter(x=>!x.private)[0].text);
const full=U.fullAudit(S,A,module,U.declarations)[0],args=["k","W","b","c","d","hk","hcanon","hW","hbb","hcb","h0","h1","h2"];
add("full_literal_audit",full.raw_public_type===full.raw_audit_type&&full.raw_public_type===I.public_api.raw);
add("raw2911_trim2905",H(full.raw_public_type).bytes===2911&&H(full.raw_public_type.trim()).bytes===2905);
add("complete13_callers",eq(full.arguments,args)&&eq(I.public_api.arguments,args));
add("exact_audit_application",full.application.replace(/\s+/g," ")===ep+" "+args.join(" "));
add("Foundation_only_import",eq([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
add("exact_audit_import",eq([...A.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[module]));
for(const [role,text]of[["source",S],["audit",A]]){add(role+"_scope",text.includes("open DecimalDigits FoldedDecimal Lychrel196"));add(role+"_strict",text.includes("set_option autoImplicit false")&&text.includes("set_option Elab.async false"));add(role+"_axioms_exact_scope",eq([...text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),[role==="source"?I.public_api.endpoint:ep])&&(role!=="source"||(text.includes("namespace "+module+"\n")&&text.trimEnd().endsWith("end "+module))));}
add("options_unchanged",eq(S.match(/^set_option .*$/gm),old.match(/^set_option .*$/gm)));

for(const [name,frame]of Object.entries({
quotient_hypothesis:"(_hlow : l = (x+u)/10) (_hback : v = (x+t)/10)",
binary_split:"have hvCases : v = 0 ∨ v = 1 := by omega",
zero_branch:"rcases hvCases with hv0 | hv1\n      · subst v\n        have hx0 : x = 0 := by omega",
one_branch:"· subst v\n        have hx9 : x = 9 := by omega",
one_tail:"have ht1 : t = 1 := by omega",
nonnegative_zero_tail:"(_hv : v ≤ 1) (_ht : t ≤ 1)",
unchanged_upper_branch:"exact Or.inr ⟨rfl,rfl,hx,hlv⟩"
}))add("local_proof_context:"+name,currentPrivate.text.includes(frame),frame);
const oldGenuine=JSON.parse(I.prior_genuine.content),diagnostic=JSON.parse(I.evidence["DIAGNOSTIC_DELTA.json"].content),result=JSON.parse(I.evidence["TRANSCRIPT_RESULT.json"].content),latches=JSON.parse(I.evidence["LATCHES.json"].content),terminalPin=JSON.parse(I.evidence["TERMINAL_PIN.json"].content);
add("prior_genuine_exact_old_source",oldGenuine.source.sha256===H(old).sha256&&oldGenuine.source.bytes===21431&&oldGenuine.audit.sha256===H(A).sha256);
add("prior_full_types_reused",oldGenuine.raw_public_types[ep]===full.raw_public_type&&oldGenuine.raw_expanded_types[ep]===full.raw_audit_type&&oldGenuine.explicit_argument_counts[ep]===13);
add("prior_static_not_native_acceptance",oldGenuine.checks_passed===230&&oldGenuine.native_acceptance===false);

add("saved_diagnostic_source_and_lines",diagnostic.source_pin.sha256===H(old).sha256&&diagnostic.source_pin.bytes===21431&&eq(diagnostic.failed_lines,[207,212]));
add("saved_exact_quotient_goals",diagnostic.diagnostic_excerpt.includes("(x + t) / 10 = 0 : Prop")&&diagnostic.diagnostic_excerpt.includes("(x + t) / 10 = 1 : Prop"));
add("saved_failed_compile_only",result.status==="TRANSCRIPT_VALID_NO_ACCEPTED_MODULE"&&result.accepted_module_count===0&&result.stages.length===1&&result.stages[0].name==="01-compile"&&result.stages[0].returncode===1);
add("saved_source_and_no_object",result.stages[0].source_hashes_before[module]===H(old).sha256&&result.stages[0].source_hashes_after[module]===H(old).sha256&&result.stages[0].object_hashes_after[module]===null);
add("saved_terminal_binding",result.terminal_log_bytes===terminalPin.bytes&&result.terminal_log_sha256===terminalPin.sha256);
add("closed_original_latches",latches.terminal.state==="CLOSED"&&latches.terminal.count===1&&latches.parser.state==="CLOSED"&&latches.parser.count===1);
add("no_overflow_causality_claim",diagnostic.stack_overflow_reported===false&&diagnostic.prior_overflow_cause.includes("Not established"));
add("retirement_exact_failed_head",C.metadata.retirement.sha===id.retirement&&eq(C.metadata.retirement.parents.map(x=>x.sha),[result.identity.head]));

for(const p of M.parts)add("current_complete_input_part:"+p.path,eq(H(F[p.path]),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
add("current_complete_input",eq(H(it),M.complete));
for(const [role,parent]of[["pair",id.retirement],["docs",id.pair],["final",id.docs],["current_final",id.final]])add("actual_sole_parent:"+role,C.metadata[role].parents.length===1&&C.metadata[role].parents[0].sha===parent);
add("source_pair_only_two_additions",C.deltas.pair.length===2&&C.deltas.pair.every(x=>x.status==="added"&&x.path.startsWith(id.prefix+"/sources/")));
add("author_docs_only20_additions",C.deltas.docs.length===20&&C.deltas.docs.every(x=>x.status==="added"&&x.path.startsWith(id.prefix+"/")&&!x.path.includes("/sources/")));
add("qualified_author_recovery_two_additions",C.deltas.final.length===2&&C.deltas.final.every(x=>x.status==="added")&&eq(C.deltas.final.map(x=>x.path.slice(id.prefix.length+1)).sort(),["PUBLICATION_READBACK.json","PUBLICATION_RECOVERY.json"]));
const recovery=JSON.parse(F["PUBLICATION_RECOVERY.json"]);
add("unknown_prior_receipt_outcome_preserved",recovery.previous_final_plan.outcome==="UNKNOWN"&&recovery.previous_final_plan.returned_sha===null&&recovery.previous_final_plan.external_operation_may_have_completed===true&&recovery.previous_final_plan.unchanged_request_retried===false);
for(const x of C.successor_reads){const p=H(C.successor_files[x.name]),b=x.binding;add("current_runner_successor_text:"+x.name,b.commit===id.current_author_final&&b.path===id.prefix+"/"+x.name&&b.entry.sha===p.git_blob&&b.entry.size===p.bytes);}
const q=JSON.parse(F["RUNNER_CORRECTION.json"]),edit=q.exact_edit;
add("runner_exact2byte_factory_fix",C.files["reproduce.mjs"].replace(edit.from,edit.to)===F["reproduce.mjs"]&&F["reproduce.mjs"].replace(edit.to,edit.from)===C.files["reproduce.mjs"]&&H(F["reproduce.mjs"]).bytes-H(C.files["reproduce.mjs"]).bytes===2);
add("runner_four_documentary_paths",C.deltas.runner.length===4&&C.deltas.runner.every(x=>x.path.startsWith(id.prefix+"/")&&!x.path.includes("/sources/"))&&C.deltas.runner.filter(x=>x.status==="modified").length===2&&C.deltas.runner.filter(x=>x.status==="added").length===2);
for(const p of q.unchanged_files)add("runner_preserves:"+p.path,eq(H(F[p.path]),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));

const run=Function(F["run_returned_runner.js"]+";return runReturnedRunner;")(),returned=run(F["reproduce.mjs"],F),author=JSON.parse(returned.output[0]);
add("complete_corrected_author_runner",author.status==="PASS_STATIC_NARROW_SOURCE_DELTA"&&author.passed===125&&author.failed===0&&eq(returned,C.author_reproduction.returned));
add("no_native_or_original_operation",Object.values(C.operations).every(x=>x===0)&&Object.values(I.operations).every(x=>x===0)&&author.native_executed===false&&author.original_parser_executed===false);
add("no_placeholder_or_unapproved_axiom_source",!/(^|\W)(sorry|admit|axiom|native_decide)(\W|$)/.test(S.replace(/^#print axioms .*$/gm,"")));
return{schema:"p196-narrow-independent-source-delta-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,failures:checks.filter(x=>!x.pass),api:{module,endpoint:ep,raw_type:full.raw_public_type,raw_audit_type:full.raw_audit_type,arguments:args,source_pin:H(S),audit_pin:H(A)},author_checks:{passed:author.passed,failed:author.failed,counted_as_independent:false},historical_genuine:{origin:I.prior_genuine.commit,path:I.prior_genuine.path,pin:H(I.prior_genuine.content),checks:230,reexecuted:false,native_acceptance:false},native_failure:{retirement:id.retirement,identity:result.identity,status:result.status,accepted:0,parser_passed:result.checks_passed,parser_rerun:false,diagnostic_pin:H(I.evidence["DIAGNOSTIC_DELTA.json"].content)}};
}
