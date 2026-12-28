function runExtraction(I) {
"use strict";
const {H,U}=new Function(I.utility+"return {H,U};")();
const checks=[];function ck(name,ok,evidence){checks.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
const B=I.bodies,S=B.source.raw,A=B.audit.raw,D=B.donor.raw,F=B.foundation.raw;
for(const [name,b] of Object.entries(B)){
 const got=H.textPin(b.raw);
 ck("authenticated."+name,got.bytes===b.pin.bytes&&got.sha256===b.pin.sha256&&got.git_blob===b.pin.git_blob,got);
}
const M=JSON.parse(B.metadata.raw),Inv=JSON.parse(B.inverse.raw),P=JSON.parse(B.original_peer.raw),Au=JSON.parse(B.original_author.raw);
const name=I.target,module=I.module,fqn=module+"."+name;
const allNames=Array.from(D.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_']*)\b/gm),m=>m[1]);
const selected=Array.from(S.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_']*)\b/gm),m=>m[1]);
ck("source.only_Foundation_import",same(Array.from(S.matchAll(/^import (.+)$/gm),m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
ck("source.namespace",S.includes("\nnamespace "+module+"\n")&&S.endsWith("end "+module+"\n"));
ck("source.open_scope",S.includes("\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"));
ck("source.options",S.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 4000000\n"));
ck("source.public_count",Array.from(S.matchAll(/^theorem /gm)).length===1);
ck("source.private_count",Array.from(S.matchAll(/^private (?:theorem|def) /gm)).length===11);
ck("source.declarations",same(selected,I.closure),selected);
const graph={};for(const n of allNames){const body=U.decl(D,n);graph[n]=allNames.filter(k=>k!==n&&new RegExp("\\b"+U.esc(k)+"\\b").test(body));}
const needed=new Set();function visit(n){if(needed.has(n))return;needed.add(n);for(const k of graph[n])visit(k);}visit(name);
ck("closure.reachable_exact",same(allNames.filter(n=>needed.has(n)),I.closure));
const retained=[];
for(const n of selected){
 const old=U.decl(D,n),cur=U.decl(S,n),expected=n===name?old.replace(/^private theorem /,"theorem "):old;
 ck("literal."+n,cur===expected,{donor:H.textPin(old),selected:H.textPin(cur)});
 ck("closure."+n,same(graph[n],M.closure.find(x=>x.name===n).dependencies),graph[n]);
 ck("metadata."+n,M.closure.find(x=>x.name===n).selected.git_blob===H.textPin(cur).git_blob);
 if(n!==name)ck("visibility."+n,cur.startsWith("private "));
 retained.push({name:n,dependencies:graph[n],original:H.textPin(old),selected:H.textPin(cur)});
}
const old=U.decl(D,name),cur=U.decl(S,name),sig=U.signature(S,name),oldsig=U.signature(D,name);
ck("visibility.only_eight_bytes",H.textPin(old).bytes-H.textPin(cur).bytes===8&&("private "+cur)===old);
ck("public.complete_type_literal",sig.source_type===oldsig.source_type);
ck("public.arity20",sig.names.length===20);
ck("public.ordered_arguments",same(sig.names,I.arguments),sig.names);
for(let i=0;i<I.arguments.length;i++)ck("public.argument."+i,sig.names[i]===I.arguments[i]);
ck("public.returnFalse",sig.returnType==="False");
ck("metadata.signature",M.complete_type===sig.source_type&&M.public_arity===20&&same(M.arguments,sig.names));
ck("metadata.pins",M.source.git_blob===B.source.pin.git_blob&&M.audit.git_blob===B.audit.pin.git_blob);
ck("metadata.status",M.status==="SOURCE_ONLY_UNCOMPILED");
ck("metadata.null_native",Object.values(M.native).every(x=>x===null));
ck("inverse.exact_original",Inv.original_public_declaration===old&&Inv.selected_public_declaration===cur);
ck("inverse.visibility_only",same(Inv.changes,[{declaration:name,find:"private theorem ",replace:"theorem ",count:1}]));
ck("inverse.restores",Inv.public_restores_exactly===true&&same(Inv.helpers_literal,I.closure.filter(n=>n!==name)));
ck("maps.global_RQ",sig.groups.includes("(hRQ : ∀ k, k<N → nextColumns r N k=q k)"));
ck("maps.global_QS",sig.groups.includes("(hQS : ∀ k, k<N → nextColumns q N k=s k)"));
ck("ports.current_Q_back_free",!sig.binderText.includes("backCarry q N j")&&sig.binderText.includes("backCarry q N (j-1)=1"));
ck("ports.room_unchanged",sig.groups.includes("(hj0 : 0<j)")&&sig.groups.includes("(hj : j<N)"));
ck("ports.widths_unchanged",sig.groups.includes("(hr : Admissible N r)")&&sig.groups.includes("(hq : Admissible N q)")&&sig.groups.includes("(hs : Admissible (N+1) s)"));
const example=U.signature(A,"","example");
ck("audit.one_complete_example",Array.from(A.matchAll(/^example\b/gm)).length===1);
ck("audit.complete_type",example.source_type===sig.source_type);
ck("audit.arguments20",same(example.names,I.arguments));
ck("audit.import",A.startsWith("import "+module+"\n"));
ck("audit.open_scope",A.includes("\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"));
ck("audit.application",A.includes("\n  exact "+fqn+" "+I.arguments.join(" ")+"\n"));
ck("audit.only_complete_body",A.slice(example.end).trim()===":= by\n  exact "+fqn+" "+I.arguments.join(" ")+"\n\n#print axioms "+fqn);
ck("source.axioms_query",Array.from(S.matchAll(/^#print axioms (.+)$/gm),m=>m[1]).join()===fqn);
ck("audit.axioms_query",Array.from(A.matchAll(/^#print axioms (.+)$/gm),m=>m[1]).join()===fqn);
ck("no_new_admission_tokens",!/\b(?:sorry|admit)\b|^\s*axiom\s/m.test(S+"\n"+A));
ck("old_author.exact_source",Au.selected.source.computed_git_blob===B.donor.pin.git_blob);
ck("old_author120",Au.comparison_count===120&&Au.source_comparison_invocations===1);
ck("old_author.target_body",Au.new_profile_helper.name===name&&Au.new_profile_helper.body===old.trimEnd());
ck("old_author.target_type",same(Au.new_profile_helper.ordered_arguments,I.arguments)&&Au.new_profile_helper.arity===20);
ck("old_peer.exact_source",P.selected.source.git_blob===B.donor.pin.git_blob);
ck("old_peer168",P.comparisons.first_pass===168&&P.comparisons.invocations===1&&P.comparisons.author120_replayed===false);
ck("old_peer20_header",P.private20_header===sig.binderText.trim());
const body=cur.slice(cur.indexOf(":=")+2).trim();
ck("old_peer20_body",P.private20_body===body);
for(const n of ["reflected_r_q_bound","nine_predecessor_s_bound"]){
 const r=P.manual_helpers.find(x=>x.name===n),raw=U.decl(D,n).trimEnd();
 ck("old_peer.helper."+n,!!r&&r.status==="PASS_MANUAL_IMPLICATION"&&r.record.computed_git_blob===H.textPin(raw).git_blob);
}
const scopes=[],apis=[];
for(const line of F.split("\n")){
 let m=/^namespace ([A-Za-z0-9_.]+)/.exec(line);if(m){scopes.push(m[1]);continue;}
 if(/^end(?:\s+[A-Za-z0-9_.]+)?\s*$/.test(line)){scopes.pop();continue;}
 m=/^(?:@\[[^\]]*\]\s*)?(?:private )?(def|theorem|abbrev) ([A-Za-z0-9_']+)\b/.exec(line);
 if(m)apis.push({name:m[2],kind:m[1],namespace:scopes.join("."),line});
}
for(const [n,ns] of Object.entries(I.foundation_apis)){
 const row=apis.find(x=>x.name===n&&x.namespace===ns);
 ck("Foundation.available."+n,!!row,row);
 ck("Foundation.opened."+n,S.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization")&&["DecimalDigits","FoldedDecimal","DecimalZeroGap"].includes(ns));
}
ck("Foundation.Std_import",/^import Std$/m.test(F));
ck("Foundation.exact_identity",B.foundation.pin.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
const BR=JSON.parse(B.build_receipt.raw),BO=JSON.parse(B.build_output.raw);
ck("build.saved_before_execution",BR.saved_and_whole_read_before_execution===true&&BR.executions===1);
ck("build.no_old_execution",BR.old_math_or_checker_execution===false&&BR.native===false);
ck("halt.superseded9cc",JSON.parse(B.superseded9cc_halt.raw).status==="SUPERSEDED_LOCAL_INTERFACE_DRAFT_NO_COMPLETED_PEER");
const findings=[
 "The new module imports only the exact accepted Foundation source; no original heavy parent module is required by the copied closure.",
 "Eleven private declarations retain their complete original bytes, including ScalarColumn result-type dependencies.",
 "The target declaration differs only by removing its eight-byte private visibility prefix; its complete proof is unchanged.",
 "All twenty public arguments, widths N/N/N+1, and strict 0<j<N room are preserved.",
 "Both row maps retain their original whole in-range callbacks; no pointwise weakening or replacement row is introduced.",
 "The current reflected Q carry remains unconstrained in the public premises.",
 "The new expanded imported example applies all twenty arguments, and both source and audit include the fully qualified axiom query.",
 "Original author120 and independent168 records bind the exact copied private20 header and body; neither old checker nor old arithmetic was rerun.",
 "The original peer assessments for the two scalar bounds bind their exact donor bytes with their original terminal-LF convention.",
 "The extraction introduces no new arithmetic, ray induction, actual196 assertion, actual24 edit, or native invocation.",
 "The superseded9cc draft has no completed independent checker execution; its halt record remains in this reproduction.",
 "The read-only Admissible parser expectation failure is retained and resolved by declaration-kind-aware scope inspection.",
 "The source is SOURCE_ONLY_UNCOMPILED; all new native object, admission, execution, and controller fields remain null.",
 "Supplemental3b66 review pointers are preserved as separately reported evidence; this extraction relies on the whole-read original120/168 records."
];
return {schema:"p196-literal-public-extraction-author-report-v1",status:"PASS_SOURCE_EXTRACTION",source_status:"SOURCE_ONLY_UNCOMPILED",module,endpoint:name,public_arity:20,arguments:sig.names,complete_type:sig.source_type,checks:checks.length,findings:findings.length,details:checks,observations:findings,retained_declarations:retained,source:B.source.pin,audit:B.audit.pin,original_author:B.original_author.pin,original_peer:B.original_peer.pin,history:I.history,supplemental_reported:I.supplemental,old_mathematics_replayed:false,native:{execution:null,object:null,admission:null,controller:null}};
}
