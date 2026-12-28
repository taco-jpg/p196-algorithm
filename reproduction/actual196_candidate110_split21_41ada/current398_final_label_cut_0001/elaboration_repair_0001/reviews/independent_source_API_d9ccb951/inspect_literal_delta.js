return function inspectFinalCut5067LiteralDelta(input,H) {
"use strict";
const {oldRaw,newRaw,delta,request,oldSourcePin,oldPeer}=input,checks=[];
function eq(id,a,e){checks.push({id,status:JSON.stringify(a)===JSON.stringify(e)?"PASS":"FAIL",actual:a,expected:e});}
function sameText(id,a,e){eq(id,H.pinText(a),H.pinText(e));}
const op=delta.operations[0],anchor=op.anchor,insert=op.insert,count=(s,p)=>s.split(p).length-1;
eq("current-complete-identity",H.pinText(newRaw),request.source);
eq("previous-adopted-identity",oldSourcePin,request.previous_source);
eq("one-literal-operation",delta.operations.length,1);
eq("insertion-kind",op.kind,"insert_after_unique_exact_anchor");
eq("old-unique-anchor",count(oldRaw,anchor),1);
eq("current-unique-composite-anchor",count(newRaw,anchor+insert),1);
sameText("exact-forward-insertion",oldRaw.replace(anchor,anchor+insert),newRaw);
sameText("exact-inverse-deletion",newRaw.replace(anchor+insert,anchor),oldRaw);
const offset=oldRaw.indexOf(anchor)+anchor.length;
eq("offset-utf16",offset,op.offset_utf16);
eq("offset-utf8",H.utf8Bytes(oldRaw.slice(0,offset)).length,op.offset_utf8_bytes);
eq("insertion-old-line",oldRaw.slice(0,offset).split("\n").length,op.insertion_before_old_line);
eq("insertion-size",H.utf8Bytes(insert).length,135);
eq("reported-insertion-size",op.inserted_utf8_bytes,135);
eq("total-size-increase",request.source.bytes-request.previous_source.bytes,135);
eq("delta-old-pin",delta.old_source,request.previous_source);
eq("delta-current-pin",delta.new_source,request.source);
eq("exact-local-instance",insert,"  letI (w : Word) : Decidable (M.accepts w) :=\n    inferInstanceAs (Decidable\n      (M.final (M.run M.start w.pairs) w.center = true))\n");
eq("one-local-letI",count(insert,"letI "),1);
eq("no-global-instance",/\binstance\b/.test(insert),false);
eq("no-Classical",/\b[Cc]lassical\b/.test(insert),false);
eq("no-axiom-admission-or-finite-evaluation",/\b(axiom|sorry|admit|native_decide|decide)\b/.test(insert),false);
eq("exact-Bool-equality-target",count(insert,"(M.final (M.run M.start w.pairs) w.center = true)"),1);
eq("explicit-Word-index",count(insert,"(w : Word)"),1);
eq("acceptance-goal",count(insert,"Decidable (M.accepts w)"),1);
const directives=s=>s.split("\n").filter(x=>/^(import |namespace |open |set_option |#print axioms |end )/.test(x));
eq("unchanged-imports-namespace-options-audits",directives(newRaw),directives(oldRaw));
const declarations=s=>Array.from(s.matchAll(/^(theorem|def) ([A-Za-z0-9_]+)/gm),m=>[m[1],m[2]]);
eq("unchanged-public-declarations",declarations(newRaw),declarations(oldRaw));
eq("two-public-theorems",declarations(newRaw).filter(x=>x[0]==="theorem").length,2);
eq("one-public-definition",declarations(newRaw).filter(x=>x[0]==="def").length,1);
function statement(s,n){const p=s.indexOf("theorem "+n+" ");if(p<0)throw Error(n);return s.slice(p,s.indexOf(" := by",p));}
for(const e of request.endpoints){const n=e.name.slice(e.name.lastIndexOf(".")+1);sameText(n+".old-statement",statement(oldRaw,n),e.exact_statement);sameText(n+".new-statement",statement(newRaw,n),e.exact_statement);sameText(n+".adopted-statement",oldPeer.statement_api.endpoints.find(x=>x.name===e.name).exact_statement,e.exact_statement);}
sameText("unchanged-prefix",newRaw.slice(0,offset),oldRaw.slice(0,offset));
sameText("unchanged-entire-suffix",newRaw.slice(offset+insert.length),oldRaw.slice(offset));
eq("instance-before-all-conditionals",offset<newRaw.indexOf("  let propagate :")&&newRaw.indexOf("  let propagate :")<newRaw.indexOf("    if hb0"),true);
for(let i=0;i<5;i++){const before=47+2*i,after=50+2*i,text="if hb"+i+" : M.accepts (incomingWord "+i+") then";eq("reported-error-site."+i+".old-line",oldRaw.split("\n")[before-1].trim(),text);eq("reported-error-site."+i+".new-line",newRaw.split("\n")[after-1].trim(),text);}
sameText("unchanged-second-definition-proof",newRaw.slice(newRaw.indexOf("/-- Keep the length-five transition graph")),oldRaw.slice(oldRaw.indexOf("/-- Keep the length-five transition graph")));
eq("same-direct-import",request.direct_imports,oldPeer.direct_P196_imports);
eq("accepted-imports",request.accepted_imports,16);
eq("target-closure",request.total_closure,17);
eq("two-endpoints",request.endpoint_count,2);
eq("Root-stage-limits",[request.resource_limits.compile_seconds,request.resource_limits.same_object_kernel_seconds,request.resource_limits.fresh_axiom_audit_seconds],[120,120,60]);
eq("actual-object-null",request.no_admission_boundary.actual_object,null);
eq("actual-axioms-null",request.no_admission_boundary.actual_axiom_reports,null);
eq("source-uncompiled",request.no_admission_boundary.current_source_uncompiled,true);
eq("activation-false",request.no_admission_boundary.activation_authorized,false);
eq("required-fields-count",Object.keys(request.required_review_fields).length,36);
eq("adopted-prior-peer-commit",request.accepted_original_independent_API.commit,"efbdbee536b4e09f2bc936d3463caf8398e223e1");
eq("adopted-prior-Root-commit",request.accepted_original_Root_API.commit,"c82096722610c2bde3ba7dbeceea950f3606b65a");
eq("prior-peer-unreplayed",request.accepted_original_independent_API.adopted_unreplayed,true);
eq("prior-Root-unreplayed",request.accepted_original_Root_API.adopted_unreplayed,true);
eq("genuine-Six-FULL",request.accepted_dependency_FULL.commit,"e5471d4e6819e691e3b9e6c0697946d733dd1958");
eq("Six-FULL-unreplayed",request.accepted_dependency_FULL.adopted_unreplayed,true);
const failed=checks.filter(x=>x.status!=="PASS");
return {schema:"p196.independent.final_cut5067.literal_delta_checks.v1",status:failed.length?"FAIL_CURRENT_LITERAL_DELTA":"PASS_CURRENT_LITERAL_DELTA",passed:checks.length-failed.length,failed:failed.length,checks,source:request.source,prior_controls_adopted:{independent:181,semantic_observations:14,Root:44,replayed:0},subject_calls:{Lean:0,compiler:0,kernel:0,finite:0,physical:0,constructor:0,search:0,decoder:0,original:0,archive:0,ref:0},remaining_bindings:["Exact accepted DFA.accepts source/API","Saved actual error mapping","Current immutable publication/readback"],P196:"UNRESOLVED"};
};