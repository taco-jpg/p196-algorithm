function checkActual391ScalarG7RepairSource(I,U){
"use strict";
const checks=[];function ok(x,m){if(!x)throw Error(m);checks.push({label:m,status:"PASS"});}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),id=s=>U.rawIdentity(U.utf8Encode(s,16777216));
function auth(f,label){ok(f&&typeof f.body==="string",label+" complete body");ok(eq(id(f.body),f.record),label+" exact byte identity");}
ok(I.schema==="p196-actual391-scalar-g7-repair-source-input-v1","Exact repair input");
for(const k of ["before","after","audit","stdout","utility","api","proof_note","original_scope"])auth(I[k],k);
const inv=I.inverse.value;ok(eq(id(JSON.stringify(inv,null,2)+"\n"),I.inverse.record),"Full inverse identity");
ok(inv.pairs===1&&inv.stages===1&&inv.positions===1,"One pair / one exact proof-body span");
ok(eq(inv.before.record,I.before.record)&&inv.before.body===I.before.body,"Complete before source in inverse");
ok(eq(inv.after.record,I.after.record)&&inv.after.body===I.after.body,"Complete after source in inverse");
const t=inv.change,old=I.before.body,now=I.after.body;
ok(t.original_source_line===137&&old.slice(0,t.start).split("\n").length===137,"Original failing source line is137");
ok(t.removed==="  omega\n","Only original private omega body removed");
ok(old.slice(t.start,t.start+t.removed.length)===t.removed,"Exact positioned removal");
ok(old.slice(0,t.start)+t.inserted+old.slice(t.start+t.removed.length)===now,"Exact forward source change");
ok(now.slice(t.start,t.start+t.inserted.length)===t.inserted,"Exact positioned inserted proof");
ok(now.slice(0,t.start)+t.removed+now.slice(t.start+t.inserted.length)===old,"Exact inverse source change");
const expected="  have h0 : s0 = 0 ∨ s0 = 1 := by omega\n  have h1 : s1 = 0 ∨ s1 = 1 := by omega\n  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> omega\n";
ok(t.inserted===expected,"Exactly two existing-bit disjunctions and four ordinary omega branches");
function block(s){const i=s.indexOf("private theorem scalar_g7 "),j=s.indexOf("\nprivate theorem scalar_g8",i);ok(i>=0&&j>i,"Private scalar_g7 boundaries");return s.slice(i,j);}
const ob=block(old),nb=block(now),h=s=>s.slice(0,s.indexOf(" := by"))+" := by";
ok(h(ob)===h(nb)&&h(ob)===inv.preserved_private_header,"All private parameters/hypotheses/conclusion literal");
for(const term of ["(_h0 : s0 ≤ 1)","(_h1 : s1 ≤ 1)","(_h2 : s2 ≤ 1)","(_h3 : s3 + 10 * (s0 + s4) = s5 + s6 + s7 + s1)","(_h4 : s8 + 10 * s1 = s5 + s2)","(_h5 : s6 = 3)","(_h6 : s7 = 0)","(_h7 : s4 = 0)","(_h8 : s3 = 5)","0 < s8"])ok(h(nb).includes(term),"Existing scalar premise/conclusion "+term);
const scalarArgs=nb.match(/^private theorem scalar_g7 \(([^:]+): Nat\)/);
ok(scalarArgs&&scalarArgs[1].trim().split(/\s+/).length===9,"Nine original Nat scalar parameters");
ok(!/\b(?:carry|backCarry|nextColumns|output|backOutput)\b/.test(nb),"No folded-function terms added to scalar helper");
const decl=s=>Array.from(s.matchAll(/^(?:private )?theorem\s+(\S+)/gm),m=>m[0]);
ok(eq(decl(old),decl(now)),"All declaration names/private visibility unchanged");
ok((now.match(/^private theorem/gm)||[]).length===(old.match(/^private theorem/gm)||[]).length,"No added private theorem");
ok((now.match(/^theorem/gm)||[]).length===3,"Exactly original three public declarations");
const pub="\ntheorem nine_column_prefix_impossible";
ok(old.slice(old.indexOf(pub))===now.slice(now.indexOf(pub)),"Entire public theorem proof suffix byte-literal");
const statements=I.target.full_statements;
ok(statements.length===3,"Three full public statements");
ok(eq(statements.map(s=>s.explicit_arguments),[5,5,0]),"Exact full5+5+0 argument groups");
ok(statements.reduce((n,s)=>n+s.explicit_arguments,0)===10,"Ten explicit imported audit arguments");
for(const s of statements){
ok(old.split(s.public_header+" := by").length===2,"Original full public header "+s.endpoint);
ok(now.split(s.public_header+" := by").length===2,"Repaired full public header "+s.endpoint);
ok(I.audit.body.split(s.full_block).length===2,"Literal full imported example "+s.endpoint);
ok(I.audit.body.split(s.full_call).length===2,"Literal complete imported call "+s.endpoint);
ok(s.arguments.length===s.explicit_arguments&&s.argument_names.length===s.explicit_arguments,"Full arity "+s.endpoint);
ok(eq(s.arguments.map(a=>a.name),s.argument_names),"Exact argument order "+s.endpoint);
}
const imports=s=>Array.from(s.matchAll(/^import (.+)$/gm),m=>m[1]);
ok(eq(imports(old),imports(now))&&eq(imports(now),I.target.imports),"Exact unchanged direct imports");
ok(eq(imports(I.audit.body),[I.target.module]),"Exact unchanged imported-audit module");
const options=s=>Array.from(s.matchAll(/^set_option (.+)$/gm),m=>m[1]);
ok(eq(options(old),options(now)),"All source options unchanged");
ok(eq(options(now),["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]),"Exact strict options and unchanged heartbeat bound");
const prints=s=>Array.from(s.matchAll(/^#print axioms (.+)$/gm),m=>m[1]);
ok(eq(prints(old),prints(now))&&eq(prints(now),I.target.source_print_names),"Source axiom-query names unchanged");
ok(eq(prints(I.audit.body),I.target.audit_axiom_endpoints),"Full imported axiom-query names unchanged");
for(const bad of [/\bsorry\b/,/\badmit\b/,/\baxiom\s+/,/\bnative_decide\b/,/\bsorryAx\b/])ok(!bad.test(now),"No unsound/foreign token "+String(bad));
ok(I.stdout.body.startsWith("P196/Direct196Nongrowth/GroupThreeXWholeWordPredecessorObstruction.lean:137:2: error: omega could not prove the goal:"),"Exact saved failed scalar source site");
ok((I.stdout.body.match(/: error:/g)||[]).length===1,"One reported compiler error in saved stdout");
for(const c of ["b ≥ 0","0 ≤ a ≤ 1","-2 ≤ 10*a - b ≤ -1","-20 ≤ 100*a - 11*b ≤ -19","a := ↑s0","b := ↑s5"])ok(I.stdout.body.includes(c),"Literal compiler constraint "+c);
ok((I.stdout.body.match(/sorryAx/g)||[]).length===3,"Failed-elaboration axiom observations retained");
ok(I.failure_interpretation.failed_elaboration_axioms_are_not_acceptance===true,"No acceptance from failed-elaboration prints");
ok(I.failure_interpretation.candidate_native_attempts===0&&I.failure_interpretation.candidate_native_status===null,"Candidate has no native result");
const cases=I.scalar_case_certificate;
ok(cases.length===4&&new Set(cases.map(c=>c.s0+":"+c.s1)).size===4,"Exactly four exhaustive existing-bit pairs");
for(const c of cases){
ok((c.s0===0||c.s0===1)&&(c.s1===0||c.s1===1),"Existing bit domain "+c.s0+","+c.s1);
const v=2+10*c.s0-c.s1,constant=v-10*c.s1;
ok(c.forced_s5===v,"First scalar equation consequence "+c.s0+","+c.s1);
ok(c.affine_s8_constant===constant,"Second scalar equation consequence "+c.s0+","+c.s1);
ok(constant>=1||constant+1<0,"Positive for all Nat s2 or impossible for bit s2 "+c.s0+","+c.s1);
}
const scope=JSON.parse(I.original_scope.body),row=scope.targets.find(r=>r.module===I.target.module);
ok(eq(row,I.target),"Full target API from exact original component scope");
ok(row.source.git_blob===I.before.record.computed_git_blob&&row.audit.git_blob===I.audit.record.computed_git_blob,"Original source/audit selection");
ok(scope.targets[0].source.git_blob==="70753793a21b5387db94a3e9893a549d782b6ec3","First module selection remains707537");
ok(I.scope_of_work.first_module_source_edits===0&&I.scope_of_work.first_module_native_reruns===0,"First module outside proof repair");
ok(I.scope_of_work.original_decodes===0&&I.scope_of_work.provider_requests===0&&I.scope_of_work.native_invocations===0&&I.scope_of_work.actual_verifier_invocations===0,"No original/provider/native/actual action");
return {schema:"p196-actual391-scalar-g7-repair-source-checks-v1",status:"PASS_SOURCE_ONLY_EXACT_PRIVATE_BODY_REPAIR",checks:checks.length,passed:checks.length,failed:0,rows:checks,failed_source:I.before.record,repaired_source:I.after.record,audit:I.audit.record,stdout:I.stdout.record,full_endpoints:3,argument_groups:[5,5,0],arguments:10,private_premises_unchanged:true,entire_public_proof_suffix_unchanged:true,original_body_inverse_complete:true,scalar_case_certificate:I.scalar_case_certificate,native_candidate_status:null,native_invocations:0,original_decoder_invocations:0,actual_verifier_invocations:0,provider_requests:0,first_module_native_reruns:0,mathematical_admission:false};
}
