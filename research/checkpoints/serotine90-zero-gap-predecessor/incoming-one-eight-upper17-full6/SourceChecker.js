function verifyIncomingOneEightSource437(I,U,P){
"use strict";
const checks=[],check=(id,pass)=>checks.push({id,pass:pass===true});
const norm=s=>s.replace(/\s+/g,"");
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const eqrec=(a,b)=>["bytes","computed_git_blob","sha256"].every(k=>a[k]===b[k]);
const id=body=>U.rawIdentity(U.utf8Encode(body,33554432));
const W=role=>I.pool[I.roles[role]];
for(const [key,w] of Object.entries(I.pool))check("whole-held-body:"+key,w.record.computed_git_blob===key&&eqrec(id(w.body),w.record));
check("bounded-nine-body-input",I.inventory.whole_bodies===9&&Object.keys(I.pool).length===9);
check("all-roles-resolve",Object.values(I.roles).every(k=>!!I.pool[k]));
check("selected-source-pin",I.selected.source.computed_git_blob==="cd914f31765dc750e9dfd558a75f8dfd5e1379be"&&eqrec(I.selected.source,W("source").record));
check("selected-audit-pin",I.selected.audit.computed_git_blob==="f8ce19971f9b59f213bdf8cf337f76e264cc5974"&&eqrec(I.selected.audit,W("audit").record));
const s=W("source").body,a=W("audit").body,d=W("incoming197").body;
const M=JSON.parse(W("operand_map").body),L=JSON.parse(W("manual_ledger").body),F=JSON.parse(W("first_complete").body),V=JSON.parse(W("creation_inverse").body);
const S=P(s,I.endpoint),A=P(a.replace(/^example\b/m,"theorem full_six_audit"),"full_six_audit");
check("literal-full-six-names",same(S.args,["a","N","ha","hN","h0","h1"])&&S.args.length===6);
check("exact-input-header",norm(S.header)===norm("(a : Nat → Nat) (N : Nat) (ha : Admissible N a) (hN : 3≤N) (h0 : nextColumns a N 0=1) (h1 : nextColumns a N 1=8)"));
check("exact-third-upper17",norm(S.result)===norm("nextColumns a N 2≤17"));
check("one-public-theorem",(s.match(/^theorem\s+/gm)||[]).length===1);
check("Foundation-only-import",same([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
check("full-selected-namespace",s.includes("namespace "+I.module)&&s.includes("end "+I.module));
check("auto-implicit-off",s.includes("set_option autoImplicit false")&&a.includes("set_option autoImplicit false"));
const code=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
check("no-proof-hole-or-added-axiom",!/\b(sorry|admit|axiom|native_decide|sorryAx)\b/.test(code));
check("full-six-audit",norm(A.type)===norm(S.type)&&same(A.args,S.args));
check("full-six-audit-call",norm(A.proof)===norm(I.endpoint+" a N ha hN h0 h1"));
check("audit-selected-import",a.startsWith("import "+I.module+"\n"));
check("audit-fully-qualified-query",a.includes("#print axioms "+I.module+"."+I.endpoint));
check("source-query",s.includes("#print axioms "+I.endpoint));
check("five-literal-private-copies",M.copied_declarations.length===5);
for(const c of M.copied_declarations)check("literal-declaration:"+c.name,d.slice(c.donor_start,c.donor_start+c.text.length)===c.text&&s.slice(c.selected_start,c.selected_start+c.text.length)===c.text&&eqrec(id(c.text),c.identity)&&P(s,c.name).declaration===P(d,c.name).declaration);
check("two-literal-proof-spans",M.copied_proof_spans.length===2);
for(const c of M.copied_proof_spans)check("literal-proof-span:"+c.name,d.slice(c.donor_start,c.donor_start+c.text.length)===c.text&&s.slice(c.selected_start,c.selected_start+c.text.length)===c.text&&eqrec(id(c.text),c.identity));
check("three-new-four-Nat-helpers",M.new_helper_assessments.length===3&&M.new_helper_assessments.every(x=>x.Nat_arguments===4));
for(const x of M.new_helper_assessments){
 const t=P(s,x.name),g=/^\(([^:]+):\s*Nat\)/.exec(t.header);
 check("new-helper-identity-and-arity:"+x.name,t.declaration===x.literal_declaration&&!!g&&g[1].trim().split(/\s+/).length===4&&x.status==="MANUAL_SOURCE_ASSESSMENT_PASS");
}
for(const h of M.dependency_interfaces)check("Foundation-interface:"+h.name,W("foundation").body.includes(h.literal_type)&&eqrec(W("foundation").record,h.source));
check("same-final-carry-bound",norm(S.proof).includes(norm("carry_bounded a N ha.2.2.1 N (Nat.le_refl N)")));
check("direct-nongrowth-equation",norm(S.proof).includes(norm("next_column_no_overflow a N 0 ha.1 ha.2.2.2.1 hZero")));
check("direct-growing-outer-equation",norm(S.proof).includes(norm("next_column_overflow_outer a N ha.1 hGrow")));
check("second-eight-same-window-inlets",norm(S.proof).includes(norm("scalar_second_eight (a 1) (carry a 2) (backCarry a N 1) (backCarry a N 2) hLowTwoBound hBackOneBound hBackTwoBound hBackOne.1 hBackOne.2 hOne")));
check("column-two-is-interior",norm(S.proof).includes(norm("growing_balance a N 2 ha (by decide) (by omega) hGrow")));
check("ordinary-upper-window-selected",norm(S.proof).includes(norm("have hHighTwo := (low_window a 2).2")));
check("both-seven-sixteen-phases-retained",norm(S.proof).includes(norm("rcases hSecond with ⟨hA1,hLow2,hBack1⟩ | ⟨hA1,hLow2,hBack1⟩")));
for(const name of ["scalar_third_after_seven","scalar_third_after_sixteen"])check("third-phase-full-inlets:"+name,norm(S.proof).includes(norm(name+" (nextColumns a N 2) (a 2) (carry a 3) (backCarry a N 2) hBackTwoBound hHighTwo hTwo")));
check("second-phase-stronger16",norm(P(s,"scalar_third_after_sixteen").result)===norm("u≤16")&&norm(S.proof).includes(norm("exact Nat.le_trans hUpper (by decide)")));
check("N3-boundary-kept",M.domains.hypothesis==="3≤N"&&M.domains.boundary_N3_retained===true&&M.domains.extra_room===false);
check("no-prefix-supplier-import",!/^import .*Prefix/m.test(s)&&!s.includes("DecimalPrefixObstruction"));
check("first-complete-source-unchanged",F.source.body===s&&eqrec(F.source,W("source").record));
check("first-complete-audit-unchanged",F.audit.body===a&&eqrec(F.audit,W("audit").record));
check("two-file-creation",V.counts.pairs===2&&V.counts.stages===2&&V.counts.positions===2&&V.counts.complete_bodies===3);
for(const pair of V.pairs){
 const b=V.pool[pair.before],e=V.pool[pair.after],st=pair.stages[0],sp=st.spans[0];
 check("creation-identity:"+pair.id,eqrec(id(b.body),b.record)&&eqrec(id(e.body),e.record)&&pair.stages.length===1&&st.spans.length===1);
 check("creation-forward:"+pair.id,b.body.slice(0,sp.position)+sp.insert+b.body.slice(sp.position+sp.remove.length)===e.body&&b.body.slice(sp.position,sp.position+sp.remove.length)===sp.remove);
 check("creation-reverse:"+pair.id,e.body.slice(0,sp.position)+sp.remove+e.body.slice(sp.position+sp.insert.length)===b.body&&e.body.slice(sp.position,sp.position+sp.insert.length)===sp.insert);
 check("creation-absence:"+pair.id,!pair.before_exists&&pair.after_exists&&b.body===""&&pair.inverse.restore_absence&&pair.inverse.restore_complete_before_body);
}
check("eight-manual-topics",L.topics.length===8&&L.new_helpers.length===3);
check("source-unchanged-after-firstcomplete",L.selected_source_changes_after_first_complete===0);
check("scope-and-source-only",I.ownership.scope===13934&&I.qualification.native==="UNRUN");
check("no-old-gates-or-native",Object.values(I.actions).every(x=>x===0));
const failed=checks.filter(x=>!x.pass);
return{schema:"p196-root179-437-incoming-one-eight-source-checks-v1",status:failed.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_ONLY_NATIVE_PENDING",source:I.selected.source,audit:I.selected.audit,checks,failed,manual_topics:8,new_scalar_helpers:3,literal_private_copies:5,literal_proof_spans:2,qualification:"Bounded source/interface and reversible-construction observations. No Lean/native/finite enumeration or ancestor proof replay.",check_count:checks.length};
}
