
return function(I){
"use strict";
const {H,U}=new Function(I.utility+"return {H,U};")(),checks=[],findings=[],calls=[];
const norm=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(id,c,detail=null){checks.push({id,pass:!!c,...(detail===null?{}:{detail})});if(!c)throw Object.assign(new Error(id),{checks,findings});}
function same(id,a,b){check(id,eq(a,b),eq(a,b)?null:{actual:a,expected:b});}
function has(id,s,v){check(id,norm(s).includes(norm(v)));}
function splitTop(s,sep){const out=[],stack=[],close={")":"(","]":"[","}":"{","⟩":"⟨"};let start=0;for(let i=0;i<s.length;i++){const c=s[i];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==close[c])throw Error("unbalanced split");}else if(!stack.length&&s.slice(i,i+sep.length)===sep){out.push(s.slice(start,i).trim());start=i+sep.length;i+=sep.length-1;}}out.push(s.slice(start).trim());return out;}
function unwrap(s){s=s.trim();if(s[0]==="("){let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(!d){if(i===s.length-1)return s.slice(1,-1).trim();break;}}}return s;}
function definition(s,name){return U.decl(s,name).split(":=").slice(1).join(":=").trim();}
function chainParts(s,name){const body=definition(s,name),chunks=splitTop(body,",");if(chunks.length!==2||!chunks[0].startsWith("∃"))throw Error("chain shape");const binders=chunks[0].slice(1);const ws=U.signature("theorem temp "+binders+" : True := by trivial","temp").names;return{witnesses:ws,fields:splitTop(chunks[1],"∧")};}
function args(s,start,count){let p=start;const out=[],close={"(":")","[":"]","{":"}"};for(let i=0;i<count;i++){while(/\s/.test(s[p]||""))p++;const b=p;if(close[s[p]]){let stack=[close[s[p++]]];while(stack.length){const c=s[p++];if(close[c])stack.push(close[c]);else if(c===stack[stack.length-1])stack.pop();if(p>s.length)throw Error("argument bound");}}else{while(p<s.length&&!/\s|\)|\]|⟩/.test(s[p]))p++;}if(p===b)throw Error("argument empty");out.push(s.slice(b,p));}return out;}
function call(id,s,token,ordinal,expected,result){let p=-1,from=0;for(let i=0;i<=ordinal;i++){p=s.indexOf(token,from);if(p<0)throw Error("call absent:"+id);from=p+token.length;}const got=args(s,from,expected.length);same(id,got.map(norm),expected.map(norm));calls.push({id,callee:token,arguments:got,result});}

for(const [key,body] of Object.entries(I.bodies)) same("body:"+key,H.textPin(body),I.pins[key]);
const S=I.bodies.source,A=I.bodies.audit,sig=U.signature(S,I.endpoint),coverage=U.signature(S,"checked_coverage");
same("public-arities",[coverage.names.length,sig.names.length],[0,7]);
same("public7-names",sig.names,["t","ht","d","L","hd","hL","hK"]);
same("public7-binders",sig.groups.map(norm),I.expected_groups.map(norm));
same("public7-header",norm(sig.header),norm(I.header));
same("exact-publics",Array.from(S.matchAll(/^theorem (\w+)/gm)).map(x=>x[1]),["checked_coverage",I.endpoint]);
same("private-helper-arities",["predecessor_covered","surviving_pair","pair_outers"].map(n=>U.signature(S,n).names.length),[4,5,3]);
same("source-imports",Array.from(S.matchAll(/^import (.+)$/gm)).map(x=>x[1]),I.imports);
same("audit-import",Array.from(A.matchAll(/^import (.+)$/gm)).map(x=>x[1]),[I.module]);
same("source-queries",Array.from(S.matchAll(/^#print axioms (.+)$/gm)).map(x=>x[1]),["checked_coverage",I.endpoint]);
same("audit-queries",Array.from(A.matchAll(/^#print axioms (.+)$/gm)).map(x=>x[1]),[I.namespace+".checked_coverage",I.namespace+"."+I.endpoint]);
check("no-placeholder",!(/\bsorry\b|\badmit\b|^axiom\s|CUT_THEOREM/m.test(S)));
check("no-256-import",!I.imports.some(x=>x.includes("DescendantPredecessors")));
check("no-ordered-equality-claim",!S.includes("prefixPredecessors [")&&!S.includes("FirstJSixColumnDescendantPredecessors.checked_rows"));
same("coverage-proposition",norm(coverage.returnType),norm(I.coverage_return));
same("private-definitions-literal",S.slice(S.indexOf("def savedRows"),sig.start).trim(),I.definitions.trim());
same("canonical-donor-prefix",S.slice(S.indexOf("  obtain ⟨e, N, he⟩"),S.indexOf("  have hNoFour :=")),I.copied_prefix);
same("donor-prefix-exact",I.bodies.donor.slice(I.bodies.donor.indexOf("  obtain ⟨e, N, he⟩"),I.bodies.donor.indexOf("  have hPair :=")),I.copied_prefix);
same("public-proof-literal",S.slice(sig.end+2,S.indexOf("\n#print axioms checked_coverage")).trim(),I.proof.trim());
const split=sig.returnType.indexOf(",");
same("existential-pair",norm(sig.returnType.slice(0,split)),"∃eN");
const fields=splitTop(sig.returnType.slice(split+1),"∧");
same("all-nine-fields",fields.map(norm),I.result_fields.map(norm));
same("nine-field-count",fields.length,9);
same("terminal-width-fields",fields.slice(6).map(norm),["columnSum e N 0 = 7","carry (columnSum e N) N = 0","N = L"].map(norm));
const cs=U.signature(I.bodies.cut,I.cut_endpoint);
same("cut-full5-names",cs.names,["t","ht","d","L","hd"]);
same("cut-full5-binders",cs.groups.map(norm),I.cut_groups.map(norm));
same("cut-return",norm(cs.returnType),norm(I.cut_return));
const ca=U.signature(I.bodies.cut_audit,"","example");
same("cut-audit-full5",ca.groups.map(norm),cs.groups.map(norm));
same("cut-audit-return",norm(ca.returnType),norm(cs.returnType));
has("cut-audit-application",I.bodies.cut_audit,I.cut_fqn+" t ht d L hd");
for(let i=0;i<I.saved_rows.length;i++){
 const [target,parents]=I.saved_rows[i],literal="("+JSON.stringify(target)+","+JSON.stringify(parents)+")";
 has("saved-old-row:"+i,I.bodies.table,literal);
 has("literal-selected-row:"+i,U.decl(S,"savedRows"),literal);
 same("target-width-six:"+i,target.length,6);
 for(let j=0;j<parents.length;j++)same("parent-width-six:"+i+":"+j,parents[j].length,6);
}
same("three-targets",I.saved_rows.map(r=>r[0]),I.targets);
same("three-parent-counts",I.saved_rows.map(r=>r[1].length),[1,1,2]);
const filtered=I.saved_rows.flatMap(([target,ps])=>ps.filter(q=>!eq(q,I.cut_word)).map(q=>[target,q]));
same("only-four-filtered",filtered,I.pairs);
same("all-three-pairs",I.pairs,[[I.targets[0],[7,13,12,11,14,8]],[I.targets[1],[7,13,12,11,14,8]],[I.targets[2],[7,13,12,11,14,9]]]);
for(let i=0;i<I.pairs.length;i++){
 has("selected-pair:"+i,U.decl(S,"survivingKLPairs"),"("+JSON.stringify(I.pairs[i][0])+","+JSON.stringify(I.pairs[i][1])+")");
 same("K-outer15:"+i,I.pairs[i][0][0],15);
 same("L-outer7:"+i,I.pairs[i][1][0],7);
}
has("threeKTargets-map",U.decl(S,"threeKTargets"),"savedRows.map Prod.fst");
has("coverage-to-row",U.decl(S,"predecessor_covered"),"(List.all_eq_true.mp checked_coverage) row hRow");
has("old-to-fast-direction",U.decl(S,"predecessor_covered"),"(SevenColumn.fastPrefixPredecessors_mem_iff).mpr hq");
has("coverage-to-member",U.decl(S,"predecessor_covered"),"of_decide_eq_true ((List.all_eq_true.mp hCoverage) q hFast)");
has("covered-row-return",U.decl(S,"predecessor_covered"),"exact ⟨row.2, hRow, hMember⟩");
has("same-row-filter",U.decl(S,"surviving_pair"),"(List.all_eq_true.mp hAllowed) (p, qs) hRow");
has("same-q-filter",U.decl(S,"surviving_pair"),"of_decide_eq_true ((List.all_eq_true.mp hRowAllowed) q hMember)");
has("only-four-contradiction",U.decl(S,"surviving_pair"),"exact False.elim (hNoFour hFour)");
has("survivor-pair-retained",U.decl(S,"surviving_pair"),"· exact hPair");
has("both-outer-values",U.decl(S,"pair_outers"),"pq.1.headD 0 = 15 ∧ pq.2.headD 0 = 7");
const fast=U.signature(I.bodies.fast_inverse,"fastPrefixPredecessors_mem_iff");
same("fast-membership-type",norm(fast.returnType),"s∈fastPrefixPredecessorsp↔s∈prefixPredecessorsp");
for(const c of I.calls)call(c.id,c.scope==="proof"?I.proof:U.decl(S,c.scope),c.token,c.ordinal,c.arguments,c.result);
same("typed-source-call-count",calls.length,I.calls.length);
same("typed-source-operands",calls.reduce((n,c)=>n+c.arguments.length,0),I.expected_operands);
for(const spec of I.provider_signatures){
 const q=U.signature(I.bodies[spec.body],spec.name);
 same("provider-arity:"+spec.name,q.names.length,spec.arity);
 same("provider-type:"+spec.name,norm(q.header),norm(spec.header));
}
has("cut-applied-at-actual-predecessor",I.proof,I.cut_fqn+"\n    (t - 1) (by omega) e N he");
has("actual-carry-cases",I.proof,"rcases actual_overflow_cases e N he.2.1 with hc | hc");
has("zero-case",I.proof,"· exact hc");
has("one-case-equation",I.proof,"next_column_overflow_outer (columnSum e N) N he.1 hc");
has("same-child-outer-substitution",I.proof,"rw [hCol0, hKOuter, hOuter] at hOverflow");
has("zero-carry-width",I.proof,"simpa [nextWidth, hZero] using hWidth");
has("output-tuple",I.proof,"exact ⟨e, N, he, hN, hWidth, hCols, hPred, hPair, hOuter, hZero, hExactWidth⟩");
check("universal-cut-age",I.scalar_certificates.t_min===54&&I.scalar_certificates.predecessor_min===53&&54-1===53);
check("universal-clock-unsaturated",I.scalar_certificates.t_min>=1);
check("universal-width-bound",I.scalar_certificates.child_width_min-I.scalar_certificates.max_width_growth===6);
check("universal-overflow-contradiction",I.scalar_certificates.child_outer-I.scalar_certificates.parent_outer-1===7&&I.scalar_certificates.carry_coefficient===10);
same("all-natural-carry",I.scalar_certificates.carry_domain,"Nat");
check("no-extra-guard-inlet",!sig.header.includes("Guard")&&!sig.header.includes("Palindrome"));
check("no-fixed-following-reflected-bit",!sig.header.includes("backCarry"));
const ai=Array.from(A.matchAll(/^example\b/gm)).map(m=>m.index);
same("two-audit-examples",ai.length,2);
const aa=ai.map((i,j)=>U.signature(A.slice(i,ai[j+1]??A.length),"","example"));
same("audit-arities",aa.map(s=>s.names.length),[0,7]);
same("coverage-audit-return",norm(aa[0].returnType),norm(coverage.returnType));
same("public7-audit-binders",aa[1].groups.map(norm),sig.groups.map(norm));
same("public7-audit-return",norm(aa[1].returnType),norm(sig.returnType));
has("audit-full7-application",A,"exact "+I.endpoint+" t ht d L hd hL hK");
same("one-source-build",I.accounting.builds,1);
same("no-source-change",I.accounting.source_changes,0);
same("no-audit-change",I.accounting.audit_changes,0);
same("no-prior-author-comparison",I.accounting.author_comparisons_before_save,0);
same("no-native",I.accounting.native,0);
same("no-inverse-search",I.accounting.inverse,0);
same("no-old-proof-replay",I.accounting.old_proof_replays,0);
same("Root-claim-owner",I.claim.owner,"Root370");
same("Root-claim-task",I.claim.task,"p196-root370-actual-first-J-nongrowing-L-supplier");

findings.push(
 {id:"F1",finding:"The two publics are checked_coverage/full0 and numeric196_growing_K_has_nongrowing_L/full7, with full imported audits and qualified axiom queries."},
 {id:"F2",finding:"The exact three saved K rows contain four listed predecessor entries. They are copied from2dd8 without executing either inverse algorithm."},
 {id:"F3",finding:"checked_coverage is a one-direction fast membership coverage proposition. It does not assert ordered equality, and the paused256 module is absent from imports."},
 {id:"F4",finding:"The accepted FastInverse membership iff is used in the .mpr direction: ordinary predecessor membership becomes fast predecessor membership for the SAME p,q."},
 {id:"F5",finding:"The only removed saved entry is L4=[7,13,12,11,14,4], using Root's exact full5 cut on the SAME predecessor canonical witness at time t-1."},
 {id:"F6",finding:"The three surviving pairs retain K17/K18->L8 and K9->L9 exactly; no other target is silently removed and no tail realizability is claimed."},
 {id:"F7",finding:"The2088-byte canonical predecessor construction and finite prefix transport are literal donor f1bd16 text, reusing independent261/12 without replaying its proof."},
 {id:"F8",finding:"Both canonical representations refer to the identical numeric step. The map covers every i<L and is transported through exact canonical-column agreement."},
 {id:"F9",finding:"The required predecessor width6 follows from child width7 and nextWidth<=N+1. The cut age53 follows from t>=54; no caller is added."},
 {id:"F10",finding:"Nongrowth is not inferred from outer7 alone. The actual carry0/1 split and SAME child outer15 make the carry1 equation15+10*c=8 impossible for Nat c."},
 {id:"F11",finding:"The carry split uses the SAME canonical digit bound he.2.1. The overflow equation uses canonical positive width he.1 and the actual successor map at0."},
 {id:"F12",finding:"The nine returned facts retain canonical clock, width, map, predecessor membership, correlated pair, outer7, terminal0 and exact N=L. Following reflected bits remain free."},
 {id:"F13",finding:"Twenty-one declared supplier/map applications contain70 operands. The imported target audit applies all7 callers; the cut dependency audit is checked separately at full5."},
 {id:"F14",finding:"One first source build and one author comparison are source-only evidence. Initial unbuilt ordered-table planning and preexecution dispatch aborts are preserved; no native, rank induction, old proof or old author review is rerun."}
);
return {
 schema:"support388-first-J-actual-L-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
 checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,calls,
 source:H.textPin(S),audit:H.textPin(A),
 summary:{public_arities:[0,7],private_arities:[4,5,3],typed_calls:calls.length,source_operands:I.expected_operands,target_audit_operands:7,cut_audit_operands:5,saved_targets:3,saved_entries:4,surviving_pairs:3,result_fields:9,source_changes:0,audit_changes:0,native:0,inverse_calls:0,old_proof_replays:0},
 qualification:I.qualification,claim:I.claim
};
};
