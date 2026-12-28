"use strict";
function check(I,H){
 const checks=[],C=(n,p)=>checks.push({name:n,pass:!!p}),canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),same=(a,b)=>canon(a)===canon(b),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]),F=n=>I.files[n],J=n=>JSON.parse(F(n)),S=J("SOURCE_STATUS.json"),A=J("API_BINDINGS.json"),D=J("SOURCE_DELTA.json"),B=J("DEPENDENCY_BINDING.json"),E=J("SCALAR_EVIDENCE.json"),s=F("sources/TenFourSixFourThirteenReturnFrontier.lean.txt"),a=F("sources/ImportedAudit.lean.txt"),ns=A.module;
 C("actual-current-core",I.actual_core.sha===I.core&&I.actual_core.tree.sha.length===40);
 for(const[n,t]of Object.entries(I.files)){const r=I.whole_read.find(x=>x.path===I.prefix+"/"+n);C("whole-file:"+n,r&&pin(H(t),r));}
 C("source-pin",pin(H(s),S.source));C("audit-pin",pin(H(a),S.audit));C("partial-source-literal",s===I.partial.source);C("partial-audit-literal",a===I.partial.audit);
 C("donor-complete-pin",pin(H(I.donor.content),B.literal_helper_donor)&&H(I.donor.content).git_blob===I.donor.sha);
 C("donor-actual-url",I.donor.display_url==="https://github.com/taco-jpg/p196-algorithm/blob/"+B.literal_helper_donor.commit+"/"+B.literal_helper_donor.path);
 C("literal14-helpers",D.literal_helpers.length===14&&Object.keys(I.donor_blocks).length===14);
 for(const d of D.literal_helpers){const t=I.donor_blocks[d.name];C("literal-helper:"+d.name,t&&pin(H(t),d)&&I.donor.content.includes(t)&&s.split(t).length===2);}
 C("failed-helper-absent",!/^private theorem two_eleven_growing_second_scalar\b/m.test(s));
 C("exact-two-imports",same(s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),B.imports)&&B.imports.length===2&&same(B.pending_module_imports,[]));
 C("accepted-import-records",B.accepted_imports.length===2&&same(B.accepted_imports.map(x=>x.module),B.imports)&&B.accepted_imports.every(x=>x.source&&x.object&&x.acceptance_kind));
 const decls=[...s.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)/gm)];
 C("21-declarations",decls.length===21&&new Set(decls.map(m=>m[1])).size===21);
 C("single-namespace",same([...s.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[ns])&&same([...s.matchAll(/^end (.+)$/gm)].map(x=>x[1]),[ns]));
 C("compiler-options-preserved",s.includes("open DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n"));
 const ps=[...s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],es=[...a.matchAll(/^example\b/gm)],maps={full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{}};
 C("two-exact-publics",ps.length===2&&same(ps.map(m=>ns+"."+m[1]),A.endpoints));C("two-exact-imported-examples",es.length===2&&A.explicit_imported_types===2);
 for(let i=0;i<ps.length;i++){const p=ps[i],q=es[i],name=ns+"."+p[1],rp=s.slice(p.index+p[0].length,s.indexOf(":=",p.index)),ra=a.slice(q.index+q[0].length,a.indexOf(":=",q.index));maps.raw_public_types[name]=rp;maps.raw_expanded_types[name]=ra;maps.full_public_types[name]=rp.trim();maps.full_expanded_types[name]=ra.trim();C(name+":full-type-equal",rp.trim()===ra.trim());C(name+":13-callers",same(A.argument_order[name],["k","W","d","b","c","hb","hc","hcanon","hW","h0","h1","h2","h3"])&&A.explicit_argument_counts[name]===13&&a.includes("exact "+name+" "+A.argument_order[name].join(" ")));}
 for(const[k,v]of Object.entries(maps))C("complete-map:"+k,same(v,A[k]));
 C("source-exact-print-order",same([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),A.endpoints));C("audit-exact-print-order",same([...a.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),A.endpoints));
 C("source-no-proof-escape",!/\b(?:sorry|admit)\b/.test(s)&&!/^axiom\b/m.test(s)&&!/^constant\b/m.test(s));
 C("audit-only-new-module",same(a.split("\n").filter(l=>l.startsWith("import ")),["import "+ns]));
 const t=maps.full_public_types[A.endpoints[0]],w=maps.full_public_types[A.endpoints[1]];
 C("incoming-exact-terminal-family",t.includes("columnSum d W 2 = 6+9*b")&&t.includes("columnSum d W 3 = 4+9*c"));
 C("incoming-preserves-both-alternatives",t.includes(") ∨")&&t.includes("[5,2,3+4*b,2+10*b+4*c]")&&t.includes("[9,14,1+9*a,3+9*v]"));
 C("same-actual-predecessor-clock",t.includes("Canonical (orbit 196 (k-1)) p L")&&t.includes("0 < k ∧ (k-1) < k"));
 C("complete-next-join",t.includes("nextWidth (columnSum p L) L = W")&&t.includes("∀ i : Nat, i < W"));
 C("growing-forces-both-bits-zero",t.includes("b = 0 ∧ c = 0 ∧ 7 ≤ L"));
 C("growing-boundary-v1",t.includes("(L = 7 → v = 1)"));
 C("nongrowing-high-vector-c",t.includes("[0,0,0,b,c]"));C("width-boundary-statement",w.endsWith("7 ≤ W ∧ (W = 7 → c = 0)"));
 C("two-fresh-diagnostics-once",E.cases.length===2&&E.executions_per_case===1&&E.old_census_replays===0&&E.cases.every(c=>c.states===304&&c.counterexamples.length===0));
 C("fresh-diagnostic-satisfying-counts",same(E.cases.map(c=>c.satisfying),[8,4]));
 C("native-status-honest",S.native_acceptance===false&&A.native_acceptance===false&&S.status==="SOURCE_ONLY_UNCOMPILED");
 const failed=checks.filter(x=>!x.pass);return{schema:"p196-terminal-four-thirteen-source-author-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,qualification:"Current source/API and literal template checks. The stored two fresh scalar results were not re-executed. No Lean acceptance or family-wide exclusion is asserted."};
}
module.exports={check};
