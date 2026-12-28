export function check(T,I,H){
 const C=[],c=(name,ok)=>C.push({name,ok:Boolean(ok)}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const A=JSON.parse(T.api),S=T.source,U=T.audit,E=I.endpoints;
 c("whole-source-pin",eq(H(S),A.source_pin));c("whole-audit-pin",eq(H(U),A.audit_pin));
 c("source-core-identity",A.source_origin_commit===I.source_commit&&A.audit_origin_commit===I.source_commit);
 c("complete-endpoint-count",E.length===5&&S.match(/^theorem /gm)?.length===5&&U.match(/^example/gm)?.length===5);
 c("explicit-source-only-imports",eq(S.match(/^import .+$/gm),I.expected_imports)&&S.includes("SOURCE_ONLY_UNCOMPILED"));
 c("no-proof-holes",!/^\s*(?:axiom|opaque)\b|\b(?:sorry|admit|native_decide)\b/m.test(S));
 c("dependency-whole-pin",eq(H(T.dependency),I.dependency.pin));
 const ex=[...U.matchAll(/^example([\s\S]*?):=\s*([A-Za-z0-9_.]+)([\s\S]*?)(?=^example|^#print|^end)/gm)];
 for(const e of E){
  const n=e.split(".").pop(),start=S.indexOf("theorem "+n)+8+n.length,r=S.slice(start,S.indexOf(":=",start)),q=ex.find(x=>x[2]===e);
  c(n+":complete-source-type",r===A.raw_public_types[e]&&r.trim()===A.full_public_types[e]&&eq(H(r),A.public_type_pins[e]));
  c(n+":complete-imported-type",q&&q[1]===r&&q[1]===A.raw_expanded_types[e]&&q[1].trim()===A.full_expanded_types[e]&&eq(H(q[1]),A.expanded_type_pins[e]));
  c(n+":all-explicit-arguments",q&&eq(q[3].trim().split(/\s+/),A.argument_order[e])&&A.argument_order[e].length===A.explicit_argument_counts[e]);
  c(n+":both-axiom-commands",S.includes("#print axioms "+e)&&U.includes("#print axioms "+e));
  c(n+":same-actual-orbit-and-width-floor",r.includes("Canonical (orbit 196 k) d W")&&r.includes("(hW : 5 ≤ W)"));
 }
 for(const [name,body] of Object.entries(I.helpers))c("literal-private-utility:"+name,S.includes(body)&&T.dependency.includes(body));
 c("full-prefix-exclusion-has-no-fourth-premise",!A.raw_public_types[E[3]].includes(" W 3")&&A.raw_public_types[E[3]].includes(" W 2 = 14"));
 c("third-fourteen-lower-bound",A.full_public_types[E[2]].endsWith("8 ≤ columnSum d W 3"));
 c("correlated-output-retains-j-zero-guard",A.raw_public_types[E[4]].includes("(hzero : j = 0 → c ≤ b)")&&A.full_public_types[E[4]].endsWith("b = 0 ∧ c = 0"));
 c("no-finite-branch-enumeration",!S.includes("interval_cases")&&!S.includes("fin_cases")&&!S.includes("decide +kernel"));
 return {schema:"p196-zero-arm-high-second-chain-author-checks-v1",checks:C,checks_passed:C.filter(x=>x.ok).length,checks_failed:C.filter(x=>!x.ok).length,native_acceptance:false};
}
