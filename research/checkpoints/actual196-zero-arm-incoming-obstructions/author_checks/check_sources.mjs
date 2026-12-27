export function check(T,I,H){
 const C=[],c=(name,ok)=>C.push({name,ok:Boolean(ok)}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const A=JSON.parse(T.api),S=T.source,U=T.audit;
 c("source-pin",eq(H(S),A.source_pin)); c("audit-pin",eq(H(U),A.audit_pin));
 c("five-public-endpoints",S.match(/^theorem /gm)?.length===5&&I.endpoints.length===5);
 c("five-whole-imported-examples",U.match(/^example/gm)?.length===5);
 c("no-proof-holes",!/^\s*(?:axiom|opaque)\b|\b(?:sorry|admit|native_decide)\b/m.test(S));
 c("only-established-imports",eq(S.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 const ex=[...U.matchAll(/^example([\s\S]*?):=\s*([A-Za-z0-9_.]+)([\s\S]*?)(?=^example|^#print|^end)/gm)];
 for(const e of I.endpoints){
  const n=e.split(".").pop(),start=S.indexOf("theorem "+n)+8+n.length,r=S.slice(start,S.indexOf(":=",start)),q=ex.find(x=>x[2]===e);
  c(n+":source-raw-type",r===A.raw_public_types[e]&&r.trim()===A.full_public_types[e]);
  c(n+":whole-imported-type",q&&q[1]===r&&q[1]===A.raw_expanded_types[e]&&q[1].trim()===A.full_expanded_types[e]);
  c(n+":complete-caller",q&&eq(q[3].trim().split(/\s+/),A.argument_order[e]));
  c(n+":both-axiom-audits",S.includes("#print axioms "+e)&&U.includes("#print axioms "+e));
 }
 c("selector-retains-c-le-b",A.full_public_types[I.endpoints[4]].includes("(hcb : c ≤ b)"));
 c("universal-fourth-bound-17",A.full_public_types[I.endpoints[1]].endsWith("nextColumns p L 3 ≤ 17"));
 c("actual-fourth-bound-17",A.full_public_types[I.endpoints[3]].endsWith("columnSum d W 3 ≤ 17"));
 c("actual-width-floor-five",I.endpoints.slice(2).every(e=>A.full_public_types[e].includes("(hW : 5 ≤ W)")));
 for(const [n,body] of Object.entries(I.helpers))c("literal-donor:"+n,S.includes(body)&&T.donor.includes(body));
 return {schema:"p196-zero-arm-obstruction-author-checks-v1",checks:C,checks_passed:C.filter(x=>x.ok).length,checks_failed:C.filter(x=>!x.ok).length,native_acceptance:false};
}
