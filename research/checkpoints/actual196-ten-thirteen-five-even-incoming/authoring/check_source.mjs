export function check(T,I,H){
 const C=[],c=(name,ok)=>C.push({name,ok:Boolean(ok)}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const A=JSON.parse(T.api),S=T.source,U=T.audit,E=I.endpoints;
 c("whole-source-pin",eq(H(S),A.source_pin));c("whole-audit-pin",eq(H(U),A.audit_pin));
 c("source-core-identity",A.source_origin_commit===I.source_commit&&A.audit_origin_commit===I.source_commit);
 c("complete-endpoint-count",E.length===4&&S.match(/^theorem /gm)?.length===4&&U.match(/^example/gm)?.length===4);
 c("only-established-imports",eq(S.match(/^import .+$/gm),I.expected_imports)&&S.includes("SOURCE_ONLY_UNCOMPILED"));
 c("no-proof-holes",!/^\s*(?:axiom|opaque)\b|\b(?:sorry|admit|native_decide)\b/m.test(S));
 for(const [role,origin] of Object.entries(I.helper_origins))c(role+":whole-source-pin",eq(H(T[role]),origin.pin));
 const ex=[...U.matchAll(/^example([\s\S]*?):=\s*([A-Za-z0-9_.]+)([\s\S]*?)(?=^example|^#print|^end)/gm)];
 for(const e of E){
  const n=e.split(".").pop(),start=S.indexOf("theorem "+n)+8+n.length,r=S.slice(start,S.indexOf(":=",start)),q=ex.find(x=>x[2]===e);
  c(n+":complete-source-type",r===A.raw_public_types[e]&&r.trim()===A.full_public_types[e]&&eq(H(r),A.public_type_pins[e]));
  c(n+":complete-imported-type",q&&q[1]===r&&q[1]===A.raw_expanded_types[e]&&q[1].trim()===A.full_expanded_types[e]&&eq(H(q[1]),A.expanded_type_pins[e]));
  c(n+":all-explicit-arguments",q&&eq(q[3].trim().split(/\s+/),A.argument_order[e])&&A.argument_order[e].length===A.explicit_argument_counts[e]);
  c(n+":both-axiom-commands",S.includes("#print axioms "+e)&&U.includes("#print axioms "+e));
  c(n+":same-actual-orbit-and-width-floor",r.includes("Canonical (orbit 196 k) d W")&&r.includes("(hW : 5 ≤ W)"));
 }
 for(const [name,body] of Object.entries(I.common_helpers))c("literal-common-utility:"+name,S.includes(body)&&T.utility_source.includes(body));
 for(const [name,body] of Object.entries(I.copied_helpers))c("literal-chain-utility:"+name,S.includes(body)&&T.chain_source.includes(body));
 const F=A.raw_public_types[E[3]];
 c("three-actual-predecessor-clocks",[1,2,3].every(n=>F.includes("Canonical (orbit 196 (k-"+n+")) "+["","p","q","r"][n]+" W")));
 c("three-complete-joins",(F.match(/∀ i : Nat, i < W →/g)||[]).length===3);
 c("three-strict-clock-bounds",F.includes("(k-3) < (k-2) ∧ (k-2) < (k-1) ∧ (k-1) < k"));
 c("same-correlated-bit-witness",F.includes("∃ p q r : Nat → Nat, ∃ u : Nat, u ≤ 1 ∧ j ≤ u"));
 c("all-three-prefixes-retained",["[5,6,12,9+j]","[2,13,5,9+5*u+j]","[1,6,12,14+2*u+j]"].every(x=>F.includes(x)));
 c("correlated-reflected-bits-retained",F.includes("[0,1,0,1,1-j]")&&F.includes("[0,0,1,1,u-j]"));
 c("complete-width-five-safe-indices",!F.includes("W-5")&&F.includes("W-4"));
 c("no-finite-branch-enumeration",!S.includes("interval_cases")&&!S.includes("fin_cases")&&!S.includes("decide +kernel"));
 const model=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 const B=[[],[],[]],bad=[[],[],[]];
 for(let j=0;j<=1;j++)for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){
  if(model(x,1,1,2*j,a,b)){B[0].push([j,x,a,b]);if(!(x===9+j&&a===1&&b===1))bad[0].push([j,x,a,b]);}
  if(model(x,0,1,9+j,a,b)){B[1].push([j,x,a,b]);if(!(j<=a&&x===9+5*a+j&&b===1-j))bad[1].push([j,x,a,b]);}
  for(let u=j;u<=1;u++)if(model(x,1,1,9+5*u+j,a,b)){B[2].push([j,u,x,a,b]);if(!(x===14+2*u+j&&a===1&&b===u-j))bad[2].push([j,u,x,a,b]);}
 }
 c("bounded-scalar-diagnostic-counts",eq(B.map(b=>b.length),[2,3,3]));
 c("bounded-scalar-diagnostic-no-counterexample",bad.every(b=>b.length===0));
 c("wraps-nine-fourteen-fifteen-retained",eq(B[1].map(x=>x[1]).sort((a,b)=>a-b),[9,14,15]));
 c("correlated-fourteen-sixteen-seventeen-retained",eq(B[2].map(x=>x[2]).sort((a,b)=>a-b),[14,16,17]));
 return {schema:"p196-ten-thirteen-five-even-author-checks-v1",checks:C,checks_passed:C.filter(x=>x.ok).length,checks_failed:C.filter(x=>!x.ok).length,scalar_diagnostic_models:B,diagnostic_qualification:"Bounded computational check only; not a Lean theorem.",native_acceptance:false};
}
