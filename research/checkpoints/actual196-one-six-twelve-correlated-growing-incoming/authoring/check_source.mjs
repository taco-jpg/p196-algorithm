export function check(T,I,H){
 const C=[],c=(name,ok)=>C.push({name,ok:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),A=JSON.parse(T.api),S=T.source,U=T.audit,E=I.endpoints;
 c("whole-source",eq(H(S),A.source_pin));c("whole-audit",eq(H(U),A.audit_pin));c("source-core",A.source_origin_commit===I.source_commit&&A.audit_origin_commit===I.source_commit);
 c("two-public-ports",E.length===2&&(S.match(/^theorem /gm)||[]).length===2&&(U.match(/^example/gm)||[]).length===2);
 c("only-foundation-prefix-imports",eq(S.match(/^import .+$/gm),I.expected_imports)&&S.includes("SOURCE_ONLY_UNCOMPILED"));
 c("no-proof-holes-or-external-tactics",!/\b(?:sorry|admit|native_decide|norm_num)\b|^\s*(?:axiom|opaque)\b/m.test(S));
 const ex=[...U.matchAll(/^example([\s\S]*?):=\s*([A-Za-z0-9_.]+)([\s\S]*?)(?=^example|^#print|^end)/gm)];
 for(const e of E){const n=e.split(".").pop(),i=S.indexOf("theorem "+n)+8+n.length,r=S.slice(i,S.indexOf(":=",i)),q=ex.find(x=>x[2]===e);
 c(n+":whole-source-type",r===A.raw_public_types[e]&&r.trim()===A.full_public_types[e]&&eq(H(r),A.public_type_pins[e]));
 c(n+":whole-imported-type",q&&q[1]===r&&q[1]===A.raw_expanded_types[e]&&q[1].trim()===A.full_expanded_types[e]&&eq(H(q[1]),A.expanded_type_pins[e]));
 c(n+":complete-callers",q&&eq(q[3].trim().split(/\s+/),A.argument_order[e])&&A.argument_order[e].length===A.explicit_argument_counts[e]);
 c(n+":source-and-audit-axiom-commands",S.includes("#print axioms "+e)&&U.includes("#print axioms "+e));
 c(n+":both-correlated-guards-retained",r.includes("(j = 1 → b = 0 ∧ v = 0 ∧ t = 1)")&&r.includes("(u = 1 → j = 0 → b ≤ v ∧ t ≤ v)"));
 }
 c("helper-origin-whole-pin",eq(H(T.helper),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,I.helper_source[k]]))));
 for(const[n,b]of Object.entries(I.helpers))c("literal-helper:"+n,S.includes(b)&&T.helper.includes(b));
 const p=A.raw_public_types[E[0]],a=A.raw_public_types[E[1]];
 c("physical-port-width-four",p.includes("(ha : Admissible L p) (hL : 4 ≤ L)")&&p.includes("carry p L = 1"));
 c("actual-same-clock-and-width",a.includes("Canonical (orbit 196 (k-1)) p (W-1)")&&a.includes("(k-1) < k")&&a.includes("4 ≤ W-1"));
 c("actual-complete-join",a.includes("∀ i : Nat, i < W →")&&a.includes("nextColumns (columnSum p (W-1)) (W-1) i = columnSum d W i"));
 c("actual-growing-width-retained",a.includes("carry (columnSum p (W-1)) (W-1) = 1")&&a.includes("nextWidth (columnSum p (W-1)) (W-1) = W"));
 c("same-four-bit-prefix",p.includes("[10,5+9*a,7+9*b,7+2*u+9*v]")&&a.includes("[10,5+9*a,7+9*b,7+2*u+9*v]"));
 c("full-low-reflected-carries",p.includes("[0,1,a,b,v]")&&a.includes("[0,1,a,b,v]")&&p.includes("[1,a,b,v+j,t]")&&a.includes("[1,a,b,v+j,t]"));
 c("no-source-enumeration",!/\b(?:interval_cases|fin_cases)\b/.test(S));
 const models=[],failures=[];for(let j=0;j<=1;j++)for(let u=j;u<=1;u++)for(let b=0;b<=1;b++)for(let v=0;v<=1;v++)for(let h=0;h<=1;h++)for(let t=0;t<=1;t++)for(let x=0;x<=18;x++)if(v===Math.floor((x+b)/10)&&h===Math.floor((x+t)/10)&&14+2*u+j===(x+b)%10+(7+9*b+h)%10){const r={j,u,b,v,h,t,x};models.push(r);if(!(x===7+2*u+9*v&&h===v+j&&(j!==1||(b===0&&v===0&&t===1))&&(!(u===1&&j===0)||(b<=v&&t<=v))))failures.push(r);}
 c("scalar-diagnostic14-models",models.length===14);
 c("scalar-diagnostic8-5-1",eq([14,16,17].map(n=>models.filter(r=>14+2*r.u+r.j===n).length),[8,5,1]));
 c("scalar-diagnostic-no-counterexample",failures.length===0);
 return {schema:"p196-correlated-growing-author-checks-v1",checks:C,checks_passed:C.filter(x=>x.ok).length,checks_failed:C.filter(x=>!x.ok).length,bounded_scalar_models:models,native_acceptance:false,qualification:"Source/API and bounded arithmetic diagnostics only; genuine and native verification pending."};
}
