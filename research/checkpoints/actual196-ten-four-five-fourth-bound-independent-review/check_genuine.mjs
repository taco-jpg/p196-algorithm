export function checkGenuine(T,H){
 const C=[],c=(name,ok)=>C.push({name,ok:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),S=T.source,U=T.audit,A=JSON.parse(T.api),D=JSON.parse(T.dependencies),X=JSON.parse(T.extension),ST=JSON.parse(T.status),E=Object.keys(A.raw_public_types);
 const raw=(s,n)=>{const t="theorem "+n,i=s.indexOf(t);if(i<0)throw Error(n);const a=i+t.length;return s.slice(a,s.indexOf(":=",a));};
 const decl=(s,n)=>{const m=new RegExp("^private (?:def|theorem) "+n+"\\b","m").exec(s);if(!m)throw Error("Missing declaration "+n);const rest=s.slice(m.index),next=rest.slice(m[0].length).search(/^(?:private )?(?:theorem|def) /m),b=next<0?rest:rest.slice(0,m[0].length+next);return b.replace(/\n\/--[\s\S]*$/,"").trimEnd();};
 const ex=[...U.matchAll(/^example([\s\S]*?):= by\s+exact ([A-Za-z0-9_.]+)\s+([\s\S]*?)(?=^example|^end|^#print)/gm)];
 c("source-whole-pin",eq(H(S),A.source)&&H(S).bytes===14570);c("audit-whole-pin",eq(H(U),A.audit)&&H(U).bytes===3932);
 c("three-public-endpoints",E.length===3&&(S.match(/^theorem /gm)||[]).length===3&&ex.length===3);
 c("no-holes-or-unjustified-axioms",!/\b(?:sorry|admit|unsafe|native_decide)\b|^\s*(?:axiom|opaque)\b/m.test(S));
 const R={},F={},O={};
 for(let i=0;i<E.length;i++){const e=E[i],r=raw(S,e.split(".").pop()),q=ex.find(z=>z[2]===e);R[e]=r;F[e]=r.trim();O[e]=q?q[3].trim().split(/\s+/):[];
 c("whole-raw-source:"+i,r===A.raw_public_types[e]&&H(r).bytes===[197,212,2387][i]);
 c("whole-trimmed-source:"+i,r.trim()===A.full_public_types[e]&&H(r.trim()).bytes===[191,206,2381][i]);
 c("whole-raw-audit:"+i,q&&q[1]===r&&q[1]===A.raw_expanded_types[e]);
 c("whole-trimmed-audit:"+i,q&&q[1].trim()===A.full_expanded_types[e]);
 c("explicit-callers:"+i,eq(O[e],A.argument_order[e])&&O[e].length===[7,8,11][i]&&A.explicit_argument_counts[e]===[7,8,11][i]);
 c("axiom-prints:"+i,S.includes("#print axioms "+e)&&U.includes("#print axioms "+e));}
 c("three-exact-imports",eq(S.match(/^import .+$/gm),D.direct_imports.map(d=>"import "+d.module)));
 c("audit-one-current-import",U.match(/^import .+$/gm)?.join("")==="import "+A.module);
 c("eleven-literal-helpers",D.literal_donor.names.length===11);
 for(const n of D.literal_donor.names)c("literal-helper:"+n,decl(S,n)===decl(T.donor,n));
 const endpoint=D.direct_imports[2].consumed_endpoint,p=raw(T.parent,endpoint.split(".").pop()),r=R[E[2]];
 c("whole-parent-api",p===D.direct_imports[2].complete_consumed_raw_type&&p===X.parent_raw_type&&H(p).bytes===2355);
 c("exact32-byte-append",r.startsWith(p)&&r===p+"∧\n          (u = 1 → b = c) "&&H(r.slice(p.length)).bytes===32&&X.expanded_raw_type===r);
 c("saved-inverse-exact",p.trimEnd()+X.append===r&&r.slice(0,p.length)===p&&X.net_added_bytes===32&&X.inverse_exact===true);
 c("nongrowing-full-cell-scalar",S.includes("NgCell x 0 1 y a b")&&S.includes("ng_zero_one_output_le_seventeen _ _ _ _ hc3"));
 c("nongrowing-three-cell-chain",S.includes("ng_zero_zero _ 10 _ _")&&S.includes("ng_zero_zero _ 4 _ _")&&S.includes("ng_zero_zero _ 5 _ _")&&S.includes("ng_cell p L 3 0 1"));
 c("both-incoming-width-branches",S.includes("by_cases hng : carry p L = 0")&&S.includes("growing_ten_four_five_fourth_le_ten p L ha hL hg h0 h1 h2"));
 c("growing-head-pins",S.includes("have hp0 : p 0 = 9")&&S.includes("have hl1 : carry p 1 = 0")&&S.includes("have hh1 : carry p (L-1) = 1"));
 c("growing-second-quotient-retained",S.includes("change carry p (L-1) = (p 1+a)/10 at hback1")&&S.includes("growing_ten_four_second_scalar (p 1) a hx1 hab hback1 he1"));
 c("growing-third-quotient-and-bit-order",S.includes("change a = (p 2+b)/10 at hback2")&&S.includes("x = 9*a ∧ a ≤ b")&&S.includes("have hl3 : carry p 3 = a"));
 c("growing-fourth-remainder-cap",S.includes("have hmod : (p 3+a)%10 < 10")&&S.includes("have hright : (9*a+b)%10 ≤ 1"));
 c("same-actual-predecessor",S.includes("k W d (actual_positive_clock k W d hcanon hW) hcanon hW")&&S.includes("rw [hjoin 3 (by omega)] at hbound"));
 c("actual-without-fourth-hypothesis",R[E[1]].includes("columnSum d W 3 ≤ 17")&&!R[E[1]].includes("(h3"));
 c("same-q-clock-width-use",S.includes("((k-1)-1) (W-1) q hcanQ hQW hq0 (by omega) (by omega)"));
 c("width-five-justified-from-parent-six",p.includes("6 ≤ W")&&S.includes("have hQW : 5 ≤ W-1 := by omega"));
 c("same-q-old-guards",S.includes("have ha0 := huOne hu1")&&S.includes("have hbc := (hboundary hu1).1")&&S.includes("have hb0 : b = 0 := by omega")&&S.includes("have hc1 : c = 1 := by omega"));
 c("old-history-and-u0-retained",S.includes("hhquotQ,hlquotQ,hemQ,hcorr⟩")&&r.startsWith(p)&&r.endsWith("(u = 1 → b = c) "));
 c("all-pointwise-joins-retained",(r.match(/∀ i : Nat, i < W →/g)||[]).length===2);
 const old=JSON.parse(T.oldNg),ng=old.cases[1].all_fourth_cells;
 c("old-ng19-rows-reused-with-wrap",ng.length===19&&eq(ng[0],[9,9,0,1]));
 const second=[],third=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++){if(1===Math.floor((x+a)/10)&&4===x%10)second.push({x,a});for(let b=0;b<=1;b++)if(a===Math.floor((x+b)/10)&&5===(x+1)%10+(14+a)%10)third.push({x,a,b});}
 c("new-growing-second-two-models",second.length===2&&second.every(z=>z.x===14));
 c("new-growing-third-three-models",eq(third,[{x:0,a:0,b:0},{x:0,a:0,b:1},{x:9,a:1,b:1}]));
 c("new-growing-right-remainder-cap",third.every(z=>(9*z.a+z.b)%10<=1));
 const prior=JSON.parse(T.donorReview);c("prior-genuine-bound-to-donor",prior.source_origin_commit===D.literal_donor.source_core&&prior.checks_passed===102&&prior.checks_failed===0&&prior.native_acceptance===false);
 c("pending-status-preserved",ST.status==="SOURCE_ONLY_UNCOMPILED"&&ST.lean_compiled===false&&ST.native_acceptance===false&&ST.original196_status==="UNDECIDED"&&D.direct_imports[2].genuine_review==="PENDING");
 return {schema:"p196-ten-four-five-genuine-checks-v1",checks:C,checks_passed:C.filter(x=>x.ok).length,checks_failed:C.filter(x=>!x.ok).length,endpoints:E,raw_public_types:R,full_public_types:F,raw_expanded_types:{...R},full_expanded_types:{...F},argument_order:O,diagnostic_growing_second:second,diagnostic_growing_third:third,native_acceptance:false,qualification:"Independent source/API review and isolated arithmetic diagnostics; no Lean compilation, accepted-proof replay or complete parent genuine review is claimed."};
}
