function checkNineEighteen(input,pin){
 const {source:s,audit:a,api,reuse,donors}=input;
 const checks=[];
 function check(name,condition,details){checks.push({name,pass:!!condition,...(details===undefined?{}:{details})});}
 function decl(t,n){const m=new RegExp("^private (?:def|theorem) "+n+"\\b","m").exec(t);if(!m)throw Error("Missing "+n);const start=m.index;let end=t.length;for(const re of [/^private (?:def|theorem) /gm,/^theorem /gm,/^#print axioms /gm,/^end /gm]){re.lastIndex=start+1;const z=re.exec(t);if(z&&z.index<end)end=z.index;}return t.slice(start,end).trimEnd()+"\n";}
 const module="P196.Actual196NongrowthAdjacency.NineEighteenAffineIncomingProfile";
 const names=["admissible_nine_eighteen_affine_incoming","actual196_nine_eighteen_affine_incoming_profile"];
 const endpoints=names.map(n=>module+"."+n);
 const sm=[...s.matchAll(/^theorem (\w+)\b([\s\S]*?) := by/gm)];
 const am=[...a.matchAll(/^example\b([\s\S]*?) :=\s*\n\s*([^\n]+)\n/gm)];
 check("two-public-declarations",sm.length===2);
 check("two-complete-audit-examples",am.length===2);
 check("exact-module",s.includes("namespace "+module+"\n")&&s.includes("end "+module));
 check("Foundation-only-source-import",JSON.stringify([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
 check("audit-import-exact-module",JSON.stringify([...a.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify([module]));
 for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("source-option-"+opt,s.includes("set_option "+opt));
 for(const opt of ["autoImplicit false","Elab.async false"])check("audit-option-"+opt,a.includes("set_option "+opt));
 check("no-unproved-or-native-tactic",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|^axiom\s|^opaque\s)/m.test(s));
 check("failed-grow-bound-helper-absent",!s.includes("growing_outer_at_most_ten"));
 check("source-print-order",JSON.stringify([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify(endpoints));
 check("audit-print-order",JSON.stringify([...a.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify(endpoints));
 check("source-prints-inside-namespace",s.lastIndexOf("#print axioms ")<s.lastIndexOf("end "+module));
 check("13-private-declarations",[...s.matchAll(/^private (?:def|theorem) /gm)].length===13);
 check("11-reused-private-declarations",reuse.helpers.length===11);
 const full_public_types={},full_expanded_types={},raw_public_types={},raw_expanded_types={},type_pins={};
 const args=[["p","L","f","e","ha","hL","hf","he","h0","h1","h2"],["k","W","f","e","d","hk","hcanon","hW","hf","he","h0","h1","h2"]];
 for(let i=0;i<2;i++){
  const fqn=endpoints[i],sp=sm[i][2],ap=am[i][1];
  raw_public_types[fqn]=sp;raw_expanded_types[fqn]=ap;
  full_public_types[fqn]=sp.trim();full_expanded_types[fqn]=ap.trim();
  type_pins[fqn]={raw_public:pin(sp),raw_audit:pin(ap),trimmed:pin(sp.trim()),argument_order:args[i]};
  check("public-order-"+i,sm[i][1]===names[i]);
  check("literal-raw-type-equality-"+i,sp===ap);
  check("trimmed-type-equality-"+i,sp.trim()===ap.trim());
  check("API-public-type-"+i,api.full_public_types[fqn]===sp.trim());
  check("API-expanded-type-"+i,api.full_expanded_types[fqn]===ap.trim());
  check("exact-audit-application-"+i,am[i][2]===fqn+" "+args[i].join(" "));
  check("API-argument-order-"+i,JSON.stringify(api.argument_order[fqn])===JSON.stringify(args[i]));
  check("API-argument-count-"+i,api.explicit_argument_counts[fqn]===args[i].length);
 }
 for(const helper of reuse.helpers){
  const body=decl(s,helper.name),d=decl(donors[helper.origin_git],helper.name);
  check("helper-origin-exact-"+helper.name,body===d);
  check("helper-document-exact-"+helper.name,body===helper.source);
 }
 check("accepted-donor-source-Git",pin(donors["30b64da8f1180753b607ff2920bc2bdbafcec73e"]).git_blob_sha1==="30b64da8f1180753b607ff2920bc2bdbafcec73e");
 check("accepted-donor-source-SHA",pin(donors["30b64da8f1180753b607ff2920bc2bdbafcec73e"]).sha256==="e58ce03fdf138956d33bbbb2b566eb2a5d787387949e7b0cc6f998d23ed8b62c");
 check("source-only-NG18-donor-Git",pin(donors["c79ab1144d61d61cee16d2f16ccd95a2093b2b91"]).git_blob_sha1==="c79ab1144d61d61cee16d2f16ccd95a2093b2b91");
 check("no-full-object-import",api.imports.length===1&&api.imports[0]==="P196.Foundations.LychrelDigitSums");
 check("own-native-pending",api.native_acceptance===false&&reuse.new_native_executions===0);
 check("local-width-guard",full_public_types[endpoints[0]].includes("(hL : 3 ≤ L)"));
 check("actual-width-guard",full_public_types[endpoints[1]].includes("(hW : 4 ≤ W)"));
 check("actual-positive-time-guard",full_public_types[endpoints[1]].includes("(hk : 0 < k)"));
 check("same-canonical-predecessor",full_public_types[endpoints[1]].includes("Canonical (orbit 196 (k-1)) a L"));
 check("full-actual-column-join",full_public_types[endpoints[1]].includes("∀ i : Nat, i < W →\n        nextColumns (columnSum a L) L i = columnSum d W i"));
 check("actual-growth-width",full_public_types[endpoints[1]].includes("carry (columnSum a L) L = 1 ∧ L+1 = W"));
 check("actual-two-cut-lists",full_public_types[endpoints[1]].includes("= [0,1,1,v]")&&full_public_types[endpoints[1]].includes("= [1,1,v,w]"));
 check("low2-direct-transition-equality",s.includes("rw [hp1,hl1] at ht\n    exact ht"));
 check("low3-direct-transition-composition",s.includes("rw [hl2] at ht\n    exact ht.trans hdiv"));
 check("actual-reflection-width-bound",s.includes("have hs := columnSum_symmetric d W 1")&&s.includes("rw [hi,h1,h2] at hs"));
 return {checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,endpoints,module,full_public_types,full_expanded_types,raw_public_types,raw_expanded_types,type_pins};
}
