"use strict";
function checkSource(input,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const s=input.source,a=input.audit,p=input.partial,api=input.api;
 const ns="P196.Actual196NongrowthAdjacency.NineFourteenTenTwelveReturnFrontier";
 const names=["actual196_nine_fourteen_ten_twelve_return_frontier","actual196_nine_fourteen_ten_twelve_width_lower"],args=["k","W","d","hcanon","hW","h0","h1","h2","h3"];
 function decls(t){const ms=[...t.matchAll(/^(?:private )?(?:def|theorem|lemma) ([A-Za-z0-9_]+)\b/gm)],o={};for(let j=0;j<ms.length;j++){let e=j+1<ms.length?ms[j+1].index:t.indexOf("\nend ",ms[j].index);if(e<0)e=t.length;o[ms[j][1]]=t.slice(ms[j].index,e).trim();}return o;}
 const prior=decls(p),now=decls(s);
 add("actual source core commit",input.actual_core.sha===input.source_commit);
 add("actual source core tree",input.actual_core.tree.sha===input.source_tree);
 add("owned repair parent preserved",input.actual_core.parents[0].sha==="b85b3a66e56a421649748132e10585c31de71dd9");
 add("partial source identity",H(p).git_blob==="0e9a29bb3dc5a3846f87bed43cbbc99174e10935");
 add("complete source identity",H(s).git_blob==="dcbdbe0cbdc4ac5971b12ed8257f976600bd88e0");
 add("source namespace",s.includes("namespace "+ns+"\n")&&s.includes("\nend "+ns+"\n"));
 add("only Foundation import",eq([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
 add("no unproved declarations",!/\b(sorry|admit|axiom|unsafe|partial)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/#print axioms/g,"")));
 add("no executable finite-model assertion",!/\b(native_decide|run_tac|elab|macro)\b|#eval/.test(s));
 add("explicit elaboration controls",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(v=>s.includes("set_option "+v+"\n")));
 add("37 retained private declarations",Object.keys(prior).length===37);
 add("39 complete declarations",Object.keys(now).length===39);
 for(const n of Object.keys(prior))add("literal retained declaration "+n,prior[n]===now[n]&&prior[n].startsWith("private "));
 add("exact two public names",eq([...s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(m=>m[1]),names));
 add("numeric endpoint count",api.endpoint_count===2);
 add("complete endpoint list",eq(api.endpoints,names.map(n=>ns+"."+n)));
 add("source pin",eq(api.source_pin,H(s)));
 add("audit pin",eq(api.audit_pin,H(a)));

 let expectedAudit="import "+ns+"\n\nopen DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\n\n";
 for(const n of names){const fq=ns+"."+n,at=s.indexOf("theorem "+n),end=s.indexOf(":= by",at),raw=s.slice(at+("theorem "+n).length,end);
  add("raw API "+n,api.raw_public_types[fq]===raw&&api.raw_expanded_types[fq]===raw);
  add("trimmed API "+n,api.full_public_types[fq]===raw.trim()&&api.full_expanded_types[fq]===raw.trim());
  add("exact nine caller arguments "+n,eq(api.argument_order[fq],args)&&api.explicit_argument_counts[fq]===9&&api.audit_callers[fq]===fq+" "+args.join(" "));
  add("source axiom diagnostic "+n,s.split("#print axioms "+fq+"\n").length===2);
  expectedAudit+="example"+raw+":= by\n  exact "+fq+" "+args.join(" ")+"\n\n";
 }
 expectedAudit+=names.map(n=>"#print axioms "+ns+"."+n).join("\n")+"\n";
 add("whole imported full type audit",a===expectedAudit);
 const f=now[names[0]],w=now[names[1]];
 for(const [label,value]of Object.entries({
  target:"(h0 : columnSum d W 0 = 9) (h1 : columnSum d W 1 = 14)",
  target_tail:"(h2 : columnSum d W 2 = 10) (h3 : columnSum d W 3 = 12)",
  width:"8 ≤ W ∧ 0 < k ∧ (k-1) < k",
  first_clock:"Canonical (orbit 196 (k-1)) p L",
  first_join:"∀ i : Nat, i < W → nextColumns (columnSum p L) L i = columnSum d W i",
  second_clock:"Canonical (orbit 196 (k-2)) q W",
  second_join:"∀ i : Nat, i < W → nextColumns (columnSum q W) W i = columnSum p L i",
  third_clock:"Canonical (orbit 196 (k-3)) r M",
  third_join:"∀ i : Nat, i < W → nextColumns (columnSum r M) M i = columnSum q W i",
  strict_clocks:"3 ≤ k ∧ (k-2) < (k-1) ∧ (k-3) < (k-2)",
  first_ng:"[4,17,4,16]",second_ng:"[2,8,12,7]",third_ng:"[1,4,6,3]",
  third_ng_width:"M = W ∧ carry (columnSum r M) M = 0 ∧ 9 ≤ M",
  first_g:"[18,5+9*b,5+9*c,7+9*e]",
  third_g:"[11,6+9*b,6+9*c,1+9*e]",
  both_first_cases:"rcases hP with hngCase | hgCase",
  both_deep_cases:"rcases hR with ⟨hMW,_hngR,hM9,_rest⟩ | ⟨hplus,_hgR,hM7,_rest⟩",
  second_clock_rewrite:"have hclock2 : (k-1)-1 = k-2 := by omega",
  third_clock_rewrite:"have hclock3 : (k-2)-1 = k-3 := by omega"
 }))add("frontier "+label,f.includes(value));

 add("first growing bits and center compatibility",f.includes("(L = 7 → e = 1 ∧ f = c) ∧ (L = 8 → f = e)"));
 add("deep growing bits and center compatibility",f.includes("(M = 7 → e = 1 ∧ f = c) ∧ (M = 8 → f = e)"));
 add("width corollary uses frontier",w.includes("exact (actual196_nine_fourteen_ten_twelve_return_frontier\n    k W d hcanon hW h0 h1 h2 h3).1"));
 add("no false nongrowing width ten claim",!f.includes("10 ≤ M"));
 add("partial delta truthful",input.delta.partial_private_declaration_count===37&&input.delta.retained.every(r=>r.literal&&eq(r.before,H(prior[r.name]))&&eq(r.after,H(now[r.name]))));
 add("foundation object fixed",eq(input.dependency.accepted_foundation_object,{bytes:13922984,sha256:"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"}));
 add("only Foundation dependency",eq(input.dependency.imports,["P196.Foundations.LychrelDigitSums"]));
 add("no old fourth-two public substitution",input.dependency.older_fourth_two_public_theorem_invoked===false);
 add("status honest",input.status.status==="SOURCE_ONLY_UNCOMPILED"&&input.status.original196_status==="UNDECIDED"&&input.status.native_compilation==="PENDING");
 add("math chain remains source-only",input.chain.status==="SOURCE_ONLY_UNCOMPILED"&&input.chain.same_witnesses===true&&input.chain.complete_column_joins===true&&input.chain.scalar_census===false);
 return{schema:"p196-nine-fourteen-ten-twelve-author-checks-v1",checks,checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,status:"SOURCE_ONLY_NATIVE_PENDING",native_invocations:0,original_requests:0,actual_parser_invocations:0,scalar_census_invocations:0};
}
module.exports={checkSource};
