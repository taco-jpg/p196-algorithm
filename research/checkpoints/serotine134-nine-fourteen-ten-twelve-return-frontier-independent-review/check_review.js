function declarations(s){
 const matches=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)],result={};
 for(let i=0;i<matches.length;i++){const m=matches[i];let body=s.slice(m.index,i+1<matches.length?matches[i+1].index:undefined);const end=body.search(/\n(?:end |#print axioms )/);if(end>=0)body=body.slice(0,end);const doc=body.lastIndexOf("\n/--");if(doc>=0)body=body.slice(0,doc);result[m[3]]={name:m[3],private:!!m[1],kind:m[2],body:body.trimEnd()};}
 return result;
}
function rawType(d){const p=d.body.indexOf(":= by");if(p<0)throw Error("No theorem proof "+d.name);return d.body.slice(d.body.indexOf(d.name)+d.name.length,p);}
function explicitArgs(t){let i=0;const out=[];while(i<t.length){while(i<t.length&&/\s/.test(t[i]))i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("Unexpected binder");let j=i+1,n=1;while(j<t.length&&n){if(t[j]==="(")n++;if(t[j]===")")n--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
function auditExamples(s){const ms=[...s.matchAll(/^example(?=\s)/gm)];return ms.map((m,i)=>{let x=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined);x=x.split("\n#print ")[0];const p=x.indexOf(":= by");return{raw:x.slice(7,p),call:x.slice(p+5).trim().replace(/^exact\s+/,"")};});}

function checkReview(I,H){
 const out=[],check=(id,p)=>out.push({id,passed:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(id,s,p)=>{const q=H(s);for(const k of["bytes","sha256","git_blob"])check(id+"/"+k,q[k]===p[k]);},B=I.bodies;
 for(const[k,r]of Object.entries(I.references)){check("whole-input/"+k,typeof B[k]==="string");pin("input-pin/"+k,B[k],r);check("immutable-reference/"+k,r.kind==="complete-actual-git-metadata"?r.url.includes("/git/"):typeof r.commit==="string"&&/^[0-9a-f]{40}$/.test(r.commit)&&r.url.includes(r.commit)&&r.url.endsWith(r.path));}
 const S=B.source,U=B.audit,P=B.partial,A=JSON.parse(B.api),D=JSON.parse(B.delta),Dep=JSON.parse(B.dependency),MathDoc=JSON.parse(B.mathematics),St=JSON.parse(B.status),Ds=declarations(S),Dp=declarations(P),es=auditExamples(U);
 const meta=JSON.parse(B["core-meta"]),root=JSON.parse(B["core-tree"]),research=JSON.parse(B["research-tree"]),cps=JSON.parse(B["checkpoints-tree"]),packet=JSON.parse(B["packet-tree"]),sources=JSON.parse(B["sources-tree"]),checkpoint=JSON.parse(B["checkpoint-tree"]);
 const child=(t,n)=>t.tree.find(x=>x.path===n);
 check("actual-source-commit",meta.sha===I.source_commit&&meta.tree.sha===I.source_tree&&root.sha===I.source_tree);
 check("actual-research-path",child(root,"research").sha===research.sha);
 check("actual-checkpoints-path",child(research,"checkpoints").sha===cps.sha);
 check("actual-packet-path",child(cps,I.source_prefix.split("/").at(-1)).sha===packet.sha);
 check("actual-sources-path",child(packet,"sources").sha===sources.sha);
 check("actual-checkpoint-path",child(packet,"checkpoint").sha===checkpoint.sha);
 for(const [key,name]of [["api","API_BINDINGS.json"],["delta","COMPLETE_SOURCE_DELTA.json"],["dependency","DEPENDENCY_BINDING.json"],["mathematics","MATHEMATICAL_CHAIN.json"],["readme","README.md"],["status","SOURCE_STATUS.json"]]){const leaf=child(packet,name);check("actual-core-leaf/"+key,leaf?.type==="blob"&&leaf.sha===I.references[key].git_blob&&leaf.size===I.references[key].bytes);}
 for(const[key,name]of [["source","NineFourteenTenTwelveReturnFrontier.lean.txt"],["audit","ImportedAudit.lean.txt"]]){const leaf=child(sources,name);check("actual-source-leaf/"+key,leaf?.type==="blob"&&leaf.sha===I.references[key].git_blob&&leaf.size===I.references[key].bytes);}
 check("partial-current-leaf",child(checkpoint,"NineFourteenTenTwelveReturnFrontier.lean.txt").sha===I.references.partial.git_blob);
 check("source-imports",eq([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
 check("audit-import",eq([...U.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[I.module]));
 check("strict-options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>S.includes(x)));
 check("no-placeholder-or-new-axiom",!/^\s*(?:axiom|constant)\s|\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b/m.test(S));
 check("same-import-tactic-interface",!/\bby_contra\b|\blet\s+[A-Za-z_]/.test(S)&&!/\brw[^\n]*\n\s*decide\b/.test(S));
 check("39-current-declarations",Object.keys(Ds).length===39);
 check("37-private-declarations",Object.values(Ds).filter(x=>x.private).length===37&&Object.values(Dp).length===37&&Object.values(Dp).every(x=>x.private));
 check("two-public-endpoints",eq(Object.values(Ds).filter(x=>!x.private).map(x=>I.module+"."+x.name),A.endpoints)&&A.endpoints.length===2);
 check("partial-locator",D.partial_origin.commit===Dep.partial_source_origin.commit&&D.partial_origin.path===Dep.partial_source_origin.path&&D.partial_origin.git_blob===I.references.partial.git_blob);
 check("complete-retained-name-set",eq(D.retained.map(x=>x.name),Object.keys(Dp))&&D.partial_private_declaration_count===37);
 for(const row of D.retained){check("literal-private/"+row.name,Ds[row.name]?.body===Dp[row.name]?.body&&row.literal===true);check("before-after-private-pin/"+row.name,eq(H(Dp[row.name].body),row.before)&&eq(H(Ds[row.name].body),row.after));}
 check("partial-no-public-wrapper",Object.values(Dp).every(x=>x.private)&&D.added_public_endpoint_count===2&&eq(D.added_public_endpoints,A.endpoints));
 check("complete-source-pin",eq(H(S),D.whole_source_pin)&&eq(H(S),A.source_pin)&&eq(H(S),St.source_pin));
 check("original-current-audit-pin",eq(H(U),A.audit_pin)&&eq(H(U),St.audit_pin)&&I.audit_commit===I.source_commit);
 check("audit-example-count",es.length===2);
 const rawSizes=[3921,226],argNames=["k","W","d","hcanon","hW","h0","h1","h2","h3"];
 for(let i=0;i<2;i++){const full=A.endpoints[i],n=full.split(".").at(-1),raw=rawType(Ds[n]);check("public-type/"+i+"/raw",raw===A.raw_public_types[full]&&H(raw).bytes===rawSizes[i]);check("public-type/"+i+"/trim",raw.trim()===A.full_public_types[full]);check("audit-type/"+i+"/full",es[i].raw===raw&&es[i].raw===A.raw_expanded_types[full]&&es[i].raw.trim()===A.full_expanded_types[full]);check("arguments/"+i,eq(explicitArgs(raw),argNames)&&eq(A.argument_order[full],argNames)&&A.explicit_argument_counts[full]===9);check("audit-call/"+i,es[i].call===full+" "+argNames.join(" ")&&A.audit_callers[full]===es[i].call);}
 for(const name of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])check("complete-map-keys/"+name,eq(Object.keys(A[name]),A.endpoints));
 const prints=[...S.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),auditPrints=[...U.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);check("source-print-commands",eq(prints,A.endpoints));check("audit-print-commands",eq(auditPrints,A.endpoints));

 const has=(name,items)=>items.every(x=>Ds[name]?.body.includes(x));
 const anchors=[
 ["cell-equations","NgCell",["a = (x + lo) / 10","hi = (x + b) / 10","y + 10 * (a + hi) = 2 * x + lo + b"]],
 ["same-physical-cell","ng_cell",["folded_carry_transition p L i hfit","next_column_no_overflow p L i hfit","L-1-i = L-(i+1)"]],
 ["growing-delay-index","growing_emission",["i-1+1 = i","L-1-(i-1) = L-i","folded_delay_update","folded_emission_overflow"]],
 ["same-canonical-join","same_canonical_columns",["value_injective d e L","heq i hi","heq (L - 1 - i) hm"]],
 ["actual-predecessor-clock-width","actual_predecessor",["Canonical (orbit 196 (k-1)) a L","NormalizationBridge.canonical_admissible","representation_next","nextWidth (columnSum a L) L = W","same_canonical_columns","∀ i : Nat, i < W"]],
 ["positive-clock-from-canonical-width","actual_positive_clock",["canonical_clock_width_upper k W d hc","0 < k"]],
 ["growth-head9","growing_head_nine",["GrowingHead x a b 9","x = 18 ∧ a = 1"]],
 ["growth-second14","growing_fourteen_second",["b = (x+c)/10","(x+1)%10 + (18+b)%10 = 14","x = 5+9*b","rcases hb with rfl | rfl"]],
 ["growth-third10","growing_ten_third",["c = (x+d)/10","(x+b)%10 + (5+9*b+c)%10 = 10","x = 5+9*c","rcases hd with rfl | rfl"]],
 ["growth-fourth12","growing_twelve_after_five",["c = (x+d)/10","(x+b)%10+(5+9*b+c)%10 = 12","x = 7+9*c","rcases hd with rfl | rfl"]],
 ["growth-second8","growing_eight_second",["b = (x+c)/10","(x+1)%10 + (11+b)%10 = 8","x = 6+9*b"]],
 ["growth-third12","growing_twelve_after_six",["c = (x+d)/10","(x+b)%10 + (6+9*b+c)%10 = 12","x = 6+9*c"]],
 ["growth-fourth7","growing_seven_after_six",["c = (x+d)/10","(x+b)%10+(6+9*b+c)%10 = 7","x = 1+9*c"]],
 ["low-carry-affine-range","affine_low_carry",["1 ≤ r","r ≤ 8","b ≤ 1","c ≤ 1","(r+9*b+c)/10 = b"]],
 ["zero-zero-cell","ng_zero_zero",["NgCell x 0 0 y a b","x = y/2 ∧ a = 0 ∧ b = y%2"]],
 ["NG-cell14","ng_0_1_14",["NgCell x 0 1 14 a b","x = 17 ∧ a = 1 ∧ b = 0"]],
 ["NG-returned-third","ng_returned_third",["v ≤ 1","NgCell x 1 0 (1+9*v) a b","x = 4*v ∧ a = 0 ∧ b = v"]],
 ["NG-cell4","ng_0_1_4",["NgCell x 0 1 4 a b","x = 12 ∧ a = 1 ∧ b = 0"]],
 ["NG-cell12","ng_zero_one_twelve",["NgCell x 0 1 12 a b","x = 16 ∧ a = 1 ∧ b = 0"]],
 ["NG-cell16","ng_one_zero_sixteen",["NgCell x 1 0 16 a b","x = 7 ∧ a = 0 ∧ b = 1"]],
 ["reflection-width4-6","four_prefix_width_seven",["p 0 ≠ p 3","p 1 ≠ p 3","p 2 ≠ p 3","L = 4 ∨ L = 5 ∨ L = 6","ha.2.2.2.1 0","ha.2.2.2.1 1","ha.2.2.2.1 2"]],
 ["NG-width7-parity8-overlap","one_four_six_three_width_nine",["p 3 = 3","carry p 4 = 0","carry p (L-4) = 1","9 ≤ L","L = 7 ∨ L = 8","ha.2.2.2.2 3","change carry p 4 = 1 at hh4"]],
 ["growth417-exclusion","growing_four_seventeen_impossible",["nextColumns p L 0 = 4","nextColumns p L 1 = 17","growing_head_four","Nat.mod_lt (p 1 + 1)"]],
 ["forced-NG-same-witness","actual_four_seventeen_four_sixteen_ng_predecessor",["actual_predecessor k W d hk hcanon hW","by_cases hzero : carry (columnSum p L) L = 0","False.elim (growing_four_seventeen_impossible","simpa only [nextWidth,if_pos hng] using hnext","subst L","hjoin"]]
 ];
 for(const[id,name,items]of anchors)check("proof-obligation/"+id,has(name,items));
 const ngProfiles=[
 ["nongrowing_nine_fourteen_ten_twelve",["p 0 = 4 ∧ p 1 = 17 ∧ p 2 = 4 ∧ p 3 = 16","carry p 1 = 0 ∧ carry p 2 = 1 ∧ carry p 3 = 0 ∧ carry p 4 = 1","carry p (L-1) = 1 ∧ carry p (L-2) = 0 ∧ carry p (L-3) = 1 ∧ carry p (L-4) = 0","ng_cell p L 3 0 1 12"]],
 ["nongrowing_four_seventeen_four_sixteen",["p 0 = 2 ∧ p 1 = 8 ∧ p 2 = 12 ∧ p 3 = 7","carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1 ∧ carry p 4 = 0","carry p (L-1) = 0 ∧ carry p (L-2) = 1 ∧ carry p (L-3) = 0 ∧ carry p (L-4) = 1","ng_cell p L 3 1 0 16"]],
 ["nongrowing_two_eight_twelve_seven",["p 0 = 1 ∧ p 1 = 4 ∧ p 2 = 6 ∧ p 3 = 3","carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 0 ∧ carry p 4 = 0","carry p (L-1) = 0 ∧ carry p (L-2) = 0 ∧ carry p (L-3) = 0 ∧ carry p (L-4) = 1","ng_cell p L 3 0 0 7"]]
 ];
 for(const[n,a]of ngProfiles)check("exact-NG-profile/"+n,has(n,a));
 for(const [name,prefix,r]of [["growing_nine_fourteen_ten_twelve","[18,5+9*b,5+9*c,7+9*e]","7"],["growing_two_eight_twelve_seven","[11,6+9*b,6+9*c,1+9*e]","1"]]){
  check("growing-profile/"+name,has(name,["7 ≤ L ∧ ∃ b c e f : Nat","b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1",prefix,"= [0,1,b,c,e]","= [1,b,c,e,f]"]));
  check("growing-boundaries/"+name,has(name,["(L = 7 → e = 1 ∧ f = c) ∧ (L = 8 → f = e)","ha.2.2.2.2 3","L-4 = 3","exact hl3","L-4 = 4","exact hl4"]));
  check("same-carry-ports/"+name,has(name,["high_transition p L 1","high_transition p L 2","high_transition p L 3","affine_low_carry "+r+" (carry p (L-3)) (carry p (L-2))"]));
 }

 check("first-incoming-exhaustive",has("actual_nine_fourteen_ten_twelve_incoming",["by_cases hng : carry (columnSum p L) L = 0","nongrowing_nine_fourteen_ten_twelve","growing_nine_fourteen_ten_twelve","Or.inl","Or.inr","(hjoin 3 (by omega)).trans h3"]));
 check("nested-incoming-exhaustive",has("actual_two_eight_twelve_seven_incoming",["by_cases hng : carry (columnSum p L) L = 0","nongrowing_two_eight_twelve_seven","one_four_six_three_width_nine","growing_two_eight_twelve_seven","Or.inl","Or.inr"]));
 const main=Ds.actual196_nine_fourteen_ten_twelve_return_frontier,raw=rawType(main);
 check("same-actual-clock-witnesses",["Canonical (orbit 196 (k-1)) p L","Canonical (orbit 196 (k-2)) q W","Canonical (orbit 196 (k-3)) r M","Admissible L (columnSum p L)","Admissible W (columnSum q W)","Admissible M (columnSum r M)"].every(x=>raw.includes(x)));
 check("three-complete-column-joins",raw.includes("nextColumns (columnSum p L) L i = columnSum d W i")&&raw.includes("nextColumns (columnSum q W) W i = columnSum p L i")&&raw.includes("nextColumns (columnSum r M) M i = columnSum q W i"));
 check("exact-nongrowing-public-rows",["= [4,17,4,16]","= [2,8,12,7]","= [1,4,6,3]","= [0,1,0,1,0]","= [0,0,1,0,1]","= [0,0,0,0,1]"].every(x=>raw.includes(x)));
 check("both-growing-public-families",raw.includes("= [18,5+9*b,5+9*c,7+9*e]")&&raw.includes("= [11,6+9*b,6+9*c,1+9*e]")&&raw.split("∃ b c e f : Nat").length-1===2);
 check("all-short-width-correlations",["(M = 7 → e = 1 ∧ f = c) ∧ (M = 8 → f = e)","(L = 7 → e = 1 ∧ f = c) ∧ (L = 8 → f = e)"].every(x=>raw.includes(x)));
 check("full-width-relations",["L = W ∧ carry","L+1 = W ∧ carry","M = W ∧ carry","M+1 = W ∧ carry","9 ≤ M","7 ≤ M","7 ≤ L"].every(x=>raw.includes(x)));
 check("strict-original-clocks",raw.includes("8 ≤ W ∧ 0 < k ∧ (k-1) < k")&&raw.includes("3 ≤ k ∧ (k-2) < (k-1) ∧ (k-3) < (k-2)"));
 check("same-predecessor-main-assembly",has(main.name,["actual_nine_fourteen_ten_twelve_incoming k W d hcanon hW h0 h1 h2 h3","rcases hP with hngCase | hgCase","actual_four_seventeen_four_sixteen_ng_predecessor","(k-1) W p hcanP hW","actual_two_eight_twelve_seven_incoming","(k-2) W q hcanQ hW"]));
 check("clock-normalizations",has(main.name,["(k-1)-1 = k-2","rw [hclock2] at hcanQ","(k-2)-1 = k-3","rw [hclock3] at hcanR"]));
 check("retained-first-growing-payload",has(main.name,["Or.inr hgCase","p,L,hcanP,haP,hLP,hnextP,hjoinP"]));
 check("retained-nested-alternatives",has(main.name,["hcanR,haR,hMR,hnextR,hjoinR,hR","hpreQ,hlowQ,hhighQ","hngP,hpreP,hlowP,hhighP"]));
 check("width-eight-complete-case-proof",has(main.name,["rcases hR with ⟨hMW,_hngR,hM9,_rest⟩ | ⟨hplus,_hgR,hM7,_rest⟩ <;> omega","rcases hgCase with ⟨hplus,_hgP,hL7,_rest⟩"]));
 check("width-public-corollary",has("actual196_nine_fourteen_ten_twelve_width_lower",["8 ≤ W","actual196_nine_fourteen_ten_twelve_return_frontier","k W d hcanon hW h0 h1 h2 h3).1"]));
 check("no-stronger-width-ten-overclaim",!raw.includes("10 ≤ W")&&!raw.includes("10 ≤ M"));

 check("documentary-top-level-branches",MathDoc.branches.length===2&&MathDoc.branches[0].kind==="first growing"&&MathDoc.branches[1].kind==="first nongrowing");
 check("documentary-nested-branches",MathDoc.branches[1].next.alternatives.length===2&&eq(MathDoc.branches[1].next.prefix,[2,8,12,7])&&eq(MathDoc.branches[1].next.alternatives[0].prefix,[1,4,6,3]));
 check("documentary-widths",MathDoc.target.conclusion_width_lower===8&&MathDoc.branches[0].width_lower===7&&MathDoc.branches[1].next.alternatives[0].width_lower===9&&MathDoc.branches[1].next.alternatives[1].width_lower===7);
 check("direct-import-binding",eq(Dep.imports,["P196.Foundations.LychrelDigitSums"])&&Dep.older_fourth_two_public_theorem_invoked===false&&Dep.complementary_lane.dependency===false);
 const accepted=JSON.parse(B["accepted-result"]),foundation="P196.Foundations.LychrelDigitSums";
 const bindings=accepted.accepted_authority.flatMap(x=>x.original_stage_records.map(t=>t.direct_dependency_bindings[foundation]));
 check("accepted-foundation-object-metadata",bindings.length===6&&bindings.every(x=>eq(x,Dep.accepted_foundation_object))&&Dep.accepted_foundation_object.bytes===13922984&&Dep.accepted_foundation_object.sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4");
 check("formal-metadata-locator",Dep.accepted_object_record.commit===I.references["accepted-result"].commit&&Dep.accepted_object_record.path===I.references["accepted-result"].path);
 check("source-native-pending",St.status==="SOURCE_ONLY_UNCOMPILED"&&St.native_compilation==="PENDING"&&St.public_endpoints===2&&Dep.native_pending===true);
 check("explicit-nonclaims",St.original196_status==="UNDECIDED"&&MathDoc.nonclaims.some(x=>x.includes("No occurrence"))&&MathDoc.nonclaims.some(x=>x.includes("No global cycle")));
 check("no-census-claim",St.new_scalar_census===false&&MathDoc.scalar_census===false);
 for(const k of ["original_requests","original_log_reads","parser_invocations","native_executions","scalar_census_replays","new_scalar_census","ref_mutations","workflow_mutations","reviewer_source_edits"])check("review-execution-boundary/"+k,I[k]===0);
 return{schema:"p196-nine-fourteen-ten-twelve-independent-checks-v1",source_commit:I.source_commit,checks_passed:out.filter(x=>x.passed).length,checks_failed:out.filter(x=>!x.passed).length,checks:out};
}
