
function checkTenFourReturnReview(I,B,H){
 const checks=[],ok=(id,v)=>checks.push({id,pass:!!v});
 const canon=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(canon):Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]))):v,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]),flat=s=>s.replace(/\s+/g," ").trim();
 const declarations=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_']+)/gm)];return ms.map((m,i)=>{let end=ms[i+1]?.index??s.indexOf("\nend ",m.index);if(end<0)end=s.length;const body=s.slice(m.index,end).replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd();return{name:m[3],kind:m[2],private:!!m[1],body};});};
 const raw=(s,n)=>{const m=new RegExp("^theorem "+n+"\\b","m").exec(s);if(!m)throw Error("missing public "+n);const at=m.index+m[0].length;return s.slice(at,s.indexOf(":=",at));};
 const args=s=>{let p=0,out=[];while(p<s.length){while(/\s/.test(s[p]||"")&&p<s.length)p++;if(s[p]!=="(")break;const from=++p;let depth=1;for(;p<s.length&&depth;p++){if(s[p]==="(")depth++;if(s[p]===")")depth--;}if(depth)throw Error("binder");const v=s.slice(from,p-1);out.push(...v.slice(0,v.indexOf(":")).trim().split(/\s+/));}return out;};
 const J=k=>JSON.parse(B[k]),M=k=>JSON.parse(I.custody[k].body),source=B.source,audit=B.audit,A=J("api"),D=J("dependencies"),decl=declarations(source),byName=Object.fromEntries(decl.map(x=>[x.name,x])),block=n=>flat(byName[n].body);
 for(const[k,r]of Object.entries(I.references))ok("complete-ordinary-reference:"+k,pin(H(B[k]),r));
 for(const[k,r]of Object.entries(I.custody))ok("complete-saved-metadata:"+k,pin(H(r.body),r.pin));
 const core=M("core_meta"),author=M("author_meta"),final=M("final_meta");
 ok("actual-source-core",core.sha===I.reviewed_commit&&core.tree.sha==="bd1e070d3669e0ec448ea8b0cf74e9c9c4c68d88");
 ok("sole-source-parent",eq(core.parents.map(x=>x.sha),["7b7b86f432be608abbe6e964b0de723dd9fac333"]));
 ok("sole-author-parent",author.sha===I.author_commit&&eq(author.parents.map(x=>x.sha),[core.sha]));
 ok("sole-final-parent",final.sha===I.author_final&&eq(final.parents.map(x=>x.sha),[author.sha]));
 ok("author-eight-additions",M("author_delta").files.length===8&&M("author_delta").files.every(x=>x.status==="added"));
 ok("receipt-only-final",M("final_delta").files.length===1&&M("final_delta").files[0].status==="added"&&M("final_delta").files[0].filename.endsWith("/PUBLICATION_READBACK.json"));
 for(const kind of ["source","audit"]){const origin=I[kind+"_origin"],name=origin.path.split("/").at(-1),cl=M("source_tree").tree.find(x=>x.path===name),fl=M("final_sources").find(x=>x.name===name);ok("actual-pair-leaves:"+kind,origin.commit===core.sha&&cl?.mode==="100644"&&cl.sha===origin.git_blob&&cl.size===origin.bytes&&fl?.sha===origin.git_blob&&fl.size===origin.bytes&&pin(H(B[kind]),origin));}
 const binding=J("author:CURRENT_BINDING.json"),receipt=J("author:PUBLICATION_READBACK.json"),ai=J("author:AUTHOR_INPUTS.json"),authorChecks=J("author:AUTHOR_CHECKS.json");
 ok("source-binding-current",binding.source_core===core.sha&&binding.source_core_tree===core.tree.sha&&binding.module===I.module&&binding.native_acceptance===false);
 ok("author-source-pair-literal",ai.source===source&&ai.audit===audit&&eq(ai.api,A));
 ok("author-receipt-current",eq(receipt.source_core,core)&&eq(receipt.author_commit,author)&&receipt.source_changed_after_core===false&&receipt.audit_changed_after_core===false&&receipt.native_acceptance===false);
 ok("author-evidence-separated",binding.source_api_checks===74&&binding.literal_origin_checks===21&&binding.new_scalar_checks===9&&binding.failures===0&&I.operations.author_checker_executions===0&&I.operations.retained_scalar_census_executions===0);
 ok("exact-source-module",source.includes("namespace "+I.module+"\n")&&source.includes("\nend "+I.module+"\n"));
 ok("exact-two-accepted-imports",eq([...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),D.direct_imports.map(x=>x.module))&&D.direct_imports.length===2);
 ok("one-imported-audit",eq([...audit.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[I.module]));
 ok("all27-declarations",decl.length===27&&decl.filter(x=>x.private).length===24&&decl.filter(x=>!x.private).length===3);
 ok("strict-source-options",source.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000"));
 ok("strict-audit-options",audit.includes("set_option autoImplicit false\nset_option Elab.async false"));
 const proofText=source.replace(/\/-[\s\S]*?-\//g,"");
 ok("no-admission-or-execution-shortcut",!/\b(sorry|admit|unsafe|partial|native_decide)\b|^\s*(axiom|opaque|#eval|#reduce|run_cmd)\b/m.test(proofText));
 const endpoints=Object.keys(A.raw_public_types),ex=[...audit.matchAll(/^example\b/gm)];
 ok("three-complete-public-APIs",endpoints.length===3&&ex.length===3&&A.full_type_count===3&&A.full_endpoint_count===3&&A.explicit_imported_types===3);
 for(let i=0;i<endpoints.length;i++){const ep=endpoints[i],rt=raw(source,ep.slice(I.module.length+1)),start=ex[i].index+ex[i][0].length,ra=audit.slice(start,audit.indexOf(":=",start)),order=args(rt);
  for(const[key,value]of [["raw_public_types",rt],["raw_expanded_types",ra],["full_public_types",rt.trim()],["full_expanded_types",ra.trim()]])ok("complete-type-map:"+i+":"+key,A[key][ep]===value);
  ok("raw-source-audit-byte-equality:"+i,rt===ra&&H(rt).bytes===[198,212,220][i]);
  ok("explicit-caller-contract:"+i,eq(order,A.argument_order[ep])&&order.length===A.explicit_argument_counts[ep]&&order.length===[7,8,9][i]&&flat(audit).includes("exact "+ep+" "+order.join(" ")));
 }
 ok("three-source-axiom-commands",eq([...source.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),endpoints));
 ok("three-audit-axiom-commands",eq([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),endpoints));
 ok("17-literal-private-donors",D.literal_helper_count===17&&D.literal_helpers.length===17&&I.helper_bindings.length===17);
 for(const row of I.helper_bindings){const candidate=byName[row.name],donor=declarations(B["donor:"+row.origin]).find(x=>x.name===row.name);ok("literal-private-helper:"+row.name,candidate?.private===true&&donor?.private===true&&candidate.body===donor.body&&pin(H(candidate.body),row.pin)&&row.imported===false&&row.new_mathematical_credit===false);}
 for(const task of ["Task33","Task26","Task25","Task29"]){const r=J("donor_review:"+task),s=I.donor_sources[task];ok("genuine-donor-scope:"+task,r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.native_acceptance===false&&r.source.commit===s.commit&&r.source.git_blob===s.git_blob&&pin(H(B["donor:"+task]),s));}
 for(let i=0;i<D.direct_imports.length;i++){const d=D.direct_imports[i],key=i?"prefix_obstruction":"foundation";ok("accepted-direct-interface:"+d.module,d.ref===I.references[key].commit&&d.path===I.references[key].path&&pin(H(B[key]),d.hash));}
 ok("exact-NgCell-equations",block("NgCell").includes("a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧ y + 10 * (a + hi) = 2 * x + lo + b"));
 ok("exact-growing-delayed-emission",block("growing_emission").includes("(p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10"));
 ok("actual-predecessor-canonical-clock",block("actual_predecessor").includes("Canonical (orbit 196 (k-1)) a L")&&block("actual_predecessor").includes("Admissible L (columnSum a L) ∧ 4 ≤ L")&&block("actual_predecessor").includes("nextWidth (columnSum a L) L = W"));
 ok("actual-predecessor-full-column-join",block("actual_predecessor").includes("∀ i : Nat, i < W → nextColumns (columnSum a L) L i = columnSum d W i")&&block("actual_predecessor").includes("same_canonical_columns (step (orbit 196 k)) d f"));
 ok("canonical-value-width-transport",block("same_canonical_columns").includes("value_injective")&&block("actual_predecessor").includes("decimalLength_of_canonical")&&block("canonical_clock_width_upper").includes("numeric196_width_bounds k"));
 ok("positive-clock-without-extra-caller",block("canonical_clock_width_upper").includes("2*W ≤ k+7")&&block("actual_positive_clock").includes("(_hW : 5 ≤ W) : 0 < k")&&block("actual_positive_clock").includes("canonical_clock_width_upper k W d hc"));
 const sc=block("one_five_eleven_third_scalar");
 ok("third-scalar-retains-all-input-bounds",sc.includes("(_hx : x ≤ 18)")&&sc.includes("(ha : a ≤ 1) (hb : b ≤ 1) (_hc : c ≤ 1)")&&sc.includes("(_hback : b = (x+c)/10)")&&sc.includes("(_hemit : 11 = (x+a)%10+(4+9*a+b)%10)"));
 ok("third-scalar-complete-binary-split",sc.includes("a = 0 ∨ a = 1")&&sc.includes("b = 0 ∨ b = 1")&&sc.includes("rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;> omega")&&sc.includes("x = 7+9*b"));
 const cap=block("incoming_one_five_eleven_fourth_le_seventeen");
 ok("cap-forces-growing-from-outer-one",cap.includes("by_cases hng : carry p L = 0")&&cap.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two p L ha hng")&&cap.includes("have hg : carry p L = 1"));
 ok("cap-same-three-reflected-carries",cap.includes("let a := carry p (L-1)")&&cap.includes("let b := carry p (L-2)")&&cap.includes("let c := carry p (L-3)"));
 ok("cap-same-second-column-and-low-carry",cap.includes("one_five_second_scalar (p 1) a b hx1 hab hbb hback1 he1")&&cap.includes("have hl2 : carry p 2 = a")&&cap.includes("rw [hp1,hl1]"));
 ok("cap-same-third-inputs",cap.includes("one_five_eleven_third_scalar (p 2) a b c hx2 hab hbb hcb hback2 he2"));
 ok("cap-fourth-inclusive-bound",cap.includes("Nat.mod_lt (p 3+carry p 3)")&&cap.includes("(7+9*b+c)%10 ≤ 8")&&cap.includes("nextColumns p L 3 ≤ 17"));
 const lift=block("actual196_one_five_eleven_fourth_le_seventeen");
 ok("actual-cap-selects-same-predecessor",lift.includes("actual_positive_clock k W d hcanon hW")&&lift.includes("actual_predecessor k W d hk hcanon hW")&&lift.includes("incoming_one_five_eleven_fourth_le_seventeen (columnSum p L) L ha hL"));
 ok("actual-cap-four-column-transport",[0,1,2].every(i=>lift.includes("((hjoin "+i+" (by omega)).trans h"+i+")"))&&lift.includes("rw [hjoin 3 (by omega)] at hcap"));
 const growth=block("ten_four_seventeen_forces_nongrowing");
 ok("first-growth-exclusion-no-fourth-premise",!growth.includes("h3")&&growth.includes("(h2 : nextColumns p L 2 = 17) : carry p L = 0"));
 ok("first-growing-head-exact",growth.includes("have hp0 : p 0 = 9")&&growth.includes("have hl1 : carry p 1 = 0")&&growth.includes("have hh1 : carry p (L-1) = 1"));
 ok("first-growing-second-exact",growth.includes("growing_ten_four_second_scalar (p 1) a hx1 hab hback1 he1'")&&growth.includes("have hl2 : carry p 2 = 1"));
 ok("first-growing-third-contradiction",growth.includes("rw [h2,hp1,hl2] at he2")&&growth.includes("Nat.mod_lt (p 2+1)")&&growth.includes("(14+a)%10 ≤ 5"));
 const profiles=[
 {name:"incoming_ten_four_seventeen_ten_profile",values:[5,2,8,15],force:"ten_four_seventeen_forces_nongrowing p L ha _hL h0 h1 h2",cells:["ng_cell p L 0 0 0 10","ng_cell p L 1 0 0 4","ng_cell p L 2 0 0 17","ng_cell p L 3 0 1 10"]},
 {name:"incoming_five_two_eight_fifteen_profile",values:[2,11,3,17],force:"five_two_forces_nongrowing p L ha _hL h0 h1",cells:["ng_cell p L 0 0 0 5","ng_cell p L 1 0 1 2","ng_cell p L 2 1 0 8","ng_cell p L 3 0 1 15"]},
 {name:"incoming_two_eleven_three_seventeen_profile",values:[1,5,11,18],force:"two_eleven_small_third_forces_nongrowing p L 3 ha _hL (by decide) h0 h1 h2",cells:["ng_cell p L 0 0 0 2","ng_cell p L 1 0 0 11","ng_cell p L 2 0 1 3","ng_cell p L 3 1 1 17"]}
 ];
 for(const p of profiles){const s=block(p.name);ok("nongrowing-force:"+p.name,s.includes(p.force));ok("exact-four-column-conclusion:"+p.name,s.includes("carry p L = 0 ∧ "+p.values.map((v,i)=>"p "+i+" = "+v).join(" ∧ ")));for(const cell of p.cells)ok("same-carry-cell:"+cell,s.includes(cell));ok("physical-width-four:"+p.name,s.includes("(_hL : 4 ≤ L)")&&s.includes("(ha : Admissible L p)"));}
 const wrappers=[
 {name:"actual196_two_eleven_three_seventeen_impossible",profile:profiles[2].name,next:"actual196_one_five_eleven_fourth_le_seventeen"},
 {name:"actual196_five_two_eight_fifteen_impossible",profile:profiles[1].name,next:"actual196_two_eleven_three_seventeen_impossible"},
 {name:"actual196_ten_four_seventeen_ten_impossible",profile:profiles[0].name,next:"actual196_five_two_eight_fifteen_impossible"}
 ];
 for(const w of wrappers){const s=block(w.name);
  ok("actual-same-clock-selection:"+w.name,s.includes("actual_positive_clock k W d hcanon hW")&&s.includes("actual_predecessor k W d hk hcanon hW")&&s.includes("⟨p,L,hcanP,ha,hL,hnext,hjoin⟩"));
  ok("actual-same-four-column-profile:"+w.name,s.includes(w.profile+" (columnSum p L) L ha hL")&&[0,1,2,3].every(i=>s.includes("((hjoin "+i+" (by omega)).trans h"+i+")")));
  ok("actual-width-preserved:"+w.name,s.includes("have hLW : L = W")&&s.includes("simpa only [nextWidth,if_pos hng] using hnext")&&s.includes("subst L"));
  ok("same-next-history-call:"+w.name,s.includes(w.next+" (k-1) W p hcanP hW hp0 hp1 hp2"));
 }
 ok("terminal-eighteen-versus-seventeen",block(wrappers[0].name).includes("have hcap := actual196_one_five_eleven_fourth_le_seventeen")&&block(wrappers[0].name).endsWith("omega")&&block(profiles[2].name).includes("p 3 = 18"));
 ok("not-a-local-seed-or-global-resolution",!source.includes("orbit 7436")&&!/\bP196\s*:=|theorem\s+(p196|P196)\b/.test(source)&&J("source_status").native_acceptance===false);
 return{schema:"p196-independent-source-api-checks-v1",reviewed_commit:I.reviewed_commit,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,qualification:"Full mathematical/source/API inspection with reproducible byte, interface, donor and exact proof-obligation binding checks. No author scalar suite, census, Lean compiler or native verifier was executed."};
}
