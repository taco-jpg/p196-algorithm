function verifyTenNineOneSource(I,U,G,declarations,binderNames){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"}),pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const S=I.source,A=I.audit,ds=declarations(S),pub=ds.filter(x=>x.kind==="theorem"&&!x.private),e=[...A.matchAll(/(?:^|\n)example([\s\S]*?):=/g)];
 check("Foundation-only import",eq([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 check("strict source options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false")&&S.includes("set_option maxRecDepth 100000")&&S.includes("set_option maxHeartbeats 4000000"));
 check("no source placeholders or unchecked execution",!/\b(sorry|admit|native_decide|unsafe|run_tac)\b/.test(S)&&!/(?:^|\n)\s*(axiom|opaque)\s/.test(S));
 check("exactly17 declarations",ds.length===17);
 check("twelve literal donors",I.donors.length===12);
 for(const d of I.donors)check("exact donor "+d.name,ds.find(x=>x.name===d.name)?.text===d.text);
 for(const [key,f]of Object.entries(I.donor_sources))check("authenticated cached donor source "+key,pin(f.content).git_blob===f.sha);
 for(const d of I.donors){const origin=Object.values(I.donor_sources).find(f=>f.sha===d.origin.git_blob);check("actual origin declaration "+d.name,!!origin&&origin.commit===d.origin.commit&&origin.path===d.origin.path&&declarations(origin.content).find(x=>x.name===d.name)?.text===d.text);}

 check("one complete public theorem",pub.length===1&&pub[0].name==="actual196_ten_nine_one_incoming_profile");
 check("one complete expanded audit",e.length===1&&e[0][1]===pub[0].raw_type);
 const endpoint=I.config.module+"."+pub[0].name,args=binderNames(pub[0].raw_type),type=pub[0].raw_type;
 check("nine actual callers",eq(args,["k","W","d","hk","hcanon","hW","h0","h1","h2"]));
 check("literal full audit application",A.replace(/\s+/g," ").includes(endpoint+" "+args.join(" ")));
 check("paired source/audit exact FQN commands",eq([...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[endpoint])&&eq([...A.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[endpoint]));
 check("source command inside namespace",S.lastIndexOf("#print axioms ")<S.lastIndexOf("end "+I.config.module));
 check("exact actual current row premises",type.includes("(hk : 0 < k)")&&type.includes("Canonical (orbit 196 k) d W")&&type.includes("(hW : 4 ≤ W)")&&type.includes("columnSum d W 0 = 10")&&type.includes("columnSum d W 1 = 9")&&type.includes("columnSum d W 2 = 1"));
 check("same original predecessor",type.includes("Canonical (orbit 196 (k-1)) a L")&&S.includes("actual_predecessor k W d hk hcanon hW5"));
 check("full joined output width and columns",type.includes("nextWidth (columnSum a L) L = W")&&type.includes("∀ i : Nat, i < W →")&&type.includes("nextColumns (columnSum a L) L i = columnSum d W i"));
 check("both target and predecessor width six",type.includes("6 ≤ W ∧")&&type.includes("Admissible L (columnSum a L) ∧ 6 ≤ L"));
 check("both clocks and widths retained",type.includes("carry (columnSum a L) L = 0 ∧ L = W")&&type.includes("carry (columnSum a L) L = 1 ∧ L+1 = W"));
 check("both exact predecessor prefixes",type.includes("= [5,4,10]")&&type.includes("= [9,9,11]"));
 check("common actual low cuts retained twice",(type.match(/= \[0,0,0,1\]/g)||[]).length===2);
 check("both actual reflected cut profiles",type.includes("= [0,0,1,1]")&&type.includes("= [1,1,1,h]"));
 check("growth actual free bit and width collision",type.includes("∃ h : Nat, h ≤ 1")&&type.includes("(L = 6 → h = 1)")&&S.includes("carry (columnSum a L) (L-3),hh3")&&S.includes("have hcollision : L = 6 → carry (columnSum a L) (L-3) = 1"));
 check("current width4 reflection",S.includes("by_cases hfour : W = 4")&&S.includes("columnSum_symmetric d W 1")&&S.includes("rw [hi,h1,h2] at hs"));
 check("current width5 odd center",S.includes("by_cases hfive : W = 5")&&S.includes("hcur.2.2.2.2 2")&&S.includes("rw [h2] at heven"));
 check("growth width5 odd predecessor center",S.includes("by_cases hfive : L = 5")&&S.includes("ha.2.2.2.2 2")&&S.includes("rw [hp2] at heven"));
 check("growth width6 shared-cut identity",S.includes("have hi : L-3 = 3 := by omega\n      rw [hi]\n      exact hl3"));
 check("new scalar successful conjunction explicit",ds.find(x=>x.name==="growing_nine_after_nine").text.includes("exact ⟨hx9,hh1⟩"));
 check("only two new scalar declarations",I.new_scalar_names.length===2&&I.new_scalar_names.every(n=>ds.some(x=>x.name===n&&x.private)));
 check("no uncompiled preceding chain assumption",I.config.direct_dependencies.length===1&&I.config.direct_dependencies[0]==="P196.Foundations.LychrelDigitSums"&&!S.includes("SixteenNine")&&!S.includes("OneZeroEleven"));
 check("bounded occupancy checks completed",I.occupancy.comment_count===137&&I.occupancy.named_results===0&&I.occupancy.endpoint_results===0&&I.occupancy.exact_matching_endpoint_found===false);
 return{schema:"p196-ten-nine-one-author-static-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,source:pin(S),audit:pin(A),module:I.config.module,endpoints:[endpoint],type_raw:type,type_trimmed:type.trim(),expanded_type_raw:e[0][1],callers:args,caller_count:args.length,raw_audit_equal:true,donor_count:I.donors.length,new_scalar_names:I.new_scalar_names,source_only:true,independent_review:false,native_acceptance:false,native_executions:0,scalar_census_executions:0,original_endpoint_requests:0,ref_mutations:0};
}
