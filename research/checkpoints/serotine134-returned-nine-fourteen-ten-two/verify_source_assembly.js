function verifyNineFourteenTenTwo(I,H){
 const checks=[],test=(id,ok,detail)=>checks.push({id,status:ok?"PASS":"FAIL",...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),s=I.source,a=I.audit,m=I.module,n=I.name,fqn=m+"."+n;
 test("source_pin",eq(H(s),I.source_pin));test("audit_pin",eq(H(a),I.audit_pin));
 test("two_explicit_imports",eq(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile"]));
 test("one_audit_import",eq(a.match(/^import .+$/gm),["import "+m]));
 test("one_public",eq([...s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(x=>x[1]),[n]));
 test("private_declaration_partition",(s.match(/^private (?:def|theorem) /gm)||[]).length===26);
 const st=s.indexOf("theorem "+n)+"theorem ".length+n.length,at=a.indexOf("example")+"example".length,raw=s.slice(st,s.indexOf(":=",st)),araw=a.slice(at,a.indexOf(":=",at)),type=raw.trim();
 test("full_type_matches_intended",type===I.public_type.trim());
 test("full_audit_exact",raw===araw);
 test("one_complete_example",(a.match(/^example\b/gm)||[]).length===1);
 const expectedArgs=["k","W","d","hk","hc","hW","h0","h1","h2","h3"];const front=type.slice(0,type.indexOf(" :\n    ∃")),args=[];for(const x of front.matchAll(/\(([^():]+)\s*:/g))args.push(...x[1].trim().split(/\s+/));test("ten_arguments",eq(args,expectedArgs));
 test("audit_full_application",a.includes("exact "+fqn+"\n    "+expectedArgs.join(" ")));
 test("namespace_and_print",eq(s.match(/^namespace .+$/gm),["namespace "+m])&&eq(s.match(/^end .+$/gm),["end "+m])&&s.indexOf("#print axioms "+fqn)<s.indexOf("end "+m));
 test("ordered_axiom_commands",eq(s.match(/^#print axioms .+$/gm),["#print axioms "+fqn])&&eq(a.match(/^#print axioms .+$/gm),["#print axioms "+fqn]));
 test("no_holes_axioms_or_native_decide",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra|congrArg2)\b/.test(s+a));
 for(const x of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])test("fixed_option:"+x,s.includes(x)&&a.includes(x));
 for(const h of I.reused){test("reused_body:"+h.name,s.split(h.body).length-1===1&&I.origin_texts[h.origin_key].includes(h.body),{origin_commit:h.origin_commit,origin_path:h.origin_path,body_pin:H(h.body)});}
 test("exact_whole_source_assembly",I.header+I.helpers_text+"\n\n"+I.new_scalars.trimEnd()+"\n\n"+I.new_profiles.map(x=>x.trimEnd()).join("\n\n")+"\n\n/-- Three actual predecessor rows with both possible final clocks. -/\ntheorem "+n+I.public_type+I.public_proof+"\n#print axioms "+fqn+"\n\nend "+m+"\n"===s);
 test("first_edge_public_supplier",I.public_proof.includes("ReturnedNineFourteenIncomingProfile.actual196_returned_nine_fourteen_incoming_profile\n      k W 1 0 d"));
 test("first_growth_rejected_by_actual_zero_bit",I.public_proof.includes("rcases hAgrow with ⟨_hgA, _hwidthA, _hv, hfalse, _hprofile⟩"));
 test("two_further_actual_predecessors",(I.public_proof.match(/actual_predecessor \(k-/g)||[]).length===2);
 for(const j of[1,2,3])test("canonical_time_"+j,type.includes("Canonical (orbit 196 (k-"+j+"))"));
 test("subtraction_normalization",I.public_proof.includes("k-1-1 = k-2")&&I.public_proof.includes("k-2-1 = k-3"));
 test("full_three_joins",(type.match(/∀ i : Nat, i < W →/g)||[]).length===3);
 test("same_widths_and_fit",type.includes("Canonical (orbit 196 (k-1)) a W")&&type.includes("Canonical (orbit 196 (k-2)) b W")&&type.includes("Canonical (orbit 196 (k-3)) c L")&&type.includes("4 ≤ L")&&type.includes("(hk : 3 ≤ k)")&&type.includes("(hW : 5 ≤ W)"));
 for(const row of["[4, 17, 4, 11]","[2, 8, 12, 5]","[1, 4, 6, 2]","[11, 6+9*z, 15, 9]"])test("retained_prefix:"+row,type.includes(row));
 test("growth_bit_is_actual_high1",type.includes("z = carry (columnSum c L) (L-1)")&&I.public_proof.includes("carry (columnSum c L) (L-1), hz, rfl"));
 test("third_both_clocks",type.includes("carry (columnSum c L) L = 0 ∧ L = W")&&type.includes("carry (columnSum c L) L = 1 ∧ L+1 = W"));
 for(const cut of["[0, 0, 1, 0, 1]","[0, 1, 0, 1, 0]","[0, 0, 0, 1, 0]","[0, 0, 1, 0, 0]","[0, 0, 0, 0, 0]","[0, 0, 0, 0, 1]","[0, 1, z, 1, 1]","[1, z, 1, 0, 0]"])test("complete_cut:"+cut,type.includes(cut));
 const scalar={new_assignments:0,matching_hypotheses:0,failures:[],lemmas:[]};const ng=(x,lo,hi,y,a,b)=>a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 for(const [name,lo,hi,y,xx,aa,bb]of[["ng_1_0_11",1,0,11,5,0,0],["ng_0_0_12",0,0,12,6,0,0]]){let count=0,matching=0;for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++){count++;if(ng(x,lo,hi,y,a,b)){matching++;if(x!==xx||a!==aa||b!==bb)scalar.failures.push({name,x,a,b});}}scalar.new_assignments+=count;scalar.matching_hypotheses+=matching;scalar.lemmas.push({name,assignments:count,matching});test("new_scalar:"+name,matching>0&&!scalar.failures.some(x=>x.name===name));}
 for(const name of["growing_twelve_after_six","growing_five_after_affine_six"]){let count=0,matching=0;for(let x=0;x<=18;x++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let d=0;d<2;d++){count++;const hypothesis=name==="growing_twelve_after_six"?c===Math.floor((x+d)/10)&&(x+b)%10+(6+9*b+c)%10===12:c===Math.floor((x+d)/10)&&(x+b)%10+(6+9*b+c)%10===5;const conclusion=name==="growing_twelve_after_six"?x===6+9*c:b===1&&x===9&&c===0&&d===0;if(hypothesis){matching++;if(!conclusion)scalar.failures.push({name,x,b,c,d});}}scalar.new_assignments+=count;scalar.matching_hypotheses+=matching;scalar.lemmas.push({name,assignments:count,matching});test("new_scalar:"+name,matching>0&&!scalar.failures.some(x=>x.name===name));}
 test("new_scalar_scope_456",scalar.new_assignments===456&&scalar.failures.length===0);
 return{schema:"p196-r134-nine-fourteen-ten-two-author-checks-v1",status:checks.every(x=>x.status==="PASS")?"STATIC_SOURCE_PASS_NATIVE_PENDING":"STATIC_SOURCE_BLOCKED",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,scalar_diagnostics:scalar,full_public_types:{[fqn]:type},full_expanded_types:{[fqn]:araw.trim()},raw_public_types:{[fqn]:raw},raw_expanded_types:{[fqn]:araw},type_pin:H(type),arguments:args,native_acceptance:false,source_independent_review:false,operations:{native:0,original:0,binary:0,validators:0,refs:0}};
}
