function checkSixThreeNine(I,U,G,declarations,binderNames){
 const checks=[],add=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);const git_blob=G.finish(h);return{bytes:b.length,sha256:U.sha256(b),git_blob,git_blob_sha1:git_blob};};
 const ds=declarations(I.source),pub=ds.filter(d=>!d.private&&d.kind==="theorem"),audit=[...I.audit.matchAll(/(?:^|\n)example([\s\S]*?):=/g)];
 add("one full public endpoint",pub.length===1&&pub[0].name==="actual196_six_three_nine_four_predecessor_profile");
 add("exact nine source callers",eq(binderNames(pub[0].raw_type),["k","W","d","hk","hcanon","hW","h0","h1","h2"]));
 add("complete literal audit type",audit.length===1&&audit[0][1]===pub[0].raw_type);
 add("exact audit application",I.audit.includes(I.module+"."+pub[0].name+" k W d hk hcanon hW h0 h1 h2"));
 add("one Foundation import",eq([...I.source.matchAll(/^import\s+([^\n]+)$/gm)].map(x=>x[1].trim()),["P196.Foundations.LychrelDigitSums"]));
 add("imported audit only current module",eq([...I.audit.matchAll(/^import\s+([^\n]+)$/gm)].map(x=>x[1].trim()),[I.module]));
 for(const flag of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])add(flag,I.source.includes(flag));
 add("no prohibited proof token",!/\b(sorry|admit|axiom|native_decide|sorryAx)\b/.test(I.source));
 add("no tactic fallback or broad simplifier",!/\bsimp_all\b|\bfirst\s*\|/.test(I.source));
 add("public axiom print before namespace end",I.source.includes("#print axioms "+I.module+"."+pub[0].name)&&I.source.indexOf("#print axioms "+I.module+"."+pub[0].name)<I.source.lastIndexOf("end "+I.module));
 add("literal same source audit print",I.audit.endsWith("#print axioms "+I.module+"."+pub[0].name+"\n"));
 for(const d of I.donors){
  const now=ds.find(x=>x.name===d.name);
  add("complete donor declaration "+d.name,now?.text===d.text);
  add("authenticated donor source "+d.name,pin(d.source.content).git_blob===d.source.sha);
 }
 const raw=pub[0].raw_type,body=pub[0].text.slice(pub[0].text.indexOf(":=")+2);
 add("caller time and initial width retained",raw.includes("(hk : 4 ≤ k)")&&raw.includes("(hW : 4 ≤ W)"));
 add("all three original coefficients retained",raw.includes("(h0 : columnSum d W 0 = 6)")&&raw.includes("(h1 : columnSum d W 1 = 3)")&&raw.includes("(h2 : columnSum d W 2 = 9)"));
 add("derived original and later widths",raw.includes("6 ≤ W ∧")&&raw.includes("5 ≤ L ∧ L+1 = W"));
 add("both bits and last upper cut retained",raw.includes("a ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1"));
 add("all four exact canonical predecessors",[["p","W",1],["q","W",2],["r","L",3],["s","L",4]].every(([v,w,n])=>raw.includes("Canonical (orbit 196 (k-"+n+")) "+v+" "+w)));
 add("four complete actual joins",(raw.match(/∀ i : Nat, i </g)||[]).length===4);
 add("four admissibility witnesses",(raw.match(/Admissible [WL] \(columnSum /g)||[]).length===4);
 add("four width joins",(raw.match(/nextWidth \(columnSum /g)||[]).length===4);
 add("clock sequence NG NG G NG",[["p","W",0],["q","W",0],["r","L",1],["s","L",0]].every(([v,w,c])=>raw.includes("carry (columnSum "+v+" "+w+") "+w+" = "+c)));
 for(const arr of ["[3,1,9+5*a]","[1,10,14+2*a]","[10,18,5+2*a+9*c]","[5,9,2+a+5*c]","[0,0,0,a]","[0,0,1,1]","[0,1,1,a]","[0,1,1,c]","[1,1,c,h]","[0,0,0,0]","[0,0,0,1-c]"])add("retained exact profile "+arr,raw.includes(arr));
 add("initial width4 reflection explicit",body.includes("have hW5 : 5 ≤ W")&&body.includes("columnSum_symmetric d W 1")&&body.includes("rw [hi,h1,h2] at hs"));
 add("postgrowth width4 reflection before final predecessor",body.includes("have hL5 : 5 ≤ L")&&body.includes("columnSum_symmetric r L 1")&&body.includes("rw [hi,hr1,hr2] at hs")&&body.indexOf("have hL5")<body.indexOf("actual_predecessor (k-3)"));
 add("all four existing structural predecessor applications",(body.match(/actual_predecessor /g)||[]).length===4);
 add("all three subtraction normalizations",[2,3,4].every(n=>body.includes("have hclock"+n+" : (k-"+(n-1)+")-1 = k-"+n)));
 add("first current predecessor used in second join",body.includes("actual_predecessor (k-1) W p")&&body.includes("((hqcols 2 (by omega)).trans hp2)"));
 add("second predecessor used in growth join",body.includes("actual_predecessor (k-2) W q")&&body.includes("((hrcols 2 (by omega)).trans hq2)"));
 add("growing predecessor used in fourth join",body.includes("actual_predecessor (k-3) L r")&&body.includes("((hscols 2 (by omega)).trans hr2)"));
 const newNames=ds.filter(x=>!I.donors.some(y=>y.name===x.name)).map(x=>x.name);
 add("no imported pending provider",!I.source.includes("import P196.Actual196NongrowthAdjacency."));
 add("no global exclusion or occurrence endpoint",pub.every(x=>x.name.endsWith("_profile")));
 add("bounded new arithmetic constructs conjunctions",["ng_six","ng_three","ng_nine_after_zero_one","ng_one_after_zero_one","ng_nine_affine_after_ones","ng_ten","ng_final_affine","growing_ten_head","growing_ten_after_one","growing_fourteen_affine_third"].every(n=>ds.find(x=>x.name===n).text.includes("exact ⟨")));
 return{schema:"p196-six-three-nine-author-source-checks-v1",status:checks.every(x=>x.status==="PASS")?"AUTHOR_SOURCE_CHECKS_PASS_NATIVE_PENDING":"AUTHOR_SOURCE_CHECKS_BLOCKED",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,source:pin(I.source),audit:pin(I.audit),module:I.module,endpoints:pub.map(x=>I.module+"."+x.name),full_public_types:Object.fromEntries(pub.map(x=>[I.module+"."+x.name,x.raw_type.trim()])),full_public_types_raw:Object.fromEntries(pub.map(x=>[I.module+"."+x.name,x.raw_type])),full_expanded_types:Object.fromEntries(pub.map((x,n)=>[I.module+"."+x.name,audit[n][1].trim()])),caller_names:binderNames(pub[0].raw_type),literal_donor_count:I.donors.length,new_declarations:newNames,total_declarations:ds.length,scalar_census_invocations:0,native_invocations:0,original_requests:0,ref_actions:0,qualification:"Executed checks compare source text, complete API, exact donor bodies and canonical join construction. They do not compile Lean or confer native acceptance."};
}