function check291(I,makeTypeReader){
 const R=makeTypeReader(),norm=R.normalizer(I.definitions),rows=[],ok=(id,b)=>rows.push({id,status:b?"PASS":"FAIL"}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const d=R.declaration(I.source,"Original31Data"),flat=a=>a[0]==="op"&&a[1]==="∧"?[a[2],...flat(a[3])]:[a],clauses=flat(R.parse(d.body));
 ok("original31_parameters",eq(d.groups.map(x=>[x.name,x.type]),I.original.groups.slice(0,7).map(x=>[x.name,x.type])));
 ok("original31_hypothesis_count",clauses.length===24);
 clauses.forEach((a,i)=>ok("original31:"+I.original.groups[i+7].name,eq(norm(a),norm(I.original.groups[i+7].ast))));
 I.original.groups.slice(7).forEach((g,i)=>ok("actual_full_literal:"+g.name,eq(norm(g.ast),norm(I.literalGroups[i+7].ast))));
 const names=I.publicNames,tel=x=>x.groups.reduceRight((b,g)=>["bind","∀",g.name,g.ast,b],x.resultAst);
 names.forEach((name,i)=>{const s=R.declaration(I.source,name),a=R.declaration(I.audit,name+"_literal");ok("public_arity:"+name,s.groups.length===[0,1,2][i]&&a.groups.length===s.groups.length);ok("full_type:"+name,eq(norm(tel(s)),norm(tel(a))));ok("literal_application:"+name,a.body==="by\n  exact "+name+(s.groups.length?" "+s.groups.map(g=>g.name).join(" "):""));ok("full_expansion:"+name,Object.keys(I.definitions).every(n=>!(new RegExp("\\b"+n+"\\b")).test(a.header)));});
 ok("sole_import",eq(I.source.match(/^import .+$/gm),["import HeadTenTransientReflectedCarries"]));
 ok("audit_import",eq(I.audit.match(/^import .+$/gm),["import OneEightLow111Complete31GrowingImageGapCore"]));
 ok("only_three_publics",eq(R.strip(I.source).match(/^theorem \w+/gm),names.map(x=>"theorem "+x)));
 for(const [key,s,suffix] of [["source",I.source,""],["audit",I.audit,"_literal"]]){
  ok(key+":check_inventory",eq(s.match(/^#check .+$/gm),names.map(n=>"#check "+n+suffix)));
  ok(key+":axiom_inventory",eq(s.match(/^#print axioms .+$/gm),names.map(n=>"#print axioms "+n+suffix)));
  ok(key+":no_proof_holes",!/\b(sorry|admit|axiom|native_decide)\b/.test(R.strip(s).replace(/^#print axioms .*$/gm,"")));
  ok(key+":standard_options",eq(s.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 2048","set_option maxHeartbeats 8000000"]));
 }
 for(const c of I.copies){const x=R.declaration(I.source,c.name);ok("zero_credit_header:"+c.name,x.header===c.header);ok("zero_credit_body:"+c.name,x.body===c.body);}
 ["A","P","U","T","R","Q","B","C","D"].forEach((n,i)=>{const b=R.declaration(I.source,"Witness"+n).body,m=b.match(/\(\[([0-9,]+)\] : List Nat\)\.getD i 0/);ok("witness_table:"+n,!!m&&eq(m[1].split(",").map(Number),I.candidate.rows[i]));});
 const spans=["Canonical 1599912029999998 PredecessorDigits 16","step 1599912029999998=10599911232199949","Original31Data WitnessA WitnessP WitnessU 16 17 18 11","Matched WitnessA 16 11 9","exact ⟨ap,pu,ut,tr,rq,qb,bc,cd⟩","nextWidth WitnessA 16=17 ∧ nextWidth WitnessP 17=18","orbit 10599911232199949 6=1761661000001661671"];
 spans.forEach((s,k)=>ok("physical_witness_binding:"+k,I.source.includes(s)));
 const non=R.declaration(I.source,names[2]).body;
 for(const call of ["DecimalWidthGrowth.numeric196_width_bounds t","DecimalQuantitativeMass.decimalLength_of_canonical","LychrelCertificates.orbit_add 196 t 6","no_palindrome_through_100 (t+6) timeSmall"])ok("existing_actual196_API:"+call,non.includes(call));
 ok("no_new_actual196_screen",!I.source.includes("noPalindromeFor")&&!I.source.includes("orbit 196 100"));
 return{schema:"P196_SOURCE291_CURRENT_AUTHOR_COMPARISONS_V1",rows,passed:rows.filter(x=>x.status==="PASS").length,failed:rows.filter(x=>x.status==="FAIL"),native:false,old_suite_executed:false};
}
