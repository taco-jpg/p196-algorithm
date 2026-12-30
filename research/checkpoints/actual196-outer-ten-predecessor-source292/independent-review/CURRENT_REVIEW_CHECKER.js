function review292(I,makeTypeReader){
 const R=makeTypeReader(),out=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,b)=>out.push({id,status:b?"PASS":"FAIL"});
 const defs={Canonical:R.defFrom(I.foundation,"Canonical"),Admissible:R.defFrom(I.foundation,"Admissible")},norm=R.normalizer(defs),tel=d=>d.groups.reduceRight((b,g)=>["bind","∀",g.name,g.ast,b],d.resultAst),names=["same_nongrowing_head_ten_initial_constraints","same_actual196_outer_ten_predecessor_split"];
 names.forEach((n,j)=>{const a=R.declaration(I.source,n),b=R.declaration(I.audit,n+"_literal");check(n+":arity",a.groups.length===[7,5][j]&&b.groups.length===a.groups.length);check(n+":full_literal",eq(norm(tel(a)),norm(tel(b))));check(n+":exact_application",b.body==="by\n  exact "+n+" "+a.groups.map(g=>g.name).join(" "));a.groups.forEach((g,k)=>check(n+":input_"+g.name,eq(norm(g.ast),norm(b.groups[k].ast))));check(n+":result",eq(norm(a.resultAst),norm(b.resultAst)));});
 for(const n of ["Canonical","Admissible"])check("definition:"+n,eq(defs[n].params,I.types.definitions[n].params)&&eq(defs[n].ast,I.types.definitions[n].ast));
 check("source_import",eq(R.strip(I.source).match(/^import .+$/gm),["import OneEightLow111Original22GlobalLiftGapCore"]));
 check("audit_import",eq(R.strip(I.audit).match(/^import .+$/gm),["import OneEightLow111Actual196OuterTenPredecessorCore"]));
 check("public_inventory",eq(R.strip(I.source).match(/^theorem \w+/gm),names.map(n=>"theorem "+n)));
 for(const [id,text,suffix] of [["source",I.source,""],["audit",I.audit,"_literal"]]){
  check(id+":checks",eq(text.match(/^#check .+$/gm),names.map(n=>"#check "+n+suffix)));
  check(id+":axioms",eq(text.match(/^#print axioms .+$/gm),names.map(n=>"#print axioms "+n+suffix)));
  check(id+":no_holes",!/\b(sorry|admit|axiom|native_decide)\b/.test(R.strip(text).replace(/^#print axioms .*$/gm,"")));
  check(id+":options",eq(text.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 2048","set_option maxHeartbeats 8000000"]));
 }
 for(const api of I.types.foundation_apis)check("API:"+api.name,R.declaration(I.foundation,api.name).header===api.header);
 check("supplier_header",R.declaration(I.parent,"same_growing_head_ten_initial_constraints").header===I.types.growing_supplier.header);
 check("supplier_used_once",(I.source.match(/same_growing_head_ten_initial_constraints/g)||[]).length===1);
 for(const n of ["same_canonical_columns","digits196","canonical196"]){const a=R.declaration(I.source,n),b=R.declaration(n==="same_canonical_columns"?I.outerImage:I.outerGlobal,n);check("zero_credit_copy:"+n,a.header.replace(/\s+/g," ")===b.header.replace(/\s+/g," ")&&a.body.replace(/\s+/g," ")===b.body.replace(/\s+/g," "));}
 const d=R.declaration(I.source,names[1]);
 const spans=["t = s + 1","0 < orbit 196 s","Canonical (orbit 196 s) e V","Admissible V (columnSum e V)","W = nextWidth (columnSum e V) V","nextColumns (columnSum e V) V i = columnSum d W i","W = V ∧","W = V + 1 ∧","d 0 = 5 ∧ d (W - 1) = 5","d 0 = 9 ∧ d (W - 1) = 1","columnSum d W 1 = 9 ∨ columnSum d W 1 ≤ columnSum d W 2"];
 spans.forEach((s,k)=>check("output:"+k,d.result.includes(s)));
 check("same_witness_constructor",d.body.includes("refine ⟨s, e, V, rfl, positive, previous, hA, width, represented, ?_⟩"));
 check("actual_exhaustive_cases",d.body.includes("rcases actual_overflow_cases e V previous.2.1 with nongrowing | growing"));
 return{schema:"P196_SOURCE292_INDEPENDENT_CURRENT_COMPARISONS_V1",comparisons:out,passed:out.filter(x=>x.status==="PASS").length,failed:out.filter(x=>x.status==="FAIL"),native:false,author_suite_executed:false};
}
