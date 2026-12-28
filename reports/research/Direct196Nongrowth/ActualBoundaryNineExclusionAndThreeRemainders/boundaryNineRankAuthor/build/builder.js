function build(D){
if(D.schema!=="p196-boundary-nine-rank-reuse-build-input-v1")throw Error("schema");
if(D.nineParents.length!==5||D.unmatchedTwo.length!==2)throw Error("scope");
if(!D.sourceTemplate.endsWith("\n")||!D.auditTemplate.endsWith("\n"))throw Error("terminal LF");
return{source:D.sourceTemplate,audit:D.auditTemplate,metadata:{schema:"p196-boundary-nine-rank-reuse-metadata-v1",module:"P196.Direct196Nongrowth.BoundaryNineRankReuse",publics:[{name:"five_nine_parent_lookups",arity:0},{name:"numeric_after_three_no_nine_parent",arity:8}],nineParents:D.nineParents,old_rank_certificate_replays:0,old_inverse_rows_reexecuted:0,new_inverse_rows:0,native:0,status:"SOURCE_ONLY_UNCOMPILED",dependencies:Object.fromEntries(Object.entries(D.sources).map(([k,v])=>[k,v.pin]))}};}

