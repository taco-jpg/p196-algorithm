function reviewU14Structure(files,H){
const out=[],ck=(id,pass,detail)=>out.push({id,pass:!!pass,detail});
const api=JSON.parse(files["PUBLIC_TYPES.json"]),reuse=JSON.parse(files["EXACT_REUSE.json"]),defs=JSON.parse(files["LITERAL_DEFINITION_TEMPLATES.json"]);
function block(s,n){const p=s.search(new RegExp("^(?:private )?(?:theorem|def|abbrev) "+n+"\\b","m"));if(p<0)throw Error(n);const t=s.slice(p),e=t.slice(1).search(/^(?:(?:private )?(?:theorem|def|abbrev) |#(?:check|print) |end )/m);return(e<0?t:t.slice(0,e+1)).trimEnd();}
function parts(d){const p=d.indexOf(" := by");if(p<0)throw Error("No theorem proof");return{head:d.slice(0,p).trimEnd(),proof:d.slice(p+3)};}
function binder(h){const n=h.indexOf("\n");let depth=0,end=-1;for(let p=n;p<h.length;p++){if(h[p]==="(")depth++;else if(h[p]===")")depth--;else if(h[p]===":"&&depth===0){end=p;break;}}if(end<0)throw Error("No return delimiter");const t=h.slice(n,end),args=[];for(let p=0;p<t.length;p++){if(t[p]!=="(")continue;let d=1,q=p+1;for(;q<t.length&&d;q++){if(t[q]==="(")d++;else if(t[q]===")")d--;}if(d)throw Error("Binder balance");const b=t.slice(p+1,q-1);args.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));p=q-1;}return{telescope:t,args};}
const g=files["draft/OneEightLow111UpperCanonicalFilter.lean"],a=files["draft/SeventeenOneU26OneUpperCanonicalFilter.lean"];
const pg=files["reference/Parent_Generic.lean"],pa=files["reference/Parent_Actual.lean"];
const tok=s=>(s.match(/[A-Za-z_][A-Za-z0-9_'.]*|\d+|[^\s]/gu)||[]).join(" ");
for(const r of api){
 const s=files[r.file],audit=files[r.audit_file],p=parts(block(s,r.name)),q=parts(block(audit,"literal_"+r.name)),b=binder(p.head),ab=binder(q.head);
 ck("source_header:"+r.name,p.head===r.complete_header,"Whole actual current header.");
 ck("source_proof:"+r.name,p.proof.trim()===r.complete_proof.trim(),"Whole actual proof.");
 ck("literal_header:"+r.name,q.head===r.complete_literal_header,"Whole actual literal header.");
 ck("literal_proof:"+r.name,q.proof.trim()===r.complete_literal_proof.trim(),"Whole actual literal application.");
 ck("arity:"+r.name,b.args.length===r.arity,{expected:r.arity,actual:b.args.length});
 ck("argument_names:"+r.name,H.canon(b.args)===H.canon(r.arguments),b.args);
 ck("literal_arguments:"+r.name,H.canon(ab.args)===H.canon(r.arguments),ab.args);
 const ns=r.file.includes("SeventeenOne")?"P196.Research.SeventeenOneU26OneUpperCanonicalFilter.":"P196.Research.OneEightLow111UpperCanonicalFilter.";
 ck("full_literal_call:"+r.name,q.proof.trim().replace(/\s+/g," ")==="by exact "+ns+r.name+" "+b.args.join(" "),"No omitted argument.");
 const target="literal_"+r.name;
 ck("exact_literal_query:"+r.name,(audit.match(new RegExp("^#print axioms "+target+"$","gm"))||[]).length===1,"One complete query.");
 ck("exact_literal_check:"+r.name,(audit.match(new RegExp("^#check "+target+"$","gm"))||[]).length===1,"One complete check.");
}
for(const r of reuse.private_declarations){
 const current=block(g,r.name),prior=block(pg,r.name);
 ck("private_exact_prior:"+r.name,current===prior,"Existing proof copy.");
 ck("private_declared_exact:"+r.name,current===r.complete_block,"Whole declared reuse.");
}
ck("ancestor_public_exact",block(files["reference/ActualAncestorPhaseClosure.lean"],reuse.ancestor_api.name)===reuse.ancestor_api.complete_block,"Unchanged public11 ancestor interface.");
for(const [name,template]of Object.entries(defs)){
 let origin=null;
 if(new RegExp("^def "+name+"\\b","m").test(g))origin=g;
 else if(new RegExp("^def "+name+"\\b","m").test(pg))origin=pg;
 if(!origin)continue;
 const d=block(origin,name),body=d.slice(d.indexOf(":=")+2);
 ck("definition_body:"+name,tok(body)===tok(template.body),"Actual source definition matches expansion template.");
}
const oldRows=block(pg,"UpperResolvedRows").split(":=")[1].trim(),newRows=block(g,"UpperCanonicalSurvivingRows").split(":=")[1].trim();
const start=oldRows.indexOf("\n  ((∃ base, (base=2");
ck("two_survivor_families_exact",start>=0&&newRows===oldRows.slice(start).trim(),"Both complete old surviving disjuncts retained.");
for(const [current,prior,from,to]of [
 ["SameUpperLow100CanonicalFilteredReturn","SameUpperLow100ResolvedReturn","UpperResolvedExit","UpperCanonicalFilteredExit"],
 ["SameLowerFourteenCanonicalFilteredReturn","SameLowerFourteenResolvedReturn","SameUpperLow100ResolvedReturn","SameUpperLow100CanonicalFilteredReturn"]
]){
 const c=block(g,current),p=block(pg,prior);
 let expected=p.replace("def "+prior,"def "+current).replace(from,to);
 if(current==="SameLowerFourteenCanonicalFilteredReturn")expected=expected.replace(": Prop :=\n∃ lowerFinish",": Prop :=\n  ∃ lowerFinish");
 ck("same_return_definition:"+current,c===expected,"Only resolved predicate strengthened; old fields exact.");
}
const generic=api.find(x=>x.arity===31),actual=api.find(x=>x.arity===50);
for(const [r,priorText,oldName]of [
 [generic,pg,"same_complete_phase_b_zero_fourteen_canonical_resolved_return"],
 [actual,pa,"same_u26_one_phase_b_zero_fourteen_canonical_resolved_return"]
]){
 const p=binder(parts(block(priorText,oldName)).head),c=binder(parts(block(files[r.file],r.name)).head);
 ck("full_parent_telescope:"+r.arity,p.telescope===c.telescope,"Byte-exact original caller telescope.");
 ck("complete_parent_call:"+r.arity,r.complete_proof.replace(/\s+/g," ").includes(oldName+" "+c.args.join(" ")),"Same original caller arguments.");
 ck("same_j:"+r.arity,r.complete_proof.includes("obtain ⟨j,prior,exits⟩ := previous.2")&&r.complete_proof.includes("refine ⟨j,prior,?_⟩"),"Same selected j.");
 ck("same_exit:"+r.arity,r.complete_proof.includes("obtain ⟨exit,data⟩ := exits phaseB firstFourteen secondFourteen")&&r.complete_proof.includes("refine ⟨exit,data,?_⟩"),"Same selected exit and complete data.");
 ck("same_retained_return:"+r.arity,r.complete_proof.includes("(data.2.2 zero nine)"),"Existing same-return supplier argument.");
}
const actualProof=actual.complete_proof.replace(/\s+/g," ");
ck("actual12_guards",actualProof.startsWith(" by intro h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40"),"All original twelve returned guards.");
ck("actual5_guards",actualProof.includes("intro q4215 q4415 u4 q483 q4910"),"All original five selected guards.");
ck("actual12_parent_application",actualProof.includes("h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40 refine"),"All twelve forwarded to parent.");
ck("actual5_parent_application",actualProof.includes("previous.2 q4215 q4415 u4 q483 q4910"),"All five forwarded unchanged.");
for(const [name,span]of [
 ["resolved_exit_canonical_filter","refine ⟨resolved,data,?_⟩"],
 ["upper_return_canonical_filter","refine ⟨finish,base,data,?_⟩"],
 ["same_lower_resolved_return_canonical_filter","refine ⟨finish,base,data,?_⟩"]
])ck("retained_witness:"+name,block(g,name).includes(span),"No witness reselection.");
for(const file of [generic.file,actual.file,generic.audit_file,actual.audit_file]){
 const s=files[file],ns=s.match(/^namespace (.+)$/m)?.[1],end=s.match(/^end (.+)$/m)?.[1];
 ck("namespace:"+file,!!ns&&ns===end,"Exact terminal namespace.");
 ck("no_placeholder:"+file,!/\b(?:sorry|admit)\b/.test(s)&&!/^\s*axiom\b/m.test(s),"No placeholder or new axiom.");
}
ck("generic_import",g.startsWith("import OneEightLow111UpperFourCanonicalReturn\n"),"Exact source parent.");
ck("actual_imports",a.startsWith("import SeventeenOneU26OneUpperFourCanonicalReturn\nimport OneEightLow111UpperCanonicalFilter\n"),"Exact actual and generic parents.");
ck("source_query_inventory",(g.match(/^#print axioms /gm)||[]).length===0&&(a.match(/^#print axioms /gm)||[]).length===0,"Both source query counts are zero; literal queries cover all five interfaces.");
const scope=JSON.parse(files["SOURCE_SCOPE.json"]);
ck("source_only",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.native_runs===0&&scope.new_object===null,"No native acceptance.");
ck("no_new_caller",scope.caller_premises_added===0,"No new caller premise.");
ck("actual_guard_scope",H.canon(scope.original_actual_guards)===H.canon([12,5]),"Exact guard scope.");
ck("no_old_execution",scope.old_suite_runs===0&&scope.finite_enumeration_runs===0&&scope.parent_native_replays===0,"No old suite, enumeration or native replay.");
return out;
}