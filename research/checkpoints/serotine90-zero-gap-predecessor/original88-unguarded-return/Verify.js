function verifyOriginal88UnguardedReturn(input) {
 const U=Function(input.utility_factory)();
 const P=Function(input.parser+";return {declaration,parseExpression,flattenRight,maskComments};")();
 const checks=[];function ck(name,passed,detail){checks.push({name,passed:!!passed,...(detail===undefined?{}:{detail})});}
 function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 function id(raw){return U.rawIdentity(U.utf8Encode(raw));}
 const files=Object.fromEntries(input.files.map(f=>[f.role,f]));
 const source=files.source.content,audit=files.audit.content;
 const api=JSON.parse(files.api.content),closure=JSON.parse(files.closure.content),contract=JSON.parse(files.contract.content);
 const parent=P.declaration(input.sources["P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedNextCellFifteen"],
   "original88_retained_donor_next_cell_fifteen_of_first_bit_zero");
 const age=P.declaration(input.sources["P196.Actual196NongrowthAdjacency.ZeroGapOriginal88PrefixAgeCertificate"],
   "original88_retained_head_four_forces_late_time");
 const supplier=P.declaration(input.sources["P196Research82.Source35RetainedA17FirstBitZero"],
   "same_retained_source35_first_bit_zero");
 const actual=P.declaration(source,api.endpoint.name);
 const blocks=P.flattenRight(P.parseExpression(actual.result).root,"∧");
 const priorFields=P.flattenRight(P.parseExpression(parent.result).root,"∧");
 const ageFields=P.flattenRight(P.parseExpression(age.result).root,"∧");
 const guarded=priorFields.at(-1);
 for(const f of input.files)ck("whole_file_identity:"+f.role,same(id(f.content),
   {bytes:f.bytes,computed_git_blob:f.computed_git_blob,sha256:f.sha256}));
 ck("scope",same(api.scope,{new_modules:1,full_endpoints:1,explicit_arguments:18,prior_result_fields:15,age_result_fields:10,unconditional_witnesses:12,unconditional_facts:146,unconditional_constructor_terms:158}));
 ck("source_api",api.source.git_blob===id(source).computed_git_blob&&api.source.bytes===id(source).bytes);
 ck("audit_api",api.audit.git_blob===id(audit).computed_git_blob&&api.audit.bytes===id(audit).bytes);
 ck("full18_callers_identical",actual.arguments.length===18&&same(actual.arguments,parent.arguments)&&same(actual.arguments,age.arguments));
 ck("literal_full_header",actual.header===api.endpoint.full_header);
 ck("full_imported_header",audit.includes(api.endpoint.full_example_header+" := by"));
 ck("full_direct_application",audit.includes("exact "+api.endpoint.qualified_name+" "+actual.arguments.map(a=>a.name).join(" ")+"\n"));
 ck("single_axioms_command",audit.split("#print axioms "+api.endpoint.qualified_name).length===2);
 ck("necessary_profile_namespaces",source.includes("open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock")&&audit.includes("open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"));
 ck("no_admitted_proof",!/^\s*(?:axiom|sorry|admit)\b/m.test(P.maskComments(source))&&!/\b(?:native_decide|by_contra|norm_num)\b/.test(P.maskComments(source)));
 ck("four_result_blocks",blocks.length===4);
 ck("whole_prior_result_retained",blocks[0].raw===parent.result&&priorFields.length===15);
 ck("whole_age_result_retained",blocks[1].raw===age.result&&ageFields.length===10);
 ck("prior_guard_exact",guarded.kind==="→"&&guarded.left.raw==="u17c = 0");
 ck("whole_unconditional_same_return",blocks[3].raw===guarded.right.raw);
 const replacements={L:"((K-1)-1)",q:"x13",z:"p14c",dy:"q15c",dx:"r16c",r:"a17c",u:"u17c",v:"v17c",w:"w17c",H:"H17c"};
 const supplied=supplier.result.replace(/\b(?:L|q|z|dy|dx|r|u|v|w|H)\b/g,x=>replacements[x]);
 ck("literal_supplier_result_instantiation",blocks[2].raw===supplied);
 ck("supplier_full13_interface",supplier.arguments.length===13&&supplier.header===api.supplier.literal_header);
 ck("supplier_only_time_and_same_rows",supplier.arguments[11].name==="ht"&&supplier.arguments[11].type==="110 ≤ t"&&
    supplier.arguments[12].name==="hOld"&&supplier.arguments[12].type==="DonorNongrowingRows t L q z dy dx r u v w H");

 const args=actual.arguments.map(a=>a.name).join(" ");
 ck("prior_call_all18_once",actual.proof.includes("original88_retained_donor_next_cell_fifteen_of_first_bit_zero\n      "+args)&&actual.proof.split("original88_retained_donor_next_cell_fifteen_of_first_bit_zero").length===2);
 ck("age_call_all18_once",actual.proof.includes("original88_retained_head_four_forces_late_time\n      "+args)&&actual.proof.split("original88_retained_head_four_forces_late_time").length===2);
 ck("actual_late_projection",actual.proof.includes("have hLate : 110 ≤ t := hAge"+".2".repeat(ageFields.length-1)));
 ck("same_tuple_supplier_once",actual.proof.includes("same_retained_source35_first_bit_zero\n      t ((K-1)-1) x13 p14c q15c r16c a17c u17c v17c w17c H17c hLate hRows")&&actual.proof.split("same_retained_source35_first_bit_zero").length===2);
 ck("same_parent_guard_elimination",actual.proof.includes("have hSelected := (hPrior"+".2".repeat(priorFields.length-1)+") hFirst.2"));
 ck("exact_four_block_return",actual.proof.includes("exact ⟨hPrior, hAge, hFirst, hSelected⟩"));
 ck("no_new_witness_selection",!actual.proof.includes("canonical_exists")&&!actual.proof.includes("Classical.choose")&&!actual.proof.includes("obtain ⟨"));
 function tuple(node){
  const out=[];
  for(;;){if(node.kind==="∃"){
   const groups=node.binder.trim().startsWith("(")?[...node.binder.matchAll(/\(([^()]*)\)/g)].map(x=>x[1]):[node.binder];
   for(const g of groups){const k=g.indexOf(":");if(k<0)throw Error("binder");for(const name of g.slice(0,k).trim().split(/\s+/))out.push({kind:"witness",name,type:g.slice(k+1).trim()});}
   node=node.body;
  }else if(node.kind==="∧"){out.push({kind:"fact",raw:node.left.raw});node=node.right;}
  else{out.push({kind:"fact",raw:node.raw});return out;}}
 }

 const terms=tuple(blocks[3]),oldTerms=tuple(guarded.right);
 ck("whole158_constructor_terms",terms.length===158&&same(terms,oldTerms)&&same(terms,api.unconditional_terms));
 ck("same12_witnesses",same(terms.filter(x=>x.kind==="witness").map(x=>x.name),["d","p","e","f","q","v","V","a","b","c","h","i"]));
 ck("all146_physical_facts",terms.filter(x=>x.kind==="fact").length===146);
 terms.forEach((term,i)=>ck("retained_unconditional_component:"+i,same(term,oldTerms[i])&&same(term,api.unconditional_terms[i])));
 ck("source_graph_size",closure.nodes===33&&closure.edges===48&&closure.topological_modules.length===33);
 let edges=0;
 for(const row of closure.rows){
  const raw=input.sources[row.module],r=id(raw);
  ck("source_identity:"+row.module,same(r,{bytes:row.bytes,computed_git_blob:row.computed_git_blob,sha256:row.sha256}));
  const imports=[...raw.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
  ck("source_imports:"+row.module,same(imports,row.imports));
  for(const dep of imports.filter(x=>x.startsWith("P196"))){edges++;ck("closed_topological_edge:"+row.module+"->"+dep,closure.topological_modules.indexOf(dep)>=0&&closure.topological_modules.indexOf(dep)<closure.topological_modules.indexOf(row.module));}
 }
 ck("exact48_edges",edges===48);
 ck("only_one_row_definition",closure.rows.filter(r=>r.module==="P196Research82.Source35OriginalRowIdentification").length===1&&closure.selected_row_source==="820f9161294eb2400dc804a1ec668f3666795492");

 const inv=input.inverse;
 ck("six_complete_creations",inv.creation_pairs.length===6);
 for(const pair of inv.creation_pairs){
  ck("creation_forward:"+pair.role,pair.before===""&&pair.position===0&&pair.after===files[pair.role].content);
  ck("creation_inverse:"+pair.role,pair.after.slice(pair.position+pair.after.length)==="");
 }
 const sel=inv.selection_pair,span=sel.span;
 ck("external_selection_forward",sel.before.slice(0,span.position)+span.after+sel.before.slice(span.position+span.before.length)===sel.after);
 ck("external_selection_inverse",sel.after.slice(0,span.position)+span.before+sel.after.slice(span.position+span.after.length)===sel.before);
 ck("exact_external_insertion",span.before===""&&span.after==="if_false, ");
 ck("historical_row_identity",id(sel.before).computed_git_blob==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4");
 ck("selected_row_identity",id(sel.after).computed_git_blob==="820f9161294eb2400dc804a1ec668f3666795492"&&input.sources[sel.module]===sel.after);
 const split="theorem canonical_same_physical_row";
 ck("all_row_definitions_literal",sel.before.slice(0,sel.before.indexOf(split))===sel.after.slice(0,sel.after.indexOf(split)));
 for(const name of ["canonical_same_physical_row","same_source35_original_rows"])
  ck("selected_dependency_public_header_unchanged:"+name,P.declaration(sel.before,name).header===P.declaration(sel.after,name).header);
 ck("no_extra_caller_premise",!actual.arguments.some(a=>a.type==="u17c = 0"||a.type==="110 ≤ t")&&contract.new_callers===0);
 ck("no_classifier_or_carry_reproof",!source.includes("private theorem")&&!source.includes("folded_carry_transition")&&!source.includes("next_column_no_overflow"));
 ck("native_and_fixed_scope_boundaries",contract.status==="SOURCE_ONLY_UNCOMPILED"&&contract.native===null&&contract.base===null&&contract.runtime===null&&contract.fixed_six_module_route_unchanged);
 ck("existing_supplier_provenance",contract.supplier_reviews.ordered==="3c55bfa6396c767b402f37eb42a051692c44fa1d"&&contract.supplier_reviews.first_zero==="d9115892169cf2ad4f43f9e4c09815c581185157");
 const failed=checks.filter(c=>!c.passed);
 return {schema:"p196-original88-unguarded-return-author-checks-v1",status:failed.length?"FAIL":"PASS_SOURCE_ONLY",count:checks.length,failed:failed.length,failures:failed,checks,scope:{new_sources:1,full_endpoints:1,explicit_arguments:18,result_blocks:4,prior_fields:15,age_fields:10,unconditional_terms:158,witnesses:12,facts:146,source_nodes:33,edges:48,creations:6,external_selection_pairs:1},limitations:["Pure source/type/whole-inverse checks only; no Lean or native execution.","The age and finite-tail suppliers remain source-only.","Existing first-bit-zero theorem is reused literally, with its missing time premise supplied internally.","External820f selection changes one shared graph node; all historical packets stay unchanged."]};
}
