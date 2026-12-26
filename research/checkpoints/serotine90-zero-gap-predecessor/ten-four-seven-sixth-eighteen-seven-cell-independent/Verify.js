function verifyIncomingSixthEighteenSeventhNine(input){
 const U=Function(input.utility_factory)(),P=Function(input.parser+";return {declaration,parseExpression,flattenRight,maskComments};")();
 const checks=[];function ck(name,passed,detail){checks.push({name,passed:!!passed,...(detail===undefined?{}:{detail})});}
 function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 function id(s){return U.rawIdentity(U.utf8Encode(s));}
 const order=input.rows.map(r=>r.module);let edges=0;
 for(const row of input.rows){
  const source=input.sources[row.module];
  ck("exact_source:"+row.module,same(id(source),{bytes:row.bytes,computed_git_blob:row.pin,sha256:row.sha256}));
  const imports=[...source.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
  ck("literal_imports:"+row.module,same(imports,row.imports));
  for(const dep of imports.filter(x=>x.startsWith("P196"))){edges++;ck("closed_edge:"+row.module+"->"+dep,order.indexOf(dep)>=0&&order.indexOf(dep)<order.indexOf(row.module));}
 }
 ck("complete_seven_source_graph",order.length===7&&new Set(order).size===7&&edges===7);
 for(const [i,spec]of input.specs.entries()){
  const source=input.sources[spec.module],d=P.declaration(source,spec.name);
  ck("full_public_header:"+spec.name,d.header===spec.decl.header&&same(d.arguments,spec.decl.arguments));
  ck("full_public_arity:"+spec.name,d.arguments.length===[14,15][i]);
  ck("full_imported_header:"+spec.name,spec.audit_raw.includes(d.header.replace("theorem "+spec.name,"example")+" :="));
  ck("all_imported_arguments:"+spec.name,spec.audit_raw.includes(spec.name+"\n    "+d.arguments.map(x=>x.name).join(" ")));
  ck("audit_identity:"+spec.name,id(spec.audit_raw).computed_git_blob===spec.audit);
  ck("axioms_command:"+spec.name,spec.audit_raw.includes("#print axioms "+spec.module+"."+spec.name));
  ck("no_unproved_source:"+spec.name,!/\b(?:sorry|admit|native_decide|by_contra|norm_num)\b/.test(P.maskComments(source)));
 }
 const first=input.sources[input.specs[0].module],second=input.sources[input.specs[1].module];
 const d1=P.declaration(first,input.specs[0].name),d2=P.declaration(second,input.specs[1].name);
 ck("target_width_only",d1.arguments.find(a=>a.name==="hT").type==="7 ≤ T"&&!d1.arguments.some(a=>a.name!=="hu"&&a.type==="7 ≤ U"));
 ck("same_edge_in_second_caller",same(d2.arguments.slice(0,-1),d1.arguments)&&d2.arguments.at(-1).type==="t 6 = 9");
 ck("retained_first_result",P.flattenRight(P.parseExpression(d2.result).root,"∧")[0].raw===d1.result);
 ck("one_prior_application",d2.proof.split("sixth_eighteen_forces_nongrowing_predecessor").length===2);

 const ng=input.sources["P196.Actual196NongrowthAdjacency.ZeroGapNongrowingTenFourSevenIncomingProfile"];
 const combined=input.sources["P196.Actual196NongrowthAdjacency.ZeroGapTenFourSevenEarlierIncomingProfiles"];
 const oldCell=P.declaration(ng,"nongrowing_cell_balance"),newCell=P.declaration(second,"same_nongrowing_cell_balance");
 ck("literal_existing_cell_helper",same(oldCell.arguments,newCell.arguments)&&oldCell.result===newCell.result&&P.maskComments(oldCell.proof).trim()===P.maskComments(newCell.proof).trim());
 const classifier=P.declaration(combined,"ten_four_seven_earlier_incoming_profiles");
 ck("existing_classifier_interface",classifier.arguments.length===16&&classifier.result.includes("U+1 = T")&&classifier.result.includes("U = T"));
 ck("zero_bit_classifier_specialization",d1.proof.includes("u t U T 0 0 hu hWidth hEdge (by decide) (by decide)"));
 ck("growing_source_room",d1.proof.includes("have hUSix : 6 ≤ U := by omega"));
 ck("actual_delayed_port",d1.proof.includes("extended u U (U-5) =")&&d1.proof.includes("(u 4 + carry u (U-1-4)) % 10"));
 ck("fifth_input_actual_coefficient",d1.proof.includes("have huFour : u 4 = 7 + 9 * e")&&d1.proof.includes("xs.getD 4 0"));
 ck("sixth_actual_reflected_cut",d1.proof.includes("carry u (U-5) = z")&&d1.proof.includes("xs.getD 5 0"));
 ck("bounded_delay_statement",d1.proof.includes("(7 + 9 * e + z) % 10 ≤ 8 := by omega"));
 ck("first_remainder_bound",d1.proof.includes("(u 5 + carry u 5) % 10 < 10")&&d1.proof.includes("Nat.mod_lt _ (by decide)"));
 ck("growing_emission_same_index",d1.proof.includes("folded_emission_overflow u U 5 (by omega) hG")&&d1.proof.includes("rw [hOutput, hDelay] at hEmission"));
 ck("both_physical_cells",d2.proof.includes("same_nongrowing_cell_balance u U 5 hu")&&d2.proof.includes("same_nongrowing_cell_balance u U 6 hu"));
 ck("all_four_actual_next_cut_bounds",["bL6","bL7","bH6","bH7"].every(n=>d2.proof.includes("have "+n+" := carry_bounded")));
 function rhs(name,raw){const start=raw.indexOf("def "+name+" ");if(start<0)throw Error("missing definition");const eq=raw.indexOf(":=",start),end=raw.indexOf("\nprivate theorem",eq);if(eq<0||end<0)throw Error("definition boundary");return P.maskComments(raw.slice(eq+2,end)).trim();}
 const oldCases=P.flattenRight(P.parseExpression(rhs("NongrowingTenFourSevenProfile",ng)).root,"∨");
 const newCases=P.flattenRight(P.parseExpression(rhs("EarlierSevenCellProfile",second)).root,"∨");
 ck("six_old_arms",oldCases.length===6);
 ck("three_new_arms",newCases.length===3);
 const oldBits=oldCases.map(c=>P.flattenRight(c,"∧").slice(0,2).map(x=>x.raw.replace(/\s+/g,"")));
 ck("zero_zero_arms_exact",same(oldBits.slice(0,2),[["a=0","b=0"],["a=0","b=0"]]));
 ck("excluded_c_arm",same(oldBits[2],["a=0","b=1"])&&d2.proof.includes("hC.2.1"));
 ck("excluded_d_e_f_arms",oldBits.slice(3).every(x=>x[0]==="a=1")&&["hD.1","hE.1","hF.1"].every(x=>d2.proof.includes(x)));
 const diag=JSON.parse(input.diagnostic_raw),traces=diag.nongrowing.traces;
 ck("original_diagnostic_identity",id(input.diagnostic_raw).computed_git_blob==="14fb894b687574b6f186eb0784f69298b44d2d78");
 ck("diagnostic_is_not_realization",diag.status==="COMPUTATIONAL_NOT_LEAN"&&!diag.nongrowing.global_word_realization&&!diag.nongrowing.lean_verified);
 function lists(raw){return [...raw.matchAll(/=\s*\[([0-9,\s]+)\]/g)].map(m=>JSON.parse("["+m[1]+"]"));}
 ck("all_three_complete_profile_lists",same(newCases.map(c=>lists(c.raw)),traces.map(t=>[t.input,t.low,t.high])));
 ck("retained_five_cell_prefixes",same(lists(oldCases[0].raw),[traces[0].input.slice(0,5),traces[0].low.slice(0,6),traces[0].high.slice(0,6)])&&
  [1,2].every(i=>same(lists(oldCases[1].raw),[traces[i].input.slice(0,5),traces[i].low.slice(0,6),traces[i].high.slice(0,6)])));

 ck("physical_growing_bit_bounds",combined.includes("r ≤ 1 ∧ s ≤ 1 ∧ e ≤ 1 ∧ z ≤ 1")&&
   first.includes("r, s, e, z, hr, hs, he, hz"));
 for(const [k,t]of traces.entries()){
  ck("trace_arrays:"+k,t.input.length===7&&t.low.length===8&&t.high.length===8&&
    t.input.every(x=>0<=x&&x<=18)&&[...t.low,...t.high].every(x=>x===0||x===1));
  for(let i=0;i<7;i++){
   ck("retained_physical_cell:"+k+":"+i,
    Math.floor((t.input[i]+t.low[i])/10)===t.low[i+1]&&
    Math.floor((t.input[i]+t.high[i+1])/10)===t.high[i]&&
    2*t.input[i]+t.low[i]+t.high[i+1]-10*(t.low[i+1]+t.high[i])===diag.target[i]);
  }
 }
 const foundation=input.sources["P196.Foundations.LychrelDigitSums"];
 const delay=P.declaration(foundation,"folded_delay_update"),emit=P.declaration(foundation,"folded_emission_overflow"),cell=P.declaration(foundation,"folded_carry_transition"),ngEmit=P.declaration(foundation,"next_column_no_overflow");
 ck("exact_delayed_index_api",delay.result==="extended q L (L - (i + 1)) =\n      (q i + carry q (L - 1 - i)) % 10");
 ck("exact_growing_emission_api",emit.result==="nextColumns q L i =\n      (q i + carry q i) % 10 + extended q L (L - i)");
 ck("exact_physical_low_high_api",cell.result.includes("carry q (i + 1) = (q i + carry q i) / 10")&&cell.result.includes("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"));
 ck("exact_ng_balance_api",ngEmit.result.includes("nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i))")&&ngEmit.result.includes("2 * q i + carry q i + carry q (L - 1 - i)"));
 ck("native_not_executed",input.native_executed===false);
 ck("no_author_inverse_claim",input.author_packet_supplied===false&&input.author_inverse_supplied===false);
 const failures=checks.filter(x=>!x.passed);
 return {schema:"p196-incoming-sixth18-seventh9-independent-checks-v1",status:failures.length?"FAIL":"PASS_SOURCE_ONLY",count:checks.length,failed:failures.length,failures,checks,
 scope:{new_sources:2,full_endpoints:2,arities:[14,15],explicit_arguments:29,source_nodes:7,source_edges:7,retained_diagnostic_rows:3,retained_cell_checks:21},
 limitations:["The two full new sources and audits were read; existing supplier public interfaces and profile definitions were reused.","No Lean or kernel execution, original intake, ref mutation, or new scalar search occurred.","Only the21 cells of the three supplied diagnostic rows were recomputed; this is not a realizability proof.","No author inverse or author-verifier packet was supplied or reproduced in this bounded review.","No actual196 lift is asserted by these generic sources."]};
}
