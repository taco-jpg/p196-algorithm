function verifyOriginal18RootReview(E){
 const I=JSON.parse(E.author_input_raw),T=JSON.parse(I.files.types.content),C=JSON.parse(I.files.closure.content);
 const U=Function(E.byte_utility+";return P196RawDataBytes;")(),checks=[],ok=(c,n)=>{if(!c)throw Error(n);checks.push(n);},eq=(a,b,n)=>ok(U.equalLosslessValues(a,b),n);
 const ident=s=>U.rawIdentity(U.utf8Encode(s)),src=I.files.source.content,audit=I.files.audit.content;
 eq(ident(src),{bytes:10161,computed_git_blob:"254eb6011bb13c1f810802806d08f833a73cbe79",sha256:"f3192b5a1ac5b134c8a618bd47fd37cf95fff59ebf35581b7ca9d29dc506be22"},"complete selected source");
 eq(ident(audit),{bytes:3068,computed_git_blob:"05700842f2537906fcd29b5677f8362b461a5358",sha256:"53ca90b095229d8f7de0fb12da481a603cbf09f47aaf33944b80ffa187b4a0de"},"complete selected imported audit");
 for(const [name,r] of Object.entries(I.files))eq(ident(r.content),{bytes:r.bytes,computed_git_blob:r.git_blob,sha256:r.sha256},"complete artifact "+name);
 ok(src.includes(T.full_header+" := by"),"literal complete theorem header");
 ok(audit.includes(T.imported_example_header+" := by"),"literal complete imported header");
 const args=["t","K","e13","f13","u17c","v17c","w17c","H17c","x13","p14c","q15c","r16c","a17c","hK","hRows","he","hPrefix","hwOne"];
 eq(T.arguments.map(a=>a.name),args,"all eighteen explicit callers");
 const callerPart=s=>s.slice(s.indexOf("\n    ("),s.indexOf(") :\n")+1);
 eq(callerPart(T.full_header),callerPart(T.parent_full18_header),"entire original caller prefix unchanged");
 eq(T.result_fields.slice(0,13),T.parent_result_fields,"all thirteen transport fields preserved literally");
 eq([T.result_fields.length,T.guarded_predecessor_fields.length],[14,13],"complete expanded result scope");
 ok(T.result_fields[13].includes("u17c = 0")&&T.result_fields[13].includes("∃ d"),"first-bit selection remains in conclusion");
 ok(!T.arguments.some(a=>a.type.includes("110")||a.type==="u17c = 0"||a.type.includes("Canonical (orbit")),"no new age, selected-bit or canonical-x13 premise");
 ok(src.includes("have hRowsCopy := hRowsOld")&&src.includes("exact ⟨hRowsOld,"),"same original donor facts retained");
 ok(src.includes("have hvOne : v17c = 1 := by omega"),"retained w<=v and w=1 force v=1");
 ok(src.includes("actual196_ten_four_fifteen_nine_small_fifth_incoming_nine\n        (t-17) a17c"),"existing selector consumes the same a17c");
 ok(src.includes("simpa only [show t-17-1 = t-18 by omega] using hdBefore"),"predecessor time shift is exact Nat subtraction");
 ok(src.includes("actual196_five_two_seven_nine_fifth_exact_nine\n        (t-18) d"),"exact-nine supplier consumes the same selected d");
 ok(src.includes("folded_carry_transition")&&src.includes("rw [hindex, hd4, hdh4] at htransition"),"physical reflected fifth recurrence applied");
 ok(src.includes("folded_emission_no_overflow")&&src.includes("rw [hda 4 (by omega), hindex, hd4, hdl4, hdh5] at hem"),"same finite join used in actual emission");
 ok(src.includes("heZero, ha4nine, hxFourth, hd4, hdh5"),"all five strengthened fifth conclusions returned");
 eq([C.nodes.length,C.edges.length],[22,31],"complete selected import graph");
 const modules=new Set(C.nodes.map(n=>n.module)),edges=[];
 for(const n of C.nodes){
   const raw=I.source_closure_bodies[n.module];ok(typeof raw==="string","full dependency body "+n.module);
   eq(ident(raw),{bytes:n.bytes,computed_git_blob:n.git_blob,sha256:n.sha256},"exact dependency identity "+n.module);
   const imports=[...raw.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
   eq(imports,n.imports,"literal complete imports "+n.module);
   for(const dep of imports){ok(dep==="Std"||modules.has(dep),"closed import "+n.module+" -> "+dep);if(modules.has(dep))edges.push({from:n.module,to:dep});}
 }
 const sortEdges=x=>x.map(e=>e.from+" -> "+e.to).sort();eq(sortEdges(edges),sortEdges(C.edges),"all graph edges derived from whole sources");
 const pos=new Map(C.topological_order.map((m,i)=>[m,i]));eq(pos.size,22,"unique complete topological order");
 for(const e of edges)ok(pos.get(e.to)<pos.get(e.from),"dependency order "+e.from+" -> "+e.to);
 eq(C.selected_definition.source,"f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4","clock18 version explicitly selected");
 eq(C.selected_definition.historical_source,"babc3348d95c38e983c948a7913ece850b6a7bda","historical stronger premise separately recorded");
 eq(C.selected_definition.accepted_object_substitution,false,"no historical object substitution");
 eq([C.runtime_base,C.provider_carrier,C.native_run],[null,null,null],"no native authority inferred");
 eq(I.complete_inverse.counts,{complete_creations:7,header_correspondences:2,creation_header_stages:10,creation_header_positions:10,literal_projection_copies:1,dependency_selection_comparisons:1},"complete positioned inverse inventory");
 eq(JSON.parse(E.author_actual_result_raw),JSON.parse(E.author_expected_result_raw),"already executed author250 result exact");
 return {schema:"p196-root179-original18-independent-source-review-v1",status:"PASS_SOURCE_ONLY",checks:checks.length,failed:0,details:checks,source:"254eb6011bb13c1f810802806d08f833a73cbe79",audit:"05700842f2537906fcd29b5677f8362b461a5358",full_arguments:18,source_corrections:0,lean_executed:false,global12_projection:false,qualification:"Independent complete source and mathematical-composition review. Public callers, same witnesses, carry recurrence and dependency versions checked. Actual Lean compilation remains required."};
}
