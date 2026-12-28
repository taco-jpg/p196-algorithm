function verifyThreeTwelve(inputs,H,G,staticInputs) {
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const ck=(check,ok,detail)=>{if(!ok)throw Error(check);checks.push({check,result:"PASS",detail});};
 const pin=(name,t,p)=>ck("pin:"+name,eq(G.textPin(t),p),p);
 ck("complete-input-roles",staticInputs.schema==="p196.e8.three-twelve-prefix.static-inputs.v1"&&eq(Object.keys(inputs).sort(),staticInputs.inputs.map(x=>x.key).sort()),staticInputs.inputs.map(x=>x.key));
 for(const f of staticInputs.inputs)pin("ordinary-input:"+f.key,inputs[f.key],f.pin);
 const S=inputs.source,A=JSON.parse(inputs.api),D=JSON.parse(inputs.dependencies),I=JSON.parse(inputs.reuse_inverse),M=JSON.parse(inputs.crop_map),R=JSON.parse(inputs.required_bindings),P=JSON.parse(inputs.prefix_adoption),T=JSON.parse(inputs.prefix_tuple);
 const parse=function parseDeclarations(text,module) {
 const re=/^(private )?(def|abbrev|theorem|structure) ([A-Za-z0-9_']+)/gm;
 const ms=[...text.matchAll(re)];
 return ms.map((m,i)=>{
   let end=i+1<ms.length?ms[i+1].index:text.length;
   const tail=text.slice(m.index,end);
   const stops=[tail.indexOf("\n#print"),tail.indexOf("\nend ")].filter(x=>x>=0);
   if(stops.length)end=m.index+Math.min(...stops);
   let definition=text.slice(m.index,end).trimEnd();
   const doc=definition.lastIndexOf("\n/--");
   if(doc>=0)definition=definition.slice(0,doc).trimEnd();
   const offset=definition.indexOf(":=");
   const where=definition.indexOf(" where");
   const sep=offset>=0?offset:where>=0?where:definition.length;
   const header=definition.slice(0,sep).trimEnd();
   return {module,name:m[3],kind:m[2],private:Boolean(m[1]),start_utf16:m.index,end_utf16:m.index+definition.length,type_end_utf16:m.index+header.length,header,definition,header_pin:G.textPin(header),definition_pin:G.textPin(definition)};
 });
};
 pin("source",S,{git_blob:"2a5678fe679b7779f14f6f52c7ded853c2379518",sha256:"f9433d35f568e90b0b2955398d44022777f6810b49b497e069025893a07fac8a",bytes:22147});
 pin("PrefixClock-adoption",inputs.prefix_adoption,D.separate_accepted_prefix_clock.root_adoption);
 pin("PrefixClock-tuple",inputs.prefix_tuple,D.separate_accepted_prefix_clock.native_tuple);
 const own=parse(S,A.module),pub=own.filter(x=>x.kind==="theorem"&&!x.private),by=Object.fromEntries(own.map(x=>[x.name,x.definition]));
 ck("complete-own-declarations",own.length===18&&eq(own,A.declarations),own.map(x=>x.name));
 ck("one-complete-public-type",pub.length===1&&pub[0].header===A.public_types[0].header&&eq(G.textPin(pub[0].header),A.public_types[0].pin),A.public_types);
 for(const t of ["(hk : 0<k)","ReturningRightCaps (304*k) R","(hw : 4<=(R 0).length)","8=3 ∨ cell (fullRow k R 8) 8=12","10=18","11=18"])ck("public-premise:"+t,pub[0].header.includes(t),t);
 ck("no-public-second-coefficient-bound",!pub[0].header.includes("9=")&&!pub[0].header.includes("b :"),"Actual cell_bound supplies it.");
 ck("one-direct-import",eq([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion"]),A.imports);
 for(const t of ["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"])ck("option:"+t,S.includes(t),t);
 ck("raw-compiler-token-guard",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(S),"No prohibited raw guard token.");
 ck("one-public-audit-print",(S.match(/^#print axioms /gm)||[]).length===1&&S.includes("#print axioms returning_phase_eight_three_or_twelve_eighteen_pair_impossible"),"One endpoint.");
 for(const n of ["row9_shape_certificate","row9_filter_certificate"])ck("ordinary-decide:"+n,by[n].endsWith("  decide"),"Closed finite Bool/Fin decision.");
 for(const d of own){pin("own-header:"+d.name,d.header,d.header_pin);pin("own-body:"+d.name,d.definition,d.definition_pin);ck("own-span:"+d.name,S.slice(d.start_utf16,d.end_utf16)===d.definition,[d.start_utf16,d.end_utf16]);}
 const providers={};
 for(const s of A.supplier_sources){const t=inputs["supplier:"+s.module];pin("full-supplier:"+s.module,t,s.source);providers[s.module]=parse(t,s.module);ck("accepted-supplier-source:"+s.module,s.module===P.module?eq(s.source,P.source):M[s.module]?.source_sha256===s.source.sha256,s.source);}
 ck("supplier-span-count",A.consumed_supplier_spans.length===39&&A.consumed_supplier_span_count===39,39);
 for(const d of A.consumed_supplier_spans)ck("full-supplier-span:"+d.module+"."+d.name,eq(providers[d.module].find(x=>x.name===d.name),d)&&inputs["supplier:"+d.module].slice(d.start_utf16,d.end_utf16)===d.definition,{header:d.header_pin,body:d.definition_pin});
 const macros=[...S.matchAll(/^macro "[^"]+" : term =>\n  pure \(Lean\.mkIdent \(Lean\.mkPrivateNameCore\n    [^\n]+\n    [^\n]+\)\)/gm)].map(x=>x[0]);
 ck("complete-private-alias-count",macros.length===27&&A.exact_private_aliases.length===27,27);
 for(const a of A.exact_private_aliases){pin("alias:"+a.alias,a.macro_text,a.macro_pin);ck("exact-alias-text:"+a.alias,macros.includes(a.macro_text)&&a.macro_text.includes(String.fromCharCode(96)+a.module+"\n")&&a.macro_text.includes(String.fromCharCode(96)+a.name+"))"),{module:a.module,name:a.name});const d=providers[a.module].find(x=>x.name===a.supplier_declaration);ck("full-alias-provider:"+a.alias,!!d&&eq(d.definition_pin,a.supplier_definition_pin)&&eq(G.textPin(inputs["supplier:"+a.module]),a.supplier_source),a.supplier_definition_pin);if(a.generated_projection)ck("structure-projection:"+a.alias,d.kind==="structure"&&d.definition.includes("  "+a.generated_projection+" :"),a.generated_projection);}
 ck("explicit-private-projections",!/\btr\.(high|low|high_bits|step|left_low|even_bulk)\b/.test(S),"Named A/L/H private projection aliases.");
 ck("three-reverse-equations",[" u 11 "," u 10 "," u 9 "].every(x=>by.actual_second_high.includes(x))&&by.actual_second_high.includes("simpa only [secondHigh,prefix,h11,h10] using h9"),"H(u,9) is the exact nested quotient from H(u,12).");
 ck("four-cell-low-chain",["change L u 9=","change L u 10=","change L u 11="].every(x=>by.actual_quad_step.includes(x)),"One L(u,8) inlet.");
 ck("four-cell-high-chain",["change H u 11=","change H u 10=","change H u 9=","change H u 8="].every(x=>by.actual_quad_step.includes(x)),"One H(u,12) successor scan.");
 ck("exact-even-clock-bulk",by.actual_quad_step.includes("u=8 ∨ u=10 ∨ u=12 ∨ u=14")&&by.actual_quad_step.includes("A u 7=0")&&by.actual_quad_step.includes("existingThreeTwelveEvenBulk"),"Accepted even_bulk specialization.");
 for(const u of [9,10,11,12])ck("same-edge:"+u,by.actual_row9_filter.includes("actual_quad_step A L H tr "+u+" (by decide) (by decide)"),[u,u+1]);
 for(const u of [9,10,11,12,13])ck("same-scan:"+u,by.actual_row9_filter.includes("⟨H "+u+" 12,")&&by.actual_row9_filter.includes(" tr) "+u+" 12"),[u,12]);
 const th=pub[0].definition;
 for(const t of ["existingThreeTwelveActualTrace k R hk h hw","existingThreeTwelveCellBound (fullRow k R 8)","(existingLocalColumnEdge k R hk h 8).1 9","returning_phase_eight_first_cap_range k R hk h","returning_first_cap_before_crop_profile k R hk h"])ck("actual-supplier:"+t,th.includes(t),t);
 for(const [n,t]of [["p9","range.2"],["p11","crop.2.2.2.2.2"],["p13","crop.2.2.2.1"],["final-high","crop.2.1"]])ck("port:"+n,th.includes("exact "+t)||th.includes(":= "+t),t);
 const at=providers[P.module].find(x=>x.name==="actual_prefix_trace").definition;
 ck("width4-current-vs-scan",at.includes("(hw : 4≤(R 0).length)")&&at.includes("8+(R 0).length")&&at.includes(" j (by rw [length]; omega)"),{current:[8,9,10,11],successor_scan:12,width4_length:12});

 const prefixText=inputs["supplier:"+P.module];
 ck("three-reused-continuations",I.wrappers.length===3&&I.accepted_source_modified===false,3);
 for(const w of I.wrappers){
  ck("before-wrapper-full:"+w.accepted_wrapper,prefixText.includes(w.before),w.before_pin);pin("before-wrapper:"+w.accepted_wrapper,w.before,w.before_pin);
  ck("after-wrapper-full:"+w.new_wrapper,by[w.new_wrapper]===w.after,w.after_pin);pin("after-wrapper:"+w.new_wrapper,w.after,w.after_pin);
  let f=w.before,r=w.after;
  for(const z of [...w.regions].reverse()){
   ck("before-region:"+w.new_wrapper+":"+z.before_start_utf16,w.before.slice(z.before_start_utf16,z.before_start_utf16+z.before.length)===z.before,z.before_pin);
   ck("after-region:"+w.new_wrapper+":"+z.after_start_utf16,w.after.slice(z.after_start_utf16,z.after_start_utf16+z.after.length)===z.after,z.after_pin);
   f=f.slice(0,z.before_start_utf16)+z.after+f.slice(z.before_start_utf16+z.before.length);
   r=r.slice(0,z.after_start_utf16)+z.before+r.slice(z.after_start_utf16+z.after.length);
  }
  ck("exact-wrapper-forward:"+w.new_wrapper,f===w.after,w.after_pin);
  ck("exact-wrapper-reverse:"+w.new_wrapper,r===w.before,w.before_pin);
 }
 for(const[x,key]of [[4,"3_10"],[6,"3_12"],[7,"3_4"]]){
  const w=by["row9_"+x+"_port_zero"];
  for(let u=9;u<=14;u++)ck("unchanged-step-call:"+key+":"+u,w.includes("existingThreeTwelve_step_"+key+"_"+u+"\n")&&A.consumed_supplier_spans.some(s=>s.name==="step_"+key+"_"+u),{x,u});
  ck("no-old-even8-reproof:"+key,!w.includes("step_"+key+"_8"),"New actual even8 reduction selects the accepted phase9 continuation.");
 }
 const F=(new Function(inputs.scalar_code))(),E=JSON.parse(inputs.scalar_evidence);
 ck("finite-case-counts",F.shapes.length===152&&F.filters.length===192&&E.shape_cases===152&&E.filter_cases===192,{shape:152,filter:192});
 for(let i=0;i<F.shapes.length;i++)ck("closed-shape:"+i,eq(F.shapes[i],E.shape_records[i]),F.shapes[i]);
 for(let i=0;i<F.filters.length;i++)ck("closed-filter:"+i,eq(F.filters[i],E.filter_records[i]),F.filters[i]);
 ck("Crop623-complete-count",Object.keys(M).length===623,623);
 ck("required101-complete-count",R.records.length===101&&D.complete_original_required_records.length===101,{original:100,crop:1});
 const rb=Object.fromEntries(R.records.map(x=>[x.module,x]));
 for(const r of D.complete_original_required_records){
  const m=r.module,a=rb[m];
  ck("exact-accepted-record:"+m,eq(r.complete_accepted_record,M[m])&&eq(r.complete_accepted_record,a.complete_accepted_record),{source_sha256:M[m].source_sha256,object_sha256:M[m].object_sha256,imports:M[m].imports});
  ck("exact-source-carrier:"+m,eq(r.exact_source_carrier,a.source_original)&&r.exact_source_carrier.sha256===M[m].source_sha256,r.exact_source_carrier);
  ck("exact-object-carrier:"+m,eq(r.exact_object_carrier,a.object_original)&&r.exact_object_carrier.sha256===M[m].object_sha256,r.exact_object_carrier);
 }
 ck("accepted-PrefixClock-pair",eq(P.source,D.separate_accepted_prefix_clock.source)&&eq(P.object,D.separate_accepted_prefix_clock.object)&&eq(T.source,P.source)&&eq(T.object,P.object),{source:P.source,object:P.object});
 ck("accepted-PrefixClock-status",P.status==="ACCEPTED_EXACT_ONE_MODULE_ONE_ENDPOINT"&&P.accepted_module_count===1&&P.accepted_endpoint_count===1,P.status);
 ck("accepted-PrefixClock-type",D.separate_accepted_prefix_clock.public_type===P.exact_public_type&&eq(D.separate_accepted_prefix_clock.public_type_pin,P.exact_type_pin),P.exact_type_pin);
 ck("accepted-PrefixClock-proof-receipts",eq(D.separate_accepted_prefix_clock.target_receipt,P.target_receipt)&&eq(D.separate_accepted_prefix_clock.master_receipt,P.master_receipt),{target:P.target_receipt,master:P.master_receipt});
 ck("accepted-PrefixClock-publication-qualification",D.separate_accepted_prefix_clock.original_publication.collector.status==="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"&&D.separate_accepted_prefix_clock.original_publication.collector.committed_original_rows===1950&&D.separate_accepted_prefix_clock.original_publication.collector.prepared_uncommitted_rows===3,"Native proof carriers were committed before late401; originals never retried.");
 const closure={},tool=new Set(),active=new Set(),seen=new Set(),order=[];
 for(const r of D.complete_original_required_records)closure[r.module]=r.complete_accepted_record.imports;
 closure[P.module]=[...prefixText.matchAll(/^import (.+)$/gm)].map(m=>m[1]);closure[A.module]=[P.module];
 function visit(m){if(!m.startsWith("P196.")){tool.add(m);return;}if(seen.has(m))return;if(active.has(m))throw Error("cycle "+m);if(!closure[m])throw Error("missing "+m);active.add(m);for(const p of closure[m])visit(p);active.delete(m);seen.add(m);order.push(m);}
 visit(A.module);
 ck("exact-logical-closure",seen.size===103&&eq(order,D.logical_order),{count:seen.size,toolchain:[...tool].sort()});
 ck("exact-toolchain-imports",eq([...tool].sort(),D.toolchain_imports),D.toolchain_imports);
 ck("accepted-only-providers",D.pending_mathematical_provider_count===0&&D.complete_project_prerequisite_count===102,{accepted:102,pending:0});
 ck("no-fabricated-runtime-union",D.runtime_input_map===null&&D.runtime_input_intake===null&&!(P.module in M)&&D.separate_accepted_prefix_clock.in_original_crop623_map===false,"Future admitted PrefixClock-on-Crop input is still required.");
 for(const[k,v]of Object.entries(D.actions))ck("zero-action:"+k,v===0,0);
 return {schema:"p196.e8.three-twelve-prefix.author-static-checks.v1",status:"PASS_SOURCE_API_ARITHMETIC_BINDINGS_ONLY_UNCOMPILED",source:A.source,check_count:checks.length,checks,compiler_called:false,native_result:null};
}
