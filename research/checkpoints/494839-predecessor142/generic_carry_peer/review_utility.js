function reviewBoundaryPair(input,pin){
 const checks=[];
 const check=(name,ok,details={})=>{checks.push({name,pass:!!ok,...details});if(!ok)throw Error(name);};
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 function clean(text){let out="",block=0,string=false;for(let i=0;i<text.length;i++){const c=text[i],n=text[i+1];if(block){if(c==="/"&&n==="-"){block++;out+="  ";i++;}else if(c==="-"&&n==="/"){block--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}if(string){out+=c;if(c==="\\"){out+=text[++i]||"";}else if(c==='"')string=false;continue;}if(c==='"'){string=true;out+=c;continue;}if(c==="/"&&n==="-"){block++;out+="  ";i++;continue;}if(c==="-"&&n==="-"){while(i<text.length&&text[i]!=="\n"){out+=" ";i++;}if(i<text.length)out+="\n";continue;}out+=c;}check("balanced_block_comment",block===0);return out;}
 function declarations(text){
  const masked=clean(text);
  const markers=[...masked.matchAll(/^(?:(private)\s+)?(def|theorem|lemma|abbrev|inductive|structure)\s+([A-Za-z_][A-Za-z0-9_'.%]*)|^(?:namespace |end(?:\s|$)|#print |set_option |open |import )/gm)];
  const ds=[];
  for(let i=0;i<markers.length;i++){const m=markers[i];if(!m[2])continue;
   let end=markers[i+1]?.index??masked.length;
   end=m.index+masked.slice(m.index,end).trimEnd().length;
   const full=text.slice(m.index,end),cut=full.indexOf(":=");
   check("subject_definition_separator:"+m[3],cut>=0);
   const type=full.slice(0,cut).trimEnd(),body=full.slice(cut+2).trim();
   ds.push({name:m[3],kind:m[2],private:!!m[1],full,type,body,full_pin:pin(full),type_pin:pin(type),body_pin:pin(body)});
  }return ds;
 }
 const subjects=[],apis=[];
 for(const s of input.subjects){
  check("subject_pin:"+s.module,eq(pin(s.text),s.pin));
  const ds=declarations(s.text);
  check("complete_declaration_count:"+s.module,ds.length===s.identity.declarations.length,{count:ds.length});
  check("declaration_order:"+s.module,eq(ds.map(x=>x.name),s.identity.declarations.map(x=>x.name)));
  for(let i=0;i<ds.length;i++){const a=s.identity.declarations[i],d=ds[i];for(const field of ["full","type","body"])check("whole_"+field+":"+s.module+"."+d.name,a[field]===d[field]);for(const field of ["full_pin","type_pin","body_pin"])check("pin_"+field+":"+s.module+"."+d.name,eq(a[field],d[field]));}
  const imports=[...s.text.matchAll(/^import\s+([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  check("imports:"+s.module,eq(imports,s.identity.imports));
  const prints=[...s.text.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]);
  check("prints_two:"+s.module,prints.length===2);
  check("autoImplicit_false:"+s.module,s.text.includes("set_option autoImplicit false"));
  check("JointChargeSupport_open:"+s.module,/^open .*JointChargeSupport/m.test(s.text));
  check("no_unproved_or_native_shortcut:"+s.module,!/\b(sorry|admit|native_decide)\b/.test(clean(s.text))&&!/^axiom\s/m.test(clean(s.text)));
  subjects.push({module:s.module,source:s.pin,imports,prints,declarations:ds});
 }

 for(const [origin,records]of input.API_sets){
  for(const a of records){const src=input.sources[a.source.git_blob];check("API_source_present:"+origin+":"+a.name,typeof src==="string");check("API_source_pin:"+origin+":"+a.name,eq(pin(src),a.source));check("API_full_text_in_source:"+origin+":"+a.name,src.includes(a.full));check("API_full_pin:"+origin+":"+a.name,eq(pin(a.full),a.full_pin));
   if(a.type!==undefined){check("API_type_pin:"+origin+":"+a.name,eq(pin(a.type),a.type_pin));check("API_type_in_full:"+origin+":"+a.name,a.full.startsWith(a.type));if(typeof a.body==="string"){check("API_body_pin:"+origin+":"+a.name,eq(pin(a.body),a.body_pin));check("API_body_in_full:"+origin+":"+a.name,a.full.endsWith(a.body));}else{check("API_equational_full_record:"+origin+":"+a.name,a.body===null&&a.body_pin===null&&a.type===a.full);}}
   if(a.statement!==undefined)check("API_statement_pin:"+origin+":"+a.name,eq(pin(a.statement),a.statement_pin));
   apis.push({packet:origin,...a});
  }
 }
 const graph={},oldMap=new Map(input.basis.original_records.map(x=>[x.module,x]));
 for(const r of input.graph.original_records){check("original_record:"+r.module,eq(r.record,oldMap.get(r.module)));check("original_imports:"+r.module,eq(r.imports,input.basis.imports[r.module]));graph[r.module]=r.imports;}
 for(const r of input.graph.new_sources){const text=input.sources[r.source.git_blob];check("new_graph_source:"+r.module,eq(pin(text),r.source));const imports=[...text.matchAll(/^import\s+([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));check("new_graph_imports:"+r.module,eq(imports,r.imports));check("new_graph_status:"+r.module,r.status==="NOT_INVOKED");graph[r.module]=imports;}
 const external=new Set(input.basis.external),state=new Map(),order=[];
 function visit(m){if(external.has(m))return;check("resolved:"+m,!!graph[m]);if(state.get(m)===2)return;check("acyclic:"+m,state.get(m)!==1);state.set(m,1);graph[m].forEach(visit);state.set(m,2);order.push(m);}
 visit("P196.W20ScalarT240.CarryTaggedPrefixTransport");
 check("graph_nodes",order.length===89&&Object.keys(graph).length===89);
 check("graph_originals",input.graph.original_records.length===86);
 for(const [m,imports]of Object.entries(graph))for(const dep of imports)if(!external.has(dep))check("topological_edge:"+m+"->"+dep,input.graph.topological_order.indexOf(dep)<input.graph.topological_order.indexOf(m));
 const closure=new Set();function collect(m){if(external.has(m)||closure.has(m))return;closure.add(m);graph[m].forEach(collect);}collect("P196.W20ScalarT240.ClockOneBoundaryCompatibility");
 check("clock_graph85",closure.size===85);
 check("clock_original83",[...closure].filter(m=>oldMap.has(m)).length===83);
 for(const f of input.files){const text=input.sources[f.pin.git_blob];check("packet_file:"+f.packet+":"+f.path,typeof text==="string"&&eq(pin(text),f.pin));}
 const C=subjects[0],T=subjects[1];
 const def=(s,n)=>s.declarations.find(d=>d.name===n);

 check("clock_gate_only_clock1",/if clock t=1 then/.test(def(C,"boundaryCompatible").body));
 check("clock_exact_low_port",def(C,"boundaryCompatible").body.includes("(norm q (leftLow t (cut t))).2≠inward"));
 check("clock_actual_target_depth",def(C,"edge_boundary_compatible").type.includes("(highCarry u R (k-advance t))"));
 check("clock_explicit_positive_bounded_depth",def(C,"edge_boundary_compatible").type.includes("(hk0 : 0<k) (hkw : k≤width)"));
 check("clock_moving_reuse",def(C,"edge_boundary_compatible").body.includes("MovingBoundaryCompatibility.edge_boundary_compatible"));
 check("clock_two_stationary_corners",def(C,"edge_boundary_compatible").body.includes("StationaryNineTail.stationary_nine_tail_impossible")&&def(C,"edge_boundary_compatible").body.includes("StationaryNineTail.stationary_nine_tail_dual_impossible"));
 check("clock_macro_length_bound",def(C,"edge_boundary_compatible").body.includes("(retainedLowTenth% getD_take_before) Q k (k-1) hkQ"));
 check("clock_unwrapped_successor",def(C,"caps_boundary_compatible").type.includes("(ht : t+1<240)")&&def(C,"caps_boundary_compatible").body.includes("rw [Nat.mod_eq_of_lt ht] at edge"));
 check("transport_two_finite_carries",def(T,"taggedStepClaim").body.includes("∀ c d : Fin 2"));
 check("transport_compatible_premise",def(T,"taggedStepClaim").body.includes("boundaryCompatible s q c.val d.val=true →"));
 check("transport_same_target_guard",def(T,"taggedStepClaim").body.includes("guard ((partialRaw s q c.val).drop (advance s))=true →"));
 check("transport_no_scalar_phase_substitution",!def(T,"boundaryCompatible_offset").body.includes("scalarCarry"));
 check("transport_target_bound_from_caps_edge",def(T,"caps_high_carry_le_one").body.includes("caps_edge")&&!def(T,"caps_high_carry_le_one").body.includes("caps_window_partial_edge"));
 check("transport_source_time52",def(T,"caps_tagged_tree_forward_mem").type.includes("(hs : s≤52)"));
 check("transport_actual_source_bit",def(T,"caps_tagged_tree_forward_mem").body.includes("let c : Fin 2 := ⟨inward,Nat.lt_succ_of_le hf.1⟩"));
 check("transport_actual_target_bit",def(T,"caps_tagged_tree_forward_mem").body.includes("let d : Fin 2 := ⟨following,Nat.lt_succ_of_le nextBound⟩"));
 check("transport_target_time_bound",def(T,"caps_tagged_tree_forward_mem").body.includes("have htime : b+(s+1)<240"));
 check("transport_preserves_actual_edge",def(T,"caps_tagged_tree_forward_mem").body.includes("caps_window_partial_edge width rows hc b hb s hs k hk0 hkw"));
 check("transport_certificate_exact_actual_output",def(T,"caps_tagged_tree_forward_mem").body.includes("rw [←hf.2] at certificate"));
 check("transport_contains_soundness",def(T,"caps_tagged_tree_forward_mem").body.includes("PrefixTreeMembership.contains_mem dst (selectTree following dst0 dst1)"));
 return{schema:"p196-clock-one-and-carry-tagged-independent-source-comparison-v1",status:"PASS_SOURCE_MATH_API_NOT_INVOKED",checks,subjects,complete_prior_APIs:apis,graph:{root:input.graph.root,counts:input.graph.counts,original_records:input.graph.original_records,new_sources:input.graph.new_sources,derived_order:order,declared_order:input.graph.topological_order},packet_files:input.files,source_readbacks:Object.entries(input.sources).map(([sha,text])=>({git_blob:sha,...pin(text)})),execution:{Lean:0,model:0,saved_graph_filter:0,original_payload:0,source_mutation:0}};
}