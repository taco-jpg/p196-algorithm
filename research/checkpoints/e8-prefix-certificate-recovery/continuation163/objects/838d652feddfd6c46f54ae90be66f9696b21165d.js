(function verify(input,bodies) {
 "use strict";
 const body=p=>{const s=bodies[p.git_blob];if(typeof s!=="string")throw Error("Missing body "+p.git_blob);return s;};
 const load=k=>{if(k==="RootRecoveryUtilitiesSource")return body(input.hash_helpers.H);throw Error("Unknown utility key");};
 const H=eval(body(input.hash_helpers.H)),G=eval(body(input.hash_helpers.G));
 const canonical=x=>JSON.stringify(H.canon(x)),eq=(a,b)=>canonical(a)===canonical(b);
 const checks=[];const ck=(name,pass,detail={})=>{checks.push({name,pass:!!pass,...detail});};
 for(const f of input.files)ck("full ordinary identity "+f.role,eq(G.textPin(body(f.pin)),f.pin),{pin:f.pin});
 const source=body(input.roles.source),api=JSON.parse(body(input.roles.api)),deps=JSON.parse(body(input.roles.dependencies));
 const parse=eval(body(input.roles.parser)),own=parse(source);
 ck("exact source API identity",eq(api.source,input.roles.source));
 ck("exact source dependency identity",eq(deps.source,input.roles.source));
 ck("exact55 commands",own.length===55&&api.own_declaration_count===55);
 ck("exact2 public endpoints",api.public_types.length===2&&api.public_endpoint_count===2);
 const imports=[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 ck("exact two direct imports",eq(imports,api.imports)&&eq(imports,deps.imports));
 for(const d of api.own_declarations){
  const real=own.find(x=>x.name===d.name);
  ck("own complete declaration "+d.name,!!real&&real.text===d.text&&source.slice(d.start_utf16,d.end_utf16)===d.text);
  ck("own exact header "+d.name,!!real&&real.header===d.header&&source.slice(d.header_start_utf16,d.header_end_utf16)===d.header);
  ck("own header bounds "+d.name,d.start_utf16===d.header_start_utf16&&d.header_end_utf16<=d.end_utf16&&d.header_end_utf16>d.start_utf16);
  ck("own complete hash "+d.name,eq(G.textPin(d.text),d.pin)&&eq(G.textPin(d.header),d.header_pin));
 }
 for(const d of api.complete_consumed_supplier_spans){
  const src=body(d.source),real=parse(src).find(x=>x.name===d.name);
  ck("supplier complete command "+d.role+"."+d.name,!!real&&real.text===d.text&&src.slice(d.start_utf16,d.end_utf16)===d.text);
  ck("supplier complete header "+d.role+"."+d.name,!!real&&real.header===d.header&&src.slice(d.header_start_utf16,d.header_end_utf16)===d.header);
  ck("supplier header containment "+d.role+"."+d.name,d.header_end_utf16<=d.end_utf16&&d.header_start_utf16===d.start_utf16);
  ck("supplier span hashes "+d.role+"."+d.name,eq(G.textPin(d.text),d.pin)&&eq(G.textPin(d.header),d.header_pin));
 }
 for(const p of api.public_types){
  ck("public complete type "+p.name,source.slice(p.header_start_utf16,p.header_end_utf16)===p.header&&eq(G.textPin(p.header),p.header_pin));
  ck("public SAME width8 suffix contract "+p.name,p.header.includes("(hk : 0<k)")&&p.header.includes("ReturningRightCaps (304*k) R")&&p.header.includes("(hw : (R 0).length=8)")&&p.header.includes("(ha : capCell k R 9 4=6)")&&p.header.includes("(hb : capCell k R 9 3=10)")&&p.header.includes("(hc : capCell k R 9 2=10)")&&p.header.includes("(hd : capCell k R 9 1=6)"));
 }
 ck("first exclusion endpoint exact",api.public_types[0].header.endsWith("capCell k R 9 5≠10 :="));
 ck("second upper-bound endpoint exact",api.public_types[1].header.endsWith("capCell k R 9 5≤9 :="));
 for(const token of ["sorry","admit","axiom","native_decide","unsafe","run_tac","implemented_by"]){
  ck("forbidden token absent "+token,!new RegExp("\\b"+token+"\\b").test(source));
 }
 ck("two exact axiom audits",(source.match(/^#print axioms /gm)||[]).length===2);
 const oldDeps=JSON.parse(body(input.roles.fifth_dependencies)),required=JSON.parse(body(input.roles.required104)),master=JSON.parse(body(input.roles.sixth_master));
 ck("104 complete canonical base records",Object.keys(deps.complete_accepted_base_records).length===104);
 const position=Object.fromEntries(deps.full_logical_order.map((m,i)=>[m,i]));
 ck("107 distinct logical nodes",deps.full_logical_order.length===107&&new Set(deps.full_logical_order).size===107);
 for(const [m,r]of Object.entries(deps.complete_accepted_base_records)){
  ck("exact required104 record "+m,eq(r,required.records[m]));
  ck("exact Fifth base record "+m,eq(r,oldDeps.complete_accepted_records[m]));
  ck("exact Sixth master record "+m,eq(r,master.verified_import_bindings[m]));
  for(const p of r.imports)if(position[p]!==undefined)ck("dependency before consumer "+p+" -> "+m,position[p]<position[m]);
 }
 for(const s of api.complete_supplier_source_files){
  ck("supplier imports exact "+s.role,eq([...body(s.pin).matchAll(/^import (.+)$/gm)].map(m=>m[1]),s.imports));
  const r=deps.complete_accepted_base_records[s.module];if(r)ck("supplier source digest in accepted record "+s.role,r.source_sha256===s.pin.sha256);
 }
 const acc=JSON.parse(body(input.roles.sixth_acceptance)),sm=deps.separately_accepted_Sixth.module;
 ck("Sixth accepted exact source/object",eq(acc.source,deps.separately_accepted_Sixth.source)&&eq(acc.object,deps.separately_accepted_Sixth.object));
 ck("Sixth full source binding exact",eq(master.new_source_bindings[sm],deps.separately_accepted_Sixth.complete_original_source_binding));
 ck("Sixth full passed target exact",eq(master.targets[sm],deps.separately_accepted_Sixth.complete_original_target_receipt)&&master.targets[sm].status==="passed");
 ck("frozen Fifth pending authoring history preserved",deps.pending_Fifth.root_acceptance===null&&deps.pending_Fifth.accepted_object===null&&deps.pending_provider_count===1);
 ck("no runtime-map union",deps.actual_runtime_input===null&&!deps.input_map_union&&!deps.compatible_input_bound&&!deps.compiled);
 const fifthAdmission=JSON.parse(body(input.roles.fifth_acceptance)),fifthRequired=JSON.parse(body(input.roles.fifth_current_required104)),addendum=JSON.parse(body(input.roles.acceptance_addendum));
 ck("current Fifth root accepted",fifthAdmission.status==="ACCEPTED_STRICT_NATIVE_SAME_OBJECT_REPLAY_IMPORTED_AXIOM_AUDIT"&&eq(fifthAdmission.source,deps.pending_Fifth.source));
 ck("addendum binds exact root receipt",eq(addendum.accepted_Fifth.root_acceptance,input.roles.fifth_acceptance));
 ck("addendum keeps source exact",addendum.source_bytes_changed===false&&addendum.applies_to.some(x=>eq(x.source,input.roles.source)&&eq(x.api,input.roles.api)&&eq(x.dependencies,input.roles.dependencies)));
 ck("current106 accepted logical suppliers",addendum.current_logical_status.total_accepted_suppliers===106&&addendum.current_logical_status.pending_providers===0&&addendum.current_logical_status.target_status==="UNCOMPILED");
 ck("current combined map remains null",addendum.combined_Fifth_Sixth_runtime_map===null&&!addendum.runtime_map_union&&!addendum.compatible_runtime_input_bound);
 for(const [m,r]of Object.entries(deps.complete_accepted_base_records))ck("exact newly accepted Fifth base104 "+m,eq(r,fifthRequired.records[m]));
 for(const p of fifthAdmission.public_types){const d=api.complete_consumed_supplier_spans.find(x=>p.name.endsWith("."+x.name));ck("accepted Fifth public type "+p.name,!!d&&d.header===p.header&&eq(d.header_pin,p.pin));}
 const fi=JSON.parse(body(input.roles.finite_input)),saved=JSON.parse(body(input.roles.finite_result));
 ck("frozen input/program/result exact pins",eq(api.finite_bindings.input,input.roles.finite_input)&&eq(api.finite_bindings.evaluator,input.roles.finite_evaluator)&&eq(api.finite_bindings.complete_result,input.roles.finite_result));
 const repeated=eval(body(input.roles.finite_evaluator))(fi);
 ck("complete frozen evaluator reproduction",eq(repeated,saved));
 ck("finite27436 inputs",repeated.preimage_case_count===27436);
 ck("finite266 antecedents",repeated.solution_count===266);
 ck("exact21 triples",repeated.triples.length===21&&eq(repeated.triples,api.actual_attachment.phase9_complete_triples));
 ck("literal actual bulk ports",repeated.portCheck&&repeated.ports.exit8===0&&repeated.ports.exit9===1&&repeated.ports.previous8===0);
 const cf=repeated.fields;const idx=Object.fromEntries(cf.map((x,i)=>[x,i]));
 for(let head=0;head<19;head++){
  const rows=repeated.preimageCases.filter(x=>x[0]===head);const errs=[];
  for(const row of rows){
   const c=Object.fromEntries(cf.map((k,i)=>[k,row[i]]));
   const first=c.v%10+(Math.floor((c.v+Math.floor((c.u+Math.floor((c.p+Math.floor((c.z+c.r)/10))/10))/10))/10)%10);
   const second=(c.u+Math.floor(c.v/10))%10+(c.v+Math.floor((c.u+Math.floor((c.p+Math.floor((c.z+c.r)/10))/10))/10))%10;
   const third=(c.p+Math.floor((c.u+Math.floor(c.v/10))/10))%10+(c.u+Math.floor((c.p+Math.floor((c.z+c.r)/10))/10))%10;
   const fourth=(c.z+Math.floor((c.p+Math.floor((c.u+Math.floor(c.v/10))/10))/10))%10+(c.p+Math.floor((c.z+c.r)/10))%10;
   const ep=Math.floor((second+Math.floor((first+1)/10))/10);
   if(first!==c.a||second!==c.b||third!==c.q||fourth!==c.y||ep!==c.e9)errs.push(row);
  }
  ck("Lean scalar expression agreement head"+head,rows.length===1444&&errs.length===0,{case_count:rows.length,failures:errs});
  const td=own.find(x=>x.name==="image_table_"+head);
  ck("ordinary finite theorem head"+head,!!td&&td.text.includes("∀ u p : Fin 19, ∀ r : Fin 2")&&td.text.includes("imageImplication "+head+" u.val p.val 1 r.val ∧")&&td.text.includes("imageImplication "+head+" u.val p.val 10 r.val")&&td.text.includes("unfold imageImplication imageCover firstImage secondImage thirdImage fourthImage")&&td.text.includes("\n  decide"));
 }
 const cover=own.find(d=>d.name==="imageCover");
 const stated=[...cover.text.matchAll(/\(a=(\d+) ∧ b=(\d+) ∧ q=(\d+)\)/g)].map(m=>m.slice(1).map(Number));
 ck("finite cover exactly source disjunction",eq(stated,repeated.triples));
 const generated=eval(body(input.roles.source_builder))(body(input.roles.source_template),saved);
 ck("complete Lean source builder reproduction",generated===source);
 ck("source template is not a theorem import",!imports.some(x=>x.includes("WidthSeven"))&&!deps.full_logical_order.some(x=>x.includes("WidthSeven")));
 const frameSource=body(api.complete_supplier_source_files.find(x=>x.role==="Frames").pin);
 const start=frameSource.indexOf("def frames : List Frame := ["),end=frameSource.indexOf("\n]\n",start)+2;
 const frames=[...frameSource.slice(start,end).matchAll(/\{([^{}]*)\}/g)].map(m=>Object.fromEntries([...m[1].matchAll(/([A-Za-z0-9]+)\s*:=\s*(\[[^\]]*\]|true|false|\d+)/g)].map(x=>[x[1],x[2][0]==="["?JSON.parse(x[2]):x[2]==="true"?true:x[2]==="false"?false:Number(x[2])])));
 ck("literal76 frames exact",frames.length===76&&eq(frames,fi.physical_frames));
 let windows=0,rightFailures=0,bulkFailures=0;
 for(let i=0;i<repeated.continuations.length;i++){
  const path=repeated.continuations[i],pd=own.find(x=>x.name==="path_"+i+"_impossible");
  ck("path initial exact "+i,pd.text.includes("(h9 : U 9=["+path.initial.join(",")+"])"));
  for(const step of path.trace){
   ck("same-source whole row "+i+"/"+step.phase,eq(step.source_row,step.phase===9?repeated.ports.word9.concat(path.initial):path.trace.find(x=>x.phase===step.phase-1).target_row));
   if(step.phase===15)ck("actual crop15 targetLeft "+i,eq(step.frame.targetLeft,[16])&&step.frame.targetLeft.length===1);
   if(step.accepted){
    windows++;
    const a="["+step.source_cap.join(",")+"]",b="["+step.target_cap.join(",")+"]";
    ck("literal actual edge "+i+"/"+step.phase,pd.text.includes("apply unique_cap_successor "+step.phase+" "+a+" (U "+(step.phase+1)+") "+b));
    ck("complete accepted window equality "+i+"/"+step.phase,eq(step.window,step.frame.targetLeft.concat(step.expected_next_word,step.target_cap,step.frame.targetRight)));
   }else{
    ck("first failure is final only "+i,step===path.trace.at(-1)&&step.phase===path.first_failure);
    if(!step.checks.target_bulk){
     bulkFailures++;const q=step.target_row.slice(0,8).findIndex((x,j)=>x!==step.expected_next_word[j]),raw=q+step.frame.targetLeft.length;
     ck("actual bulk contradiction "+i,pd.text.includes("W.getD "+raw+" 0")&&pd.text.includes("change "+step.window[raw]+"="+step.expected_next_word[q]+" at bad"));
    }else{
     rightFailures++;ck("actual right-suffix contradiction "+i,pd.text.includes("W.reverse.getD 0 0")&&pd.text.includes("simp only [List.reverse_append] at bad")&&pd.text.includes("change "+step.window.at(-1)+"="+step.frame.targetRight[0]+" at bad"));
    }
   }
  }
 }
 ck("all21 paths excluded by20",repeated.all_declared_paths_fail&&repeated.continuations.every(x=>x.first_failure<=20));
 ck("103 exact full-frame equalities",windows===103&&api.finite_bindings.closed_window_equalities===103);
 ck("19 bulk and2 right failures",bulkFailures===19&&rightFailures===2);
 ck("actual current cells fit16",api.actual_attachment.preimage_current_full_indices.every(j=>0<j&&j<16)&&api.actual_attachment.preimage_following_reverse_scan===12);
 ck("exact fifth and sixth index conversion",source.includes("A 8 3=1 ∨ A 8 3=10")&&source.includes("sixthLastLowAtNine k R=L 9 2"));
 ck("explicit append association",source.includes("simpa only [List.append_assoc] using hwin.symm.trans hz"));
 ck("explicit induction premise",source.includes("revert h\n  induction A"));
 ck("no Seventh proof imported",!imports.some(x=>x.includes("Seventh"))&&!deps.Seventh_imported);
 const parent=JSON.parse(body(input.roles.parent));
 ck("fixed root161 parent",parent.sha===input.parent.commit&&parent.tree.sha===input.parent.tree);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.e8-width-eight-upper-tail-static-review.v1",status:failed.length?"FAIL":"PASS_SOURCE_ONLY_UNCOMPILED",
   check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,
   Lean_compiled:false,accepted_proof_replayed:false,original_acquisition:false,new_accepted_theorem:false};
})
