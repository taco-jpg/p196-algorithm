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
 ck("exact16 commands",own.length===16&&api.own_declaration_count===16);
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
  ck("public SAME width7 suffix contract "+p.name,p.header.includes("(hk : 0<k)")&&p.header.includes("ReturningRightCaps (304*k) R")&&p.header.includes("(hw : (R 0).length=7)")&&p.header.includes("(ha : capCell k R 9 4=6)")&&p.header.includes("(hb : capCell k R 9 3=10)")&&p.header.includes("(hc : capCell k R 9 2=10)")&&p.header.includes("(hd : capCell k R 9 1=6)"));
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
 ck("Fifth remains pending",deps.pending_Fifth.root_acceptance===null&&deps.pending_Fifth.accepted_object===null&&deps.pending_provider_count===1);
 ck("no runtime-map union",deps.actual_runtime_input===null&&!deps.input_map_union&&!deps.compatible_input_bound&&!deps.compiled);
 const fi=JSON.parse(body(input.roles.finite_input)),saved=JSON.parse(body(input.roles.finite_result));
 ck("frozen input/evaluator pins retained",eq(saved.input,input.roles.finite_input)&&eq(saved.evaluator,input.roles.finite_evaluator));
 const repeated=eval(body(input.roles.finite_evaluator))(fi);
 ck("complete frozen evaluator reproduction",eq(repeated,saved.result));
 ck("finite 1444 inputs",repeated.preimage_case_count===1444);
 ck("finite16 antecedents",repeated.solution_count===16);
 ck("exact pair conclusion",eq(repeated.pairs,[[5,14],[9,18]])&&repeated.pairCheck);
 ck("literal actual bulk ports",repeated.portCheck&&repeated.ports.exit8===0&&repeated.ports.exit9===1&&repeated.ports.previous8===0);
 for(const c of repeated.preimageCases){
  const first=c.v%10+(Math.floor((c.v+Math.floor((c.p+Math.floor((c.z+c.r)/10))/10))/10)%10);
  const second=(c.p+Math.floor(c.v/10))%10+(c.v+Math.floor((c.p+Math.floor((c.z+c.r)/10))/10))%10;
  const third=(c.z+Math.floor((c.p+Math.floor(c.v/10))/10))%10+(c.p+Math.floor((c.z+c.r)/10))%10;
  ck("Lean scalar expression agreement "+[c.v,c.p,c.z,c.r].join("/"),first===c.a&&second===c.q&&third===c.y);
 }
 const frameSource=body(api.complete_supplier_source_files.find(x=>x.role==="Frames").pin);
 const start=frameSource.indexOf("def frames : List Frame := ["),end=frameSource.indexOf("\n]\n",start)+2;
 const frames=[...frameSource.slice(start,end).matchAll(/\{([^{}]*)\}/g)].map(m=>Object.fromEntries([...m[1].matchAll(/([A-Za-z0-9]+)\s*:=\s*(\[[^\]]*\]|true|false|\d+)/g)].map(x=>[x[1],x[2][0]==="["?JSON.parse(x[2]):x[2]==="true"?true:x[2]==="false"?false:Number(x[2])])));
 ck("literal76 frames exact",frames.length===76&&eq(frames,fi.physical_frames));
 ck("finite table shape in Lean",source.includes("∀ v p : Fin 19, ∀ r : Fin 2")&&source.includes("imageImplication v.val p.val 1 r.val ∧")&&source.includes("imageImplication v.val p.val 10 r.val"));
 const path=repeated.continuations[0];
 for(const step of path.trace.filter(s=>s.accepted)){
  const a="["+step.source_cap.join(",")+"]",b="["+step.target_cap.join(",")+"]";
  ck("literal actual edge "+step.phase,source.includes("apply unique_cap_successor "+step.phase+" "+a+" (U "+(step.phase+1)+") "+b));
 }
 ck("exact phase15 crop",eq(path.trace.find(x=>x.phase===15).frame.targetLeft,[16])&&api.actual_attachment.phase15_crop_length===1&&eq(api.actual_attachment.phase15_target_left,[16]));
 ck("first path failure edge19",path.first_failure===19&&path.trace[path.trace.length-1].window[7]===15&&path.trace[path.trace.length-1].expected_next_word[7]===16);
 const other=repeated.continuations[1];ck("second path failure edge9",other.first_failure===9&&other.trace[0].window[7]===1&&other.trace[0].expected_next_word[7]===0);
 ck("actual edge contradiction indices exact",source.includes("change 15=16 at bad")&&source.includes("change 1=0 at bad")&&(source.match(/congrArg \(fun W : List Nat => W.getD 7 0\)/g)||[]).length===2);
 ck("actual current cells fit15",api.actual_attachment.preimage_current_full_indices.every(j=>0<j&&j<15)&&api.actual_attachment.preimage_following_reverse_scan===11);
 ck("explicit append association",source.includes("simpa only [List.append_assoc] using hwin.symm.trans hz"));
 ck("explicit induction premise",source.includes("revert h\n  induction A"));
 for(const role of ["comment_inverse","proof_inverse"]){
  const iv=JSON.parse(body(input.roles[role]));let from=body(iv.old||iv.previous),to=body(iv.current);const edits=iv.changes||iv.edits;
  for(const e of edits){ck(role+" unique forward region",from.split(e.before).length===2);from=from.replace(e.before,e.after);}
  ck(role+" complete forward inverse",from===to);
  for(const e of edits.slice().reverse()){ck(role+" unique reverse region",to.split(e.after).length===2);to=to.replace(e.after,e.before);}
  ck(role+" complete reverse inverse",to===body(iv.old||iv.previous));
 }
 const parent=JSON.parse(body(input.roles.parent));
 ck("fixed root160 parent",parent.sha===input.parent.commit&&parent.tree.sha===input.parent.tree);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.e8-width-seven-upper-tail-static-review.v1",status:failed.length?"FAIL":"PASS_SOURCE_ONLY_UNCOMPILED",
   check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,
   Lean_compiled:false,accepted_proof_replayed:false,original_acquisition:false,new_accepted_theorem:false};
})
