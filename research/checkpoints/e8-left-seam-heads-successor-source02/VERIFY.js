function verify(I,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function c(name,ok,detail){checks.push({check:name,result:ok?"PASS":"FAIL",detail});if(!ok)throw Error(name);}
 const T=role=>{const sha=I.roles[role];if(!sha||typeof I.bodies[sha]!=="string")throw Error("missing "+role);return I.bodies[sha];},J=role=>JSON.parse(T(role));
 for(const p of I.inputs){const t=I.bodies[p.git_blob];c("full input "+p.role,typeof t==="string"&&eq(G.textPin(t),{git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes}),p);}
 const dep=J("dependencies"),desc=J("descriptor"),api=J("source_API"),inv=J("inverse"),attach=J("attachment"),runtime=J("runtime_requirements"),oldNative=J("original_native_api"),oldDesc=J("original_descriptor"),base=J("bindings_baseline"),current=J("bindings_current");
 const oldMap=J("original622_map"),crop=J("crop_map"),req=J("original_required_records").records;
 c("preserved original map count",Object.keys(oldMap).length===622,622);
 c("preserved Crop map count",Object.keys(crop).length===623,623);
 const additions=Object.keys(crop).filter(m=>!Object.hasOwn(oldMap,m));
 c("sole existing Crop addition",eq(additions,["P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"]),additions);
 for(const [m,r]of Object.entries(oldMap))c("whole original622 record "+m,eq(r,crop[m]),{module:m,complete_record_preserved:true});
 c("required record count",Object.keys(req).length===100&&dep.accepted_required_original_count===100,100);
 c("historical Heads records exact",eq(req,J("heads_dependencies").original622_records),100);
 c("prior current Seam records exact",eq(req,J("seam_attachment").complete_accepted_records),100);
 c("current records exact",eq(req,dep.complete_accepted_original_records),100);
 for(const [m,r]of Object.entries(req)){
  c("complete required record "+m,eq(r,crop[m])&&eq(r,oldMap[m]),{module:m,complete_record_exact:true});
  c("complete required record fields "+m,Array.isArray(r.imports)&&typeof r.source==="string"&&typeof r.object==="string"&&/^[0-9a-f]{64}$/.test(r.source_sha256)&&/^[0-9a-f]{64}$/.test(r.object_sha256)&&typeof r.provenance==="object",Object.keys(r));
 }
 const seam=J("current_seam_api"),heads=J("current_heads_api"),left=J("left_api"),modules=[seam.module,heads.module],leftName=dep.left_predecessor.module;
 c("two-target order",eq(desc.target_order,modules)&&eq(api.target_order,modules)&&eq(current.target_order,modules),modules);
 c("six endpoint counts",eq(desc.scope.endpoint_counts,[3,3])&&desc.scope.endpoint_count===6&&api.endpoint_count===6&&current.endpoint_count===6,[3,3]);
 c("LEFT is not a target",!modules.includes(leftName)&&desc.targets.every(t=>t.module!==leftName),leftName);
 c("pending LEFT state",dep.left_predecessor.accepted_object===null&&dep.left_predecessor.root_native_acceptance===null&&dep.left_predecessor.complete_accepted_record===null&&dep.left_predecessor.selected_as_compile_target===false&&dep.left_predecessor.compile_requested===false&&dep.left_predecessor.replay_requested===false,dep.left_predecessor.status);
 c("reused current LEFT source",eq(dep.left_predecessor.source,G.textPin(T("left_source")))&&dep.left_predecessor.source.git_blob==="462427e9b1f1f8bb34810521ed97169e464eb67e",dep.left_predecessor.source);
 c("pending runtime map",dep.runtime_input_map===null&&desc.runtime_input_map===null&&current.runtime_input===null&&current.runtime_controls===null&&api.current_native_result===null,true);
 for(const k of ["LEFT_root_native_acceptance","LEFT_original_passed_target_receipt","LEFT_original_object","LEFT_complete_accepted_record","compatible_input_admission","compatible_input_map","compatible_input_intake","compatible_input_plan","compatible_input_transport_manifest","compatible_input_physical_paths","new_source_plan","new_preparer_controls","new_actual_source_freeze","new_native_result"])c("unresolved actual input "+k,runtime[k]===null,null);
 c("left complete public type inventory preserved",eq(current.reused_predecessors[0].historical_target.public_types,oldNative.public_type_API[0].public_types),5);
 c("original control baseline projection",eq(base.targets,oldNative.public_type_API)&&eq(base.target_order,oldNative.scope.target_order)&&eq(base.endpoint_counts,oldNative.scope.endpoint_counts)&&base.endpoint_count===11,true);
 c("historical control requirements byte-identical values",eq(base.historical_control_requirements,current.historical_control_requirements),Object.keys(base.historical_control_requirements));
 c("historical strict gates exact",eq(current.historical_control_requirements.proof_gate,oldNative.proof_gate),oldNative.proof_gate);
 c("historical resources exact",eq(current.historical_control_requirements.resources,oldNative.resources),oldNative.resources);
 c("historical call contracts exact",eq(current.historical_control_requirements.call_contracts,oldNative.call_contracts),Object.keys(oldNative.call_contracts));
 c("no executable control file edit",inv.executable_file_changes.length===0&&current.executable_file_changes.length===0,true);
 const sd=inv.source_change.complete_delta;
 let f=T("original_seam_source"),r=T("seam_source");
 for(const x of sd.replacements){c("source replacement occurrence",f.split(x.before).length-1===x.count&&r.split(x.after).length-1===x.count,{count:x.count});f=f.split(x.before).join(x.after);r=r.split(x.after).join(x.before);}
 c("whole source forward",f===T("seam_source"),G.textPin(f));
 c("whole source reverse",r===T("original_seam_source"),G.textPin(r));
 c("exact inherited source delta",eq(sd,J("seam_delta")),G.textPin(T("seam_delta")));
 c("Heads whole identity",G.textPin(T("heads_source")).git_blob==="9ceeae862f59d13a8aea80efc489b30e59c794f4"&&eq(inv.unchanged_source.before,inv.unchanged_source.after)&&inv.unchanged_source.exact_replacements.length===0,true);
 c("normalization only proof body",sd.replacements.length===1&&G.textPin(T("seam_source")).bytes-G.textPin(T("original_seam_source")).bytes===118,118);
 for(const tx of inv.json_transforms){
  const before=I.bodies[tx.before_pin.git_blob],after=I.bodies[tx.after_pin.git_blob];c("JSON input bodies "+tx.label,typeof before==="string"&&typeof after==="string",tx.groups.length);
  const b=JSON.parse(before),a=JSON.parse(after),forward=JSON.parse(before),reverse=JSON.parse(after);
  for(const g of tx.groups){c("JSON root before "+tx.label+"/"+g.root,Object.hasOwn(b,g.root)===g.before_exists&&(!g.before_exists||eq(b[g.root],g.before)),true);c("JSON root after "+tx.label+"/"+g.root,Object.hasOwn(a,g.root)===g.after_exists&&(!g.after_exists||eq(a[g.root],g.after)),true);if(g.after_exists)forward[g.root]=g.after;else delete forward[g.root];if(g.before_exists)reverse[g.root]=g.before;else delete reverse[g.root];}
  const ft=JSON.stringify(Object.fromEntries(tx.after_root_order.map(k=>[k,forward[k]])),null,2)+"\n",rt=JSON.stringify(Object.fromEntries(tx.before_root_order.map(k=>[k,reverse[k]])),null,2)+"\n";
  c("whole JSON forward "+tx.label,ft===after&&eq(G.textPin(ft),tx.after_pin),tx.after_pin);
  c("whole JSON reverse "+tx.label,rt===before&&eq(G.textPin(rt),tx.before_pin),tx.before_pin);
  c("JSON roots exact "+tx.label,eq(Object.keys(forward).sort(),tx.after_root_order.slice().sort())&&eq(Object.keys(reverse).sort(),tx.before_root_order.slice().sort()),true);
 }
 let ownCount=0,supplierCount=0,aliasCount=0;
 for(const [role,a]of [["seam",seam],["heads",heads]]){
  const t=T(role+"_source"),old=J(role==="seam"?"original_seam_api":"heads_api");
  c("exact selected source "+role,eq(a.source,G.textPin(t)),a.source);
  c("whole combined API "+role,eq(api.modules.find(x=>x.module===a.module),a),a.module);
  c("unchanged import list "+role,eq(a.imports,old.imports)&&eq([...t.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),a.imports),a.imports);
  c("unchanged resource options "+role,eq(a.options,old.options)&&eq(t.split("\n").filter(x=>x.startsWith("set_option ")),a.options),a.options);
  c("raw source preflight "+role,!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(t),true);
  const declared=[...t.matchAll(/^(?:private )?(?:theorem|def|abbrev|structure|inductive|class) ([A-Za-z0-9_']+)/gm)].map(x=>x[1]);
  c("complete own declaration names "+role,eq(declared,a.declarations.map(x=>x.name)),declared);
  c("own declaration count "+role,a.declarations.length===(role==="seam"?5:7),a.declarations.length);
  for(const d of a.declarations){
   ownCount++;const prior=old.declarations.find(x=>x.name===d.name);c("own header "+role+"/"+d.name,t.slice(d.start_utf16,d.type_end_utf16)===d.header&&eq(G.textPin(d.header),d.header_pin)&&d.header===prior.header,d.header_pin);
   c("own definition "+role+"/"+d.name,t.slice(d.start_utf16,d.end_utf16)===d.definition&&eq(G.textPin(d.definition),d.definition_pin),d.definition_pin);
   c("exact permitted own body delta "+role+"/"+d.name,d.definition===prior.definition||(role==="seam"&&d.name==="returning_phase_six_zero_first_cap"),d.definition===prior.definition?"IDENTICAL":"EXACT_REVIEWED_ANNOTATION");
  }
  c("public endpoints preserved "+role,eq(a.public_types.map(x=>({name:x.name,type:x.type,type_pin:x.type_pin})),old.public_types.map(x=>({name:x.name,type:x.type,type_pin:x.type_pin}))),3);
  const printNames=[...t.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
  c("exact endpoint prints "+role,eq(printNames,a.public_types.map(x=>x.name.split(".").pop())),printNames);
  const row=current.targets.find(x=>x.module===a.module),target=desc.targets.find(x=>x.module===a.module);
  c("descriptor source and imports "+role,target.git_blob===a.source.git_blob&&target.sha256===a.source.sha256&&target.bytes===a.source.bytes&&eq(target.imports,a.imports),target.git_blob);
  c("public type binding "+role,eq(row.public_types,oldNative.public_type_API.find(x=>x.module===a.module).public_types)&&eq(target.intended_types,row.public_types),row.public_types.map(x=>x.endpoint));
  for(const p of a.public_types){const d=a.declarations.find(x=>x.name===p.name.split(".").pop());c("full public header "+p.name,p.type===d.header&&eq(p.type_pin,G.textPin(p.type)),p.type_pin);}
  for(const d of a.complete_supplier_declarations){
   supplierCount++;const src=I.bodies[d.source.git_blob];c("complete supplier source "+role+"/"+d.role+"/"+d.name,typeof src==="string"&&eq(G.textPin(src),d.source),d.source);
   c("complete supplier body "+role+"/"+d.role+"/"+d.name,src.slice(d.start_utf16,d.end_utf16)===d.definition&&eq(G.textPin(d.definition),d.definition_pin),d.definition_pin);
   c("complete supplier header "+role+"/"+d.role+"/"+d.name,src.slice(d.start_utf16,d.type_end_utf16)===d.header&&eq(G.textPin(d.header),d.header_pin),d.header_pin);
   if(d.role==="left")c("current LEFT supplier "+role+"/"+d.name,d.source.git_blob===dep.left_predecessor.source.git_blob,true);
   if(d.role==="seam")c("current normalized Seam supplier "+role+"/"+d.name,d.source.git_blob===seam.source.git_blob,true);
  }
  for(const x of a.private_aliases){
   aliasCount++;const src=I.bodies[x.source.git_blob],name=x.target.split(".").pop(),d=a.complete_supplier_declarations.find(d=>d.name===name&&d.source.git_blob===x.source.git_blob);
   c("private alias supplier "+role+"/"+x.token,!!d&&d.header===x.header&&eq(d.header_pin,x.header_pin)&&eq(d.definition_pin,x.complete_definition_pin),x.target);
   c("private alias owner body "+role+"/"+x.token,t.slice(x.start_utf16,x.end_utf16)===x.definition&&eq(G.textPin(x.definition),x.definition_pin),x.definition_pin);
   c("private alias literal "+role+"/"+x.token,x.definition.includes('macro "'+x.token+'" : term =>')&&x.definition.includes("Lean.mkPrivateNameCore")&&x.definition.includes("`"+x.module)&&x.definition.includes("`"+x.target),x.module);
  }
 }
 c("complete pair own declaration count",ownCount===12,ownCount);c("complete supplier count",supplierCount===89,supplierCount);c("complete private aliases",aliasCount===14,aliasCount);
 const byModule={...Object.fromEntries(Object.entries(req).map(([m,r])=>[m,r.imports])),[leftName]:left.imports,[seam.module]:seam.imports,[heads.module]:heads.imports};
 const sets=[];
 for(const target of modules){const seen=new Set(),active=new Set();function walk(m){if(!m.startsWith("P196."))return;if(active.has(m))throw Error("dependency cycle "+m);if(seen.has(m))return;if(!byModule[m])throw Error("missing import "+m);active.add(m);byModule[m].forEach(walk);active.delete(m);seen.add(m);}walk(target);const originals=[...seen].filter(m=>Object.hasOwn(req,m)).sort();c("complete actual transitive original closure "+target,eq(originals,Object.keys(req).sort()),originals.length);sets.push(seen);}
 c("logical closure count",sets[1].size===103&&dep.logical_module_count===103,sets[1].size);
 c("external logical closure",eq(dep.required_external_module_names.slice().sort(),[...Object.keys(req),leftName].sort())&&dep.required_external_logical_count===101&&dep.accepted_external_records_available===100,101);
 c("exact intra-pair edge",eq(desc.scope.same_cohort_imports,[{module:heads.module,imports:[seam.module]}])&&eq(current.same_cohort_edges,[{consumer:heads.module,provider:seam.module}]),true);
 c("attachment exact rebound declarations",attach.consumed_declarations.length===11&&attach.consumed_declarations.every(x=>x.before_header===x.after_header&&x.header_identical)&&attach.consumed_declarations.filter(x=>!x.definition_identical).length===1,11);
 c("source review reuse",J("seam_review").check_count===1152&&J("heads_review").check_count===1428,{seam:1152,heads:1428});
 c("pending new native results",desc.actual_source_freeze===null&&desc.native_result===null&&dep.actual_native_result===null&&api.current_native_result===null,true);
 c("no constructed input union",dep.accepted_object_union_created===false&&runtime.accepted_object_union_created===false,true);
 for(const [role,o]of [["dependencies",dep],["descriptor",desc],["API",api],["runtime",runtime]])for(const [k,v]of Object.entries(o.actions))c("zero author action "+role+"/"+k,Number.isInteger(v)&&v===0,0);
 return{schema:"p196.e8.left-seam-heads-successor02.author-static-checks.v1",status:"PASS",check_count:checks.length,checks,scope:{targets:2,endpoints:6,own_declarations:ownCount,supplier_spans:supplierCount,private_aliases:aliasCount,accepted_original_records:100,pending_reused_LEFT:1,logical_modules:103},runtime_input_pending:true,compiled:false};
}
