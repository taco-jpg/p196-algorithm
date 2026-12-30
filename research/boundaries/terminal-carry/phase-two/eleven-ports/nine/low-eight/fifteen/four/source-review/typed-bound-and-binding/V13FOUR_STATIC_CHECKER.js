function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
function equalCanonical(a,b){return JSON.stringify(canonical(a))===JSON.stringify(canonical(b));}

function historicalStaticReview(api,inv,overlay,registry,selection,registryPin,ledgerPin,recordPin,subjectRaw,H,eq) {
 const checks=[];
 const add=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
 const same=(x,y)=>eq(x,y);
 const imports=s=>[...s.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(m=>m[1]);
 const opts=s=>[...s.matchAll(/^set_option\s+.*$/gm)].map(m=>m[0]);
 const audit=s=>[...s.matchAll(/^#print axioms\s+([^\r\n]+)$/gm)].map(m=>({literal:m[0],name:m[1]}));
 const whole=new Map(api.whole_sources.map(s=>[s.module,s]));
 const closure=new Map(api.import_closure.map(s=>[s.module,s]));
 const accepted=new Map(registry.map(s=>[s.module,s]));
 const selected=new Map(selection.subjects.map(s=>[s.module,s]));
 const ownModules=new Set(api.subjects.map(s=>s.module));
 for(const [label,list,count] of [["subjects",api.subjects,2],["own",api.own_declarations,26],["called",api.called_declarations,18],["retained",api.inherited_supplier_contracts,1318]])add("count."+label,list.length===count,{actual:list.length});
 add("count.whole_unique",whole.size===120&&whole.size===api.whole_sources.length,{actual:whole.size});
 add("count.closure_unique",closure.size===203&&closure.size===api.import_closure.length,{actual:closure.size});
 for(const s of api.whole_sources){
  const p=s.source,r=s.full_source,head="whole."+s.module;
  add(head+".bytes",H.utf8ByteLength(r)===p.bytes,{expected:p.bytes,actual:H.utf8ByteLength(r)});
  add(head+".sha256",H.sha256Text(r)===p.sha256,{source:p.git_blob,expected:p.sha256});
  add(head+".imports",same(imports(r),s.imports),{imports:s.imports});
  add(head+".closure_source",same(p,closure.get(s.module)?.source),{source:p.git_blob});
  add(head+".closure_imports",same(s.imports,closure.get(s.module)?.imports),{});
 }
 for(const [group,items] of [["own",api.own_declarations],["called",api.called_declarations],["retained",api.inherited_supplier_contracts]]){
  for(const [idx,d] of items.entries()){
   const w=whole.get(d.module),head="declaration."+group+"."+idx+"."+d.qualified_name;
   add(head+".whole_source",!!w&&same(d.source,w.source),{source:d.source.git_blob});
   add(head+".source_slice",!!w&&w.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration,{offset:d.source_start_utf16,characters:d.full_declaration.length});
   add(head+".bytes",H.utf8ByteLength(d.full_declaration)===d.declaration_identity.bytes,{expected:d.declaration_identity.bytes});
   add(head+".sha256",H.sha256Text(d.full_declaration)===d.declaration_identity.sha256,{expected:d.declaration_identity.sha256});
   add(head+".type_prefix",d.full_declaration.startsWith(d.full_type),{kind:d.kind,visibility:d.visibility});
   add(head+".visibility",d.visibility==="private"?d.full_declaration.startsWith("private "):!d.full_declaration.startsWith("private "),{visibility:d.visibility});
   const re=new RegExp("^(?:private\\s+)?"+d.kind+"\\s+"+d.name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+"(?:\\s|\\(|:)");
   add(head+".name_kind",re.test(d.full_declaration),{kind:d.kind,name:d.name});
  }
 }
 let audits=0;
 for(const [i,s] of api.subjects.entries()){
  const w=whole.get(s.module),head="subject."+i;
  add(head+".whole_raw",w?.full_source===s.full_source,{module:s.module});
  add(head+".raw_readback",s.full_source===subjectRaw[i].raw&&same(s.source,subjectRaw[i].identity),{module:s.module});
  add(head+".imports",same(imports(s.full_source),s.imports),{imports:s.imports});
  add(head+".options",same(opts(s.full_source),s.options),{options:s.options});
  const aa=audit(s.full_source);
  add(head+".literal_audits",same(aa.map(x=>x.literal),s.literal_ordered_audits),{audits:aa.map(x=>x.literal)});
  add(head+".ordered_audit_names",same(aa.map(x=>x.name),s.audits),{audits:s.audits});
  for(const [j,x] of aa.entries())add(head+".audit_owner."+j,api.own_declarations.some(d=>d.module===s.module&&d.name===x.name&&d.kind==="theorem"),{name:x.name});
  audits+=aa.length;
  add(head+".outside58",!selected.has(s.module),{module:s.module});
  add(head+".new_source_not_accepted",accepted.get(s.module)?.source.git_blob!==s.source.git_blob,{source:s.source.git_blob});
 }
 add("count.audit_total",audits===13,{audits});
 const pos=new Map(api.import_order.map((m,i)=>[m,i]));
 add("order.unique",pos.size===203&&pos.size===api.import_order.length,{actual:pos.size});
 const actualEdges=[];
 for(const s of api.import_closure){
  const x="closure."+s.module;
  add(x+".ordered",pos.has(s.module),{index:pos.get(s.module)});
  for(const im of s.imports){
   if(im==="Std"||im==="Lean")add(x+".sdk."+im,api.sdk_imports.includes(im),{});
   else{
    actualEdges.push({module:s.module,import:im});
    add(x+".import_exists."+im,closure.has(im),{});
    add(x+".topological."+im,pos.get(im)<pos.get(s.module),{parent:pos.get(im),consumer:pos.get(s.module)});
   }
  }
 }
 const sorted=a=>a.map(e=>e.module+"->"+e.import).sort();
 add("graph.record_schema",api.import_edges.every(e=>same(Object.keys(e).sort(),["from","to"])&&typeof e.from==="string"&&typeof e.to==="string"),{expected:["from","to"]});
 add("graph.exact_edges",same(sorted(actualEdges),sorted(api.import_edges.map(e=>({module:e.from,import:e.to})))),{actual:actualEdges.length,recorded:api.import_edges.length});
 add("graph.only_stock_sdk",same([...api.sdk_imports].sort(),["Lean","Std"]),{sdk:api.sdk_imports});
 const reachable=new Set();
 function walk(m){if(reachable.has(m))return;reachable.add(m);for(const im of closure.get(m)?.imports||[])if(im!=="Std"&&im!=="Lean")walk(im);}
 for(const s of api.subjects)walk(s.module);
 add("graph.exact_recursive_closure",same([...reachable].sort(),[...closure.keys()].sort()),{count:reachable.size});
 add("canonical.registry",same(api.accepted_registry,registryPin),{pin:registryPin});
 add("canonical.consumption",same(api.cumulative_consumption,ledgerPin),{pin:ledgerPin});
 add("canonical.record",same(api.canonical_original57_record,recordPin),{pin:recordPin});
 for(const [i,s] of api.accepted_external_import_boundary.entries()){
  const r=accepted.get(s.module),c=closure.get(s.module),head="accepted."+i+"."+s.module;
  for(const key of ["source","imports","object","destination","provider"])add(head+"."+key,!!r&&same(s[key],r[key]),{});
  add(head+".closure",!!c&&same(c.source,s.source)&&c.status==="ACCEPTED1006_EXACT",{});
 }
 add("accepted.count",api.accepted_external_import_boundary.length===172,{actual:api.accepted_external_import_boundary.length});
 const pending=api.pending_dependencies;
 add("pending.count",pending.length===31,{actual:pending.length});
 let matches58=0,outside=[];
 for(const [i,p] of pending.entries()){
  const head="pending."+i+"."+p.module,c=closure.get(p.module),s=selected.get(p.module);
  add(head+".closure_identity",!!c&&same(p.source,c.source),{source:p.source.git_blob});
  add(head+".not_accepted_current",accepted.get(p.module)?.source.git_blob!==p.source.git_blob,{});
  if(!ownModules.has(p.module)){
   if(s){matches58++;add(head+".exact_selected58",same(p.source,s.source),{source:s.source});}
   else outside.push(p.module);
  }
 }
 add("pending.selected58_count",matches58===23,{actual:matches58});
 add("pending.external_outside58",same(outside.sort(),[
 "P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenReturnAlgebra",
 "P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenReturnActual",
 "P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenHighClosedAlgebra",
 "P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenHighClosedActual",
 "P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenLow13SixthAlgebra",
 "P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenLow13SixthActual"].sort()),{modules:outside});
 for(const [i,b] of api.private_helper_bindings.entries()){
  const bm=whole.get(b.binding_module),tm=whole.get(b.target_module),t=b.target,head="binding."+i+"."+b.alias;
  add(head+".owner_source",!!bm&&same(b.binding_source,bm.source),{module:b.binding_module});
  add(head+".binding_text",!!bm&&bm.full_source.includes(b.full_binding),{alias:b.alias});
  add(head+".target_owner",!!t&&!!tm&&same(t.source,tm.source)&&t.module===b.target_module&&t.qualified_name===b.target_qualified_name,{});
  add(head+".target_body",!!tm&&tm.full_source.slice(t.source_start_utf16,t.source_start_utf16+t.full_declaration.length)===t.full_declaration,{offset:t.source_start_utf16});
  add(head+".target_hash",H.sha256Text(t.full_declaration)===t.declaration_identity.sha256&&H.utf8ByteLength(t.full_declaration)===t.declaration_identity.bytes,{});
  add(head+".module_literal",b.full_binding.includes("`"+b.target_module),{module:b.target_module});
  add(head+".private_name_literal",b.full_binding.includes("`"+b.target_qualified_name),{name:b.target_qualified_name});
  add(head+".private_visibility",t.visibility==="private",{});
  for(const m of b.consumer_modules)add(head+".consumer."+m,!!whole.get(m)&&whole.get(m).full_source.includes(b.alias),{});
 }
 add("bindings.direct_alias_count",api.private_helper_bindings.filter(b=>b.direct_current_consumer).length===4,{actual:api.private_helper_bindings.filter(b=>b.direct_current_consumer).length});
 add("inverse.two_new_files",inv.operations.length===2&&inv.operations.every(o=>o.operation==="add_file"),{schema:inv.schema});
 const fileMap=new Map();
 for(const [i,f] of inv.operations.entries()){
  const s=api.subjects.find(s=>s.relative_source===f.path),head="inverse.file."+i;
  add(head+".previous_absent",f.before===null,{path:f.path});
  add(head+".after_identity",!!s&&same(f.after.source,s.source),{path:f.path});
  add(head+".after_body",!!s&&f.after.full_text===s.full_source,{path:f.path});
  add(head+".new_unique_path",!fileMap.has(f.path),{path:f.path});
  fileMap.set(f.path,f.after.full_text);
 }
 for(const f of [...inv.operations].reverse()){add("inverse.remove."+f.path,fileMap.get(f.path)===f.after.full_text,{});fileMap.delete(f.path);}
 add("inverse.reverse_empty",fileMap.size===0,{size:fileMap.size});
 add("inverse.root_scope_unchanged",inv.status==="SOURCE_ONLY_NEW_UNINVOKED_OUTSIDE_FROZEN_NATIVE58_73"&&Object.values(inv.execution).every(x=>x===false),{status:inv.status,execution:inv.execution});
 for(const [i,r] of overlay.whole_repaired_parent_sources.entries()){
  const w=whole.get(r.module),head="overlay.repaired_parent."+i;
  add(head+".current_identity",!!w&&same(w.source,r.current_source),{module:r.module});
  add(head+".full_current_body",!!w&&w.full_source===r.full_current_source,{});
  add(head+".imports",!!w&&same(imports(w.full_source),r.imports),{});
  add(head+".old_identity_preserved",r.old_source.git_blob!==r.current_source.git_blob,{old:r.old_source.git_blob,current:r.current_source.git_blob});
 }
 add("overlay.seven_repairs",overlay.whole_repaired_parent_sources.length===7,{actual:overlay.whole_repaired_parent_sources.length});
 return {schema:"P196_V13FOUR_INDEPENDENT_HISTORICAL_STATIC_CHECKS_V1",checks,count:checks.length,failed:checks.filter(c=>!c.pass),qualification:"Own text/hash/JSON comparisons only. No reviewed source, Lean, proof, finite classifier, controller, provider, guard or native execution."};
}


function witnessReview(api,parentApi,H,eq) {
 const checks=[]; const add=(id,pass,evidence={})=>checks.push({id,pass:!!pass,evidence});
 const own=n=>api.own_declarations.find(d=>d.name===n);
 const direct=(suffix,n)=>api.called_declarations.find(d=>d.module.endsWith(suffix)&&d.name===n);
 const header=t=>t.split(": Prop where")[0];
 const bits=t=>[...header(t).matchAll(/\(([^():]+)\s*:\s*Fin 2\)/g)].flatMap(m=>m[1].trim().split(/\s+/));
 const parent=direct("Terminal2ElevenNineLowEightFifteenLow13SixthActual","ActualProfile");
 const profile=own("ActualProfile"),column=own("ColumnProfile"),body=own("profile_four_columns").full_declaration;
 const oldBits=bits(parent.full_type),newBits=bits(profile.full_type);
 const nats=header(parent.full_type).match(/\(base ([^:]+) : Nat\)/)[1].trim().split(/\s+/);
 const args="width rows base "+nats.join(" ")+" V13 "+oldBits.join(" ");
 add("witness.exact_prior_header",header(parent.full_type)===header(profile.full_type));
 add("witness.old_60_order",oldBits.length===60&&eq(oldBits,newBits),{names:newBits});
 add("witness.old_60_unique",new Set(newBits).size===60);
 add("witness.old_15_nat",nats.length===15,{names:nats});
 add("witness.fin19",header(profile.full_type).includes("(V13 : Fin 19)"));
 add("witness.complete_prior",profile.full_type.includes("prior : Terminal2ElevenNineLowEightFifteenLow13Sixth.ActualProfile "+args));
 add("witness.conditional_seven_bits",eq(bits(column.full_type),["J11","J12","N13","N14","N15","N16","N17"]));
 add("witness.conditional_seven_nats",profile.full_type.includes("∃ S11 T12 Y13 R14 S15 T16 U17 : Nat,"));
 add("witness.condition_same_V13",profile.full_type.includes("four_columns : V13.val=4 →"));
 add("witness.no_new_caller_cut_premise",!own("caps_phase2_eleven_nine_low_eight_fifteen_four_profile").full_type.split(" :\n    ∃")[0].includes("highCarryAt"));
 for(const n of ["profile_four_columns","profile_refined"]) {
  const d=own(n);
  add("witness."+n+".same_old_bits",eq(bits(d.full_type.split("    (full :")[0]),oldBits));
  add("witness."+n+".same_prior_arguments",d.full_type.includes("(full : Terminal2ElevenNineLowEightFifteenLow13Sixth.ActualProfile "+args+")"));
 }
 add("witness.refined_stores_complete_prior",own("profile_refined").full_declaration.includes("prior := full"));
 const mappings=[
  ["S11",11,6,"J11",7,"old11","link11"],
  ["T12",12,6,"J12",7,"old12","link12"],
  ["Y13",13,5,"N13",6,"old13","link13"],
  ["R14",14,5,"N14",6,"old14","link14"],
  ["S15",15,5,"N15",6,"old15","link15"],
  ["T16",16,5,"N16",6,"old16","link16"],
  ["U17",17,4,"N17",5,"old17","link17"]];
 for(const [v,p,i,b,k,old,link] of mappings) {
  add("witness.actual_value."+v,column.full_type.includes(v+"value : "+v+"=(Q rows base "+p+").getD "+i+" 0")&&body.includes("let "+v+" := (Q rows base "+p+").getD "+i+" 0"),{phase:p,index:i});
  const cut=b+".val=highCarryAt (Q rows base "+p+") (scalarCarry (base+"+p+")) "+k;
  add("witness.actual_cut."+b,column.full_type.includes(b+"cut : "+cut)&&body.includes(cut),{phase:p,depth:k});
  add("witness.typed_length."+p,body.includes("have len"+p+" : (Q rows base "+p+").length=width := ports"+p+".1"));
  add("witness.actual_edge."+p,body.includes("(actual_edge width rows hc (base+"+p+") (by omega))"));
  add("witness.recurrence."+p,body.includes("highCarryAt_eq (Q rows base "+p+") (scalarCarry (base+"+p+")) "+i));
  add("witness.stored_old."+old,column.full_type.includes(old+" :")&&body.includes(old+" :="));
  add("witness.stored_link."+link,column.full_type.includes(link+" :")&&body.includes(link+" := "+link));
  add("witness.stored_cut."+b,body.includes(b+"cut := "+b+"cut"));
 }
 const images=[
  [11,7,7,"J11","T12","seventh12","S11","image11_seventh"],
  [12,7,6,"J12","Y13","sixth13","T12","image12_sixth"],
  [13,6,6,"N13","R14","sixth14","Y13","image13_sixth"],
  [14,6,6,"N14","S15","sixth15","R14","image14_sixth"],
  [15,6,6,"N15","T16","sixth16","S15","image15_sixth"],
  [16,6,5,"N16","U17","fifth17","T16","image16_fifth"]];
 for(const [p,k,target,b,v,f,source,lemma] of images) {
  add("witness.forward_crops."+p,body.includes(p+" (by decide) "+k+" (by decide) hw"+k+" "+target+" (by decide)"),{phase:p,source_depth:k,target_depth:target});
  add("witness.actual_image."+p,column.full_type.includes("image"+p+" : (Q rows base "+(p+1)+").take "+target+"=(step "+p+" ((Q rows base "+p+").take "+k+") "+b+".val).take "+target));
  add("witness.value_extract."+p,body.includes("take_value _ _ "+target+" "+(target-1)+" (by decide) out"+p));
  add("witness.value_crop."+p,body.includes("rw [take_getD _ "+target+" "+(target-1)+" (by decide),q"+p+","+lemma+"] at value"));
  add("witness.literal_image_contract."+p,own(lemma).full_declaration.endsWith("by\n  rfl\n\n")||/by\n  rfl\s*$/.test(own(lemma).full_declaration));
 }
 const rows=[
  [11,7,"[1,7,5,2,11,10,S11]"],
  [12,7,"[3,14,10,5,3,1,T12]"],
  [13,6,"[8,6,6,8,4,Y13]"],
  [14,6,"[17,12,12,16,8,R14]"],
  [15,6,"[8,11,6,10,15,S15]"],
  [16,6,"[17,2,14,1,11+c,T16]"],
  [17,5,"[10,7,6,3+c,U17]"]];
 for(const [p,k,lit]of rows)add("witness.literal_row."+p,column.full_type.includes("q"+p+" : (Q rows base "+p+").take "+k+"="+lit),{literal:lit});
 for(const [label,fragment] of [
  ["internal_width9","have hw9 := full.prior.prior.prior.width_nine"],
  ["selected_same_V13","have selected := full.prior.selected"],
  ["selected_facts","have facts : L11.val=0 ∧ z11=10 ∧ U=1 ∧ A13.val=0"],
  ["future_same_history","simpa only [Kzero,hfour,Azero] using full.prior.prior.future"],
  ["prior11","simpa only [zten] using full.prior.prior.prior.prior.late.q11"],
  ["prior12","simpa only [Uone] using full.prior.prior.q12"],
  ["prior13","simpa only [hfour] using full.prior.prior.q13"],
  ["old11_same_cut","full.prior.prior.prior.prior.late.kcut.symm.trans kzero"],
  ["old13_same_cut","full.prior.prior.A13cut.symm.trans Azero"],
  ["old12_same_cut","rw [←full.prior.prior.M12cut,←J12cut] at rec12"],
  ["old14_same_cut","rw [←full.prior.prior.B14cut,←N14cut] at rec14"],
  ["old15_same_cut","rw [←full.prior.prior.C15cut,←N15cut] at rec15"],
  ["old16_same_cut","rw [←full.prior.prior.D16cut,←N16cut] at rec16"],
  ["old17_same_cut","rw [←full.prior.prior.E17cut,←N17cut] at rec17"],
  ["terminal_independent_bit","by have bound := ports17.2.2.2.2.1 5; omega"],
  ["incoming_actual_args","incoming_lower S11 J11.val T12 J12.val Y13"],
  ["outgoing_actual_args","Y13 N13.val N14.val N15.val N16.val N17.val R14 S15 T16 U17"],
  ["old15_zero_gate","(link15.symm.trans czero)"],
  ["old17_one_gate","(link17.symm.trans E17one)"],
  ["preserved_E17_free_before_gate","have E17one : E17.val=1 := by"],
  ["stored_Y13_lower","Y13lower := Y13lower"],
  ["stored_C15","C15one := C15one"],
  ["stored_E17","E17zero := E17zero"]
 ])add("witness.source_anchor."+label,body.includes(fragment),{fragment});
 const profileBody=own("profile_refined").full_declaration;
 add("caller.same_columns",profileBody.includes("columns hfour"));
 add("caller.crop17_from_actual5",profileBody.includes("congrArg (fun xs : List Nat => xs.take 4) col.q17"));
 add("caller.crop17_take_take",profileBody.includes("simpa only [List.take_take,col.C15one] using cropped"));
 const caller=own("caps_phase2_eleven_nine_low_eight_fifteen_four_profile"),parentCaller=direct("Terminal2ElevenNineLowEightFifteenLow13SixthActual","caps_phase2_eleven_nine_low_eight_fifteen_low13_sixth_profile");
 const hypotheses=t=>t.slice(t.indexOf("(width : Nat)"),t.indexOf(" :\n    ∃"));
 add("caller.original_hypotheses_exact",hypotheses(caller.full_type)===hypotheses(parentCaller.full_type));
 add("caller.parent_call_exact",caller.full_declaration.includes("width rows hc base hb entry return5 eight fifteen"));
 add("caller.ordered_quantifiers_exact",caller.full_type.slice(caller.full_type.indexOf(" :\n    ∃"))===parentCaller.full_type.slice(parentCaller.full_type.indexOf(" :\n    ∃")));
 const endpoint=own("caps_phase2_eleven_nine_low_eight_fifteen_four_return");
 add("caller.actual_V13_value",endpoint.full_declaration.includes("full.prior.prior.prior.V13value.trans four"));
 add("caller.actual_final_cuts",endpoint.full_declaration.includes("simpa only [full.prior.prior.prior.C15cut,full.prior.prior.prior.E17cut] using target"));
 add("caller.four_premise_only_extra",endpoint.full_type.includes("(four : (Q rows base 13).getD 4 0=4)"));
 const sameSource=new Map(parentApi.whole_sources.map(s=>[s.module,s]));
 for(const w of api.whole_sources)if(sameSource.has(w.module))add("parent.whole_unchanged."+w.module,eq(w.source,sameSource.get(w.module).source)&&w.full_source===sameSource.get(w.module).full_source);
 add("parent.exact_new_two_whole",api.whole_sources.filter(s=>!sameSource.has(s.module)).length===2);
 const parentRetained=[...parentApi.inherited_supplier_contracts,...parentApi.own_declarations];
 const key=d=>d.module+"::"+d.qualified_name+"::"+d.source.git_blob;
 const pm=new Map(parentRetained.map(d=>[key(d),d]));
 for(const [i,d]of api.inherited_supplier_contracts.entries())add("parent.retained_contract."+i,eq(d,pm.get(key(d))));
 return {schema:"P196_V13FOUR_INDEPENDENT_WITNESS_CHECKS_V1",checks,count:checks.length,failed:checks.filter(x=>!x.pass),qualification:"Static source, exact contract and witness checks only; no Lean or finite evaluation."};
}


function currentBindingReview(api,overlay,registry,ledger,record,H,eq) {
 const checks=[];const add=(id,pass,evidence={})=>checks.push({id,pass:!!pass,evidence});
 const whole=new Map(api.whole_sources.map(w=>[w.module,w]));
 const reg=new Map(registry.map(r=>[r.module,r]));
 const disp=new Map(record.dispositions.map(r=>[r.module,r]));
 const consumed=new Set(ledger.consumed_source_ids);
 const reps=new Map(overlay.source_replacements.map(r=>[r.module,r]));
 const rows=new Map(overlay.current_module_rows.map(r=>[r.module,r]));
 add("current.authority.registry1022",registry.length===1022);
 add("current.authority.global683",ledger.count===683&&consumed.size===683);
 add("current.authority.original58_counts",eq(record.counts,{selected:73,pass:16,rejected:10,timeout:0,uninvoked:47,consumed:26,unknown:0,clean_audits:90,accepted_before:1006,accepted_after:1022,consumed_before:655,consumed_after:681,new_object_bytes:28633704}));
 add("current.authority.separate_std",!!ledger.separate_std1&&!!ledger.std2&&overlay.authority_qualification.includes("683")&&overlay.authority_qualification.includes("681"));
 add("current.replacement_count",reps.size===4);
 for(const [i,r]of overlay.source_replacements.entries()) {
  const old=whole.get(r.module),d=disp.get(r.module),head="current.replacement."+i;
  add(head+".old_source",eq(r.old_source,old?.source));
  add(head+".old_whole_body",r.full_old_source===old?.full_source);
  add(head+".current_size",H.utf8ByteLength(r.full_current_source)===r.current_source.bytes);
  add(head+".current_hash",H.sha256Text(r.full_current_source)===r.current_source.sha256);
  if(r.original58_index===null){add(head+".old_not_in_original58",!d);add(head+".old_unconsumed",!consumed.has(r.old_source.git_blob));}else{add(head+".exact_original58_rejected",d?.index===r.original58_index&&d.raw_status==="REJECTED"&&d.classification==="CONSUMED_COMPLETE"&&eq(d.source,r.old_source));add(head+".old_consumed",consumed.has(r.old_source.git_blob));}
  add(head+".fresh_not_consumed",!consumed.has(r.current_source.git_blob));
  add(head+".fresh_not_accepted",reg.get(r.module)?.source.git_blob!==r.current_source.git_blob);
  let raw=r.full_old_source;
  for(const [j,op]of r.sequential_operations.entries()){
   add(head+".edit."+j+".exact",raw.slice(op.offset_utf16,op.offset_utf16+op.before.length)===op.before);
   raw=raw.slice(0,op.offset_utf16)+op.after+raw.slice(op.offset_utf16+op.before.length);
  }
  add(head+".whole_forward",raw===r.full_current_source);
  for(const [j,op]of [...r.sequential_operations].reverse().entries()){
   add(head+".inverse."+j+".exact",raw.slice(op.offset_utf16,op.offset_utf16+op.after.length)===op.after);
   raw=raw.slice(0,op.offset_utf16)+op.before+raw.slice(op.offset_utf16+op.after.length);
  }
  add(head+".whole_inverse",raw===r.full_old_source);
  const oldParsed=H.parseModule(r.full_old_source),newParsed=H.parseModule(r.full_current_source);
  add(head+".imports_unchanged",eq(oldParsed.imports,newParsed.imports)&&eq(newParsed.imports,r.imports));
  add(head+".options_unchanged",eq(oldParsed.options,newParsed.options)&&eq(newParsed.options,r.options));
  add(head+".audits_unchanged",eq(oldParsed.audits,newParsed.audits)&&eq(newParsed.audits,r.ordered_audits));
  add(head+".headers_unchanged",eq(oldParsed.declarations.map(d=>[d.name,d.kind,d.header]),newParsed.declarations.map(d=>[d.name,d.kind,d.header])));
  add(head+".pending_status",["SOURCE_ONLY_FRESH_MEASURED_SUCCESSOR_UNINVOKED","SOURCE_ONLY_PREENTRY_TYPED_BOUND_SUCCESSOR_UNINVOKED"].includes(r.current_status));
 }
 add("current.corrected_contract_count",overlay.corrected_contracts.length===53);
 for(const [i,c]of overlay.corrected_contracts.entries()){
  const d=api[c.group][c.index],r=reps.get(c.module),head="current.contract."+i;
  add(head+".historical_identity",eq(c.historical_source,d.source)&&eq(c.historical_declaration_identity,d.declaration_identity));
  add(head+".public_type",c.full_type===d.full_type&&c.kind===d.kind&&c.visibility===d.visibility);
  add(head+".current_source",eq(c.current_source,r.current_source));
  add(head+".current_slice",r.full_current_source.slice(c.current_start_utf16,c.current_start_utf16+c.full_current_declaration.length)===c.full_current_declaration);
  add(head+".type_prefix",c.full_current_declaration.startsWith(c.full_type));
  add(head+".bytes",H.utf8ByteLength(c.full_current_declaration)===c.current_declaration_identity.bytes);
  add(head+".sha256",H.sha256Text(c.full_current_declaration)===c.current_declaration_identity.sha256);
 }
 const seen=new Set();
 for(const [i,p]of overlay.source_pin_occurrences.entries()){
  let x=api;for(const part of p.path)x=x[part];
  add("current.occurrence."+i+".exact_locator",eq(x,p.old_identity),{path:p.path});
  add("current.occurrence."+i+".replacement",eq(p.current_source,reps.get(p.module).current_source));
  const key=JSON.stringify(p.path);add("current.occurrence."+i+".unique",!seen.has(key));seen.add(key);
 }
 add("current.pin_occurrences68",seen.size===68);
 let actualOccurrences=0;
 const oldPins=new Set(overlay.source_replacements.map(r=>r.old_source.git_blob));
 function visit(x){if(!x||typeof x!=="object")return;if(!Array.isArray(x)&&oldPins.has(x.git_blob))actualOccurrences++;for(const v of Object.values(x))if(v&&typeof v==="object")visit(v);}
 visit(api);add("current.pin_occurrence_coverage",actualOccurrences===seen.size,{actual:actualOccurrences});
 for(const [i,row]of overlay.current_module_rows.entries()){
  const old=api.import_closure.find(r=>r.module===row.module),r=reps.get(row.module),a=reg.get(row.module),d=disp.get(row.module),head="current.module."+i;
  add(head+".historical_source",eq(row.historical_source,old.source)&&row.historical_status===old.status);
  add(head+".imports_unchanged",eq(row.imports,old.imports));
  add(head+".source_binding",eq(row.source,r?.current_source||old.source));
  if(row.status==="ACCEPTED1022_EXACT") {
   add(head+".accepted_exact_source",!!a&&eq(row.source,a.source));
   add(head+".accepted_complete_row",eq(row.accepted_registry_row,a));
  } else {
   add(head+".no_false_acceptance",a?.source.git_blob!==row.source.git_blob);
   add(head+".unconsumed_selected",!consumed.has(row.source.git_blob));
  }
  if(d)add(head+".disposition_exact",eq(row.original58_disposition,d));
  if(row.status==="ORIGINAL58_EXPLICIT_UNINVOKED")add(head+".uninvoked_exact",d?.classification==="EXPLICIT_UNINVOKED"&&eq(d.source,row.source));
  if(["SOURCE_ONLY_FRESH_MEASURED_SUCCESSOR_UNINVOKED","SOURCE_ONLY_PREENTRY_TYPED_BOUND_SUCCESSOR_UNINVOKED"].includes(row.status))add(head+".fresh_exact",!!r);
  if(row.status==="SOURCE_ONLY_OUTSIDE_ORIGINAL58")add(head+".outside58",!d);
  for(const im of row.imports)if(!["Std","Lean"].includes(im))add(head+".parent."+im,rows.has(im));
 }
 add("current.graph_rows203",rows.size===203);
 add("current.counts",eq(overlay.counts,{closure:203,accepted:180,pending:23,pending_external:21,original58_explicit_uninvoked:12,fresh_repaired:3,outside_original58:7,preentry_qualified:1,corrected_contract_occurrences:53,source_pin_occurrences:68}));
 add("current.import_edges_preserved",eq(overlay.unchanged_import_edges,api.import_edges));
 add("current.import_order_preserved",eq(overlay.unchanged_import_order,api.import_order));
 add("current.own_sources_unchanged",overlay.own_subjects.every((s,i)=>s.module===api.subjects[i].module&&eq(s.source,api.subjects[i].source)&&s.unchanged===true));
 add("current.no_execution",Object.values(overlay.execution).every(v=>v===false));
 return {schema:"P196_V13FOUR_CURRENT1022_BINDING_CHECKS_V1",checks,count:checks.length,failed:checks.filter(c=>!c.pass),qualification:"Exact immutable JSON, text, hash, source inverse and canonical disposition comparison only. No reviewed code or proofs executed."};
}


function typedBoundReview(inv,baseline,current,api,registry,ledger,H,eq){
 const checks=[];const add=(id,pass,evidence={})=>checks.push({id,pass:!!pass,evidence});
 const old=baseline.full_source,now=current.raw,op=inv.operation;
 add("old.exact_baseline",old===inv.full_old_source&&eq(baseline.source,inv.old_source));
 add("new.exact_readback",now===inv.full_current_source&&eq(current.identity,inv.current_source)&&current.readback===true);
 for(const [label,raw,pin]of [["old",old,inv.old_source],["current",now,inv.current_source]]){
  add(label+".size",H.utf8ByteLength(raw)===pin.bytes);
  add(label+".hash",H.sha256Text(raw)===pin.sha256);
 }
 add("edit.offset",old.slice(op.offset_utf16,op.offset_utf16+op.before.length)===op.before);
 add("edit.unique",old.indexOf(op.before)===op.offset_utf16&&old.indexOf(op.before,op.offset_utf16+1)<0);
 add("edit.whole_forward",old.slice(0,op.offset_utf16)+op.after+old.slice(op.offset_utf16+op.before.length)===now);
 add("edit.whole_inverse",now.slice(0,op.offset_utf16)+op.before+now.slice(op.offset_utf16+op.after.length)===old);
 const a=H.parseModule(old),b=H.parseModule(now);
 for(const key of ["imports","options","audits"])add("preservation."+key,eq(a[key],b[key]));
 add("preservation.13_declarations",a.declarations.length===13&&b.declarations.length===13);
 add("preservation.six_audits",a.audits.length===6);
 let changed=[];
 for(let i=0;i<a.declarations.length;i++){
  const x=a.declarations[i],y=b.declarations[i];
  add("declaration."+i+".name_kind",x.name===y.name&&x.kind===y.kind);
  add("declaration."+i+".header",x.header===y.header);
  if(x.name==="caps_phase13_six_cut_one"){changed.push(x.name);add("declaration."+i+".only_bound_edit",x.full_block.replace(op.before,op.after)===y.full_block);}
  else add("declaration."+i+".whole_unchanged",x.full_block===y.full_block);
 }
 add("changed.exact_one",eq(changed,["caps_phase13_six_cut_one"]));
 for(const [i,d]of inv.declaration_preservation.entries()){
  add("record."+i+".type_equal",d.old.full_type===d.current.full_type);
  for(const [label,r,source,pin]of [["old",d.old,old,inv.old_source],["current",d.current,now,inv.current_source]]){
   add("record."+i+"."+label+".source",eq(r.source,pin));
   add("record."+i+"."+label+".slice",source.slice(r.source_start_utf16,r.source_start_utf16+r.full_declaration.length)===r.full_declaration);
   add("record."+i+"."+label+".bytes",H.utf8ByteLength(r.full_declaration)===r.declaration_identity.bytes);
   add("record."+i+"."+label+".hash",H.sha256Text(r.full_declaration)===r.declaration_identity.sha256);
  }
 }
 const typed="have bound : highCarryAt (Q rows base 13) (scalarCarry (base+13)) 5≤1 :=";
 add("binding.Q_typed_bound",op.after.includes(typed));
 add("binding.same_physical_edge",op.after.includes("(actual_edge width rows hc (base+13) (by omega))).2.2.2.2.1 5"));
 add("binding.Q_reduces_to_same_row",now.includes("abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=\n  rows.getD (base+s) []"));
 const edge=api.called_declarations.find(d=>d.name==="edge_ports");
 add("binding.accepted_upper_bound_contract",edge.full_type.includes("(∀ i, highCarryAt src (scalarCarry t) i ≤ 1)"));
 add("binding.exact_branch_atom",now.includes("by_cases zero : highCarryAt (Q rows base 13) (scalarCarry (base+13)) 5=0"));
 const set=new Set(ledger.consumed_source_ids);
 add("status.old_unconsumed",!set.has(inv.old_source.git_blob));
 add("status.new_unconsumed",!set.has(inv.current_source.git_blob));
 add("status.not_accepted",!registry.some(r=>r.source.git_blob===inv.current_source.git_blob));
 add("status.not_measured_d907",inv.measured_pattern.scope.includes("No compiler failure for old d907 is claimed"));
 return {schema:"P196_LOW13_TYPED_BOUND_INDEPENDENT_DELTA_CHECKS_V1",checks,count:checks.length,failed:checks.filter(x=>!x.pass)};
}

