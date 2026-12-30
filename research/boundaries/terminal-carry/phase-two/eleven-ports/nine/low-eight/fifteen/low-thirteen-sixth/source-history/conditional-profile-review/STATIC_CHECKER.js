function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
function equalCanonical(a,b){return JSON.stringify(canonical(a))===JSON.stringify(canonical(b));}

function staticReview(api,inv,overlay,registry,selection,registryPin,ledgerPin,recordPin,subjectRaw,H,eq) {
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
 for(const [label,list,count] of [["subjects",api.subjects,2],["own",api.own_declarations,27],["called",api.called_declarations,18],["retained",api.inherited_supplier_contracts,1291]])add("count."+label,list.length===count,{actual:list.length});
 add("count.whole_unique",whole.size===118&&whole.size===api.whole_sources.length,{actual:whole.size});
 add("count.closure_unique",closure.size===201&&closure.size===api.import_closure.length,{actual:closure.size});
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
 add("count.audit_total",audits===15,{audits});
 const pos=new Map(api.import_order.map((m,i)=>[m,i]));
 add("order.unique",pos.size===201&&pos.size===api.import_order.length,{actual:pos.size});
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
 add("pending.count",pending.length===29,{actual:pending.length});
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
 "P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenHighClosedActual"].sort()),{modules:outside});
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
 add("inverse.two_new_files",inv.kind==="TWO_NEW_FILES_NO_EXISTING_SOURCE_EDIT"&&inv.files.length===2,{kind:inv.kind});
 const fileMap=new Map();
 for(const [i,f] of inv.files.entries()){
  const s=api.subjects.find(s=>s.relative_source===f.path),head="inverse.file."+i;
  add(head+".previous_absent",f.before===null,{path:f.path});
  add(head+".after_identity",!!s&&same(f.after.source,s.source),{path:f.path});
  add(head+".after_body",!!s&&f.after.full_text===s.full_source,{path:f.path});
  add(head+".new_unique_path",!fileMap.has(f.path),{path:f.path});
  fileMap.set(f.path,f.after.full_text);
 }
 for(const f of [...inv.files].reverse()){add("inverse.remove."+f.path,fileMap.get(f.path)===f.after.full_text,{});fileMap.delete(f.path);}
 add("inverse.reverse_empty",fileMap.size===0,{size:fileMap.size});
 add("inverse.root_scope_unchanged",inv.root_cohort.native===58&&inv.root_cohort.subjects===73&&inv.root_cohort.mutated===false,{scope:inv.root_cohort});
 for(const [i,r] of overlay.whole_repaired_parent_sources.entries()){
  const w=whole.get(r.module),head="overlay.repaired_parent."+i;
  add(head+".current_identity",!!w&&same(w.source,r.current_source),{module:r.module});
  add(head+".full_current_body",!!w&&w.full_source===r.full_current_source,{});
  add(head+".imports",!!w&&same(imports(w.full_source),r.imports),{});
  add(head+".old_identity_preserved",r.old_source.git_blob!==r.current_source.git_blob,{old:r.old_source.git_blob,current:r.current_source.git_blob});
 }
 add("overlay.seven_repairs",overlay.whole_repaired_parent_sources.length===7,{actual:overlay.whole_repaired_parent_sources.length});
 return {schema:"P196_LOW13SIXTH_INDEPENDENT_STATIC_CHECKS_V1",checks,count:checks.length,failed:checks.filter(c=>!c.pass),qualification:"Own text/hash/JSON comparisons only. No reviewed source, Lean, proof, finite classifier, controller, provider, guard or native execution."};
}

function witnessReview(api,correction,raw,H,eq) {
 const checks=[];
 const add=(id,pass,evidence={})=>checks.push({id,pass:!!pass,evidence});
 const own=n=>api.own_declarations.find(d=>d.name===n);
 const direct=(m,n)=>api.called_declarations.find(d=>d.module.endsWith(m)&&d.name===n);
 const parent=direct("Terminal2ElevenNineLowEightFifteenHighClosedActual","ActualProfile");
 const fresh=own("ActualProfile");
 const head=t=>t.split(": Prop where")[0];
 const bits=t=>[...head(t).matchAll(/\(([^():]+)\s*:\s*Fin 2\)/g)].flatMap(m=>m[1].trim().split(/\s+/));
 const inherited=bits(parent.full_type),current=bits(fresh.full_type);
 add("witness.exact_profile_header",head(fresh.full_type)===head(parent.full_type),{parent:parent.source});
 add("witness.old_60_order",inherited.length===60&&eq(inherited,current),{count:current.length,names:current});
 add("witness.old_60_unique",new Set(current).size===60);
 const tail=head(parent.full_type).match(/\(base ([^:]+) : Nat\)/)[1].trim().split(/\s+/);
 add("witness.old_15_nat",tail.length===15,{names:tail});
 add("witness.fin19_retained",head(fresh.full_type).includes("(V13 : Fin 19)"));
 const allArgs="width rows base "+tail.join(" ")+" V13 "+current.join(" ");
 add("witness.prior_same_arguments",fresh.full_type.includes("prior : Terminal2ElevenNineLowEightFifteenHighClosed.ActualProfile "+allArgs));
 for(const n of ["profile_six_cut_one","profile_both_one_columns","profile_refined"]){
  const d=own(n);
  add("witness."+n+".ordered_old_bits",eq(bits(d.full_type.split("    (full :")[0]),current));
  add("witness."+n+".same_prior",d.full_type.includes("(full : Terminal2ElevenNineLowEightFifteenHighClosed.ActualProfile "+allArgs+")"));
 }
 add("witness.refined_stores_whole_prior",own("profile_refined").full_declaration.includes("prior := full"));
 const column=own("ColumnProfile").full_type;
 add("witness.conditional_eight_fin",eq(bits(column),["N6","N7","N8","N9","N10","N11","N12","N13"]));
 add("witness.conditional_parent_full",column.includes("prior : Terminal2ElevenNineLowEightFifteenHighClosed.ColumnProfile\n    width rows base R6 S7 T8 V9 d i N6 N7 N8 N9"));
 const oldcol=direct("Terminal2ElevenNineLowEightFifteenHighClosedActual","ColumnProfile").full_type;
 for(const [bit,phase,depth] of [["A6",6,8],["B7",7,8],["C8",8,8],["D9",9,7]])
  add("witness.inherited_cut."+bit,oldcol.includes(bit+".val=highCarryAt (Q rows base "+phase+") (scalarCarry (base+"+phase+")) "+depth),{phase,depth});
 const body=own("profile_both_one_columns").full_declaration;
 add("witness.inherited_extension_selected",body.includes("obtain ⟨R6,S7,T8,V9,N6,N7,N8,N9,middle⟩ := full.columns h6 h7"));
 add("witness.inherited_extension_stored",body.includes("prior := middle"));
 for(const [bit,phase,depth,index] of [["N10",10,7,6],["N11",11,7,6],["N12",12,7,6],["N13",13,6,5]]){
  const cut=bit+".val=highCarryAt (Q rows base "+phase+") (scalarCarry (base+"+phase+")) "+depth;
  add("witness.new_cut."+bit,column.includes(cut)&&body.includes(cut),{phase,depth});
  add("witness.typed_length."+phase,body.includes("have len"+phase+" : (Q rows base "+phase+").length=width := ports"+phase+".1"));
  add("witness.actual_recurrence."+phase,body.includes("highCarryAt_eq (Q rows base "+phase+") (scalarCarry (base+"+phase+")) "+index),{index});
 }
 add("witness.same_actual9_join",body.includes("have join9 : fresh9.val=N9.val := fresh9cut.trans middle.D9cut.symm")&&body.includes("rw [join9] at out9"));
 add("witness.actual9_cut7",body.includes("change fresh9.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 7 at fresh9cut"));
 const rows={q9:"[5,12,9,10,18,12,12+d]",q10:"[11,5,0,2,18,6,R10]",q11:"[1,7,5,2,11,15,S11]",q12:"[3,14,10,5,3,12,T12]",q13:"[8,6,6,8,6,Y13]"};
 for(const [label,literal] of Object.entries(rows)){
  const phase=Number(label.slice(1)),depth=phase===13?6:7;
  add("witness.literal."+label,column.includes(label+" : (Q rows base "+phase+").take "+depth+"="+literal),{literal,depth});
 }
 for(const [phase,target,bit] of [[9,7,"fresh9"],[10,7,"N10"],[11,7,"N11"],[12,6,"N12"]])
  add("witness.forward_depth."+phase,body.includes(phase+" (by decide) 7 (by decide) hw7 "+target+" (by decide)"),{source_depth:7,target_depth:target,bit});

 for(const [label,fragment] of [
  ["actual_R10","let R10 := (Q rows base 10).getD 6 0"],
  ["actual_S11","let S11 := (Q rows base 11).getD 6 0"],
  ["actual_T12","let T12 := (Q rows base 12).getD 6 0"],
  ["actual_Y13","let Y13 := (Q rows base 13).getD 5 0"],
  ["old10","full.prior.prior.prior.late.jcut"],
  ["old11","full.prior.prior.prior.late.kcut.symm.trans kone"],
  ["old12","rw [←full.prior.M12cut,←N12cut] at rec12"],
  ["old13","rw [←full.prior.A13cut,←N13cut] at rec13"],
  ["link10","have link10 : L10.val=(R10+N10.val)/10 := rec10"],
  ["link11","have link11 : (S11+N11.val)/10=1 := rec11.symm"],
  ["link12","have link12 : M12.val=(T12+N12.val)/10 := rec12"],
  ["link13","have link13 : A13.val=(Y13+N13.val)/10 := rec13"],
  ["N13_real_bound","by have bound := ports13.2.2.2.2.1 6; omega"],
  ["width_internal","have hw9 := full.prior.prior.width_nine"],
  ["source9_same_value","exact left.symm.trans right"],
  ["literal10_uses_old9","rw [xtwelve,ione] at value"],
  ["selected_same_inlets","selected L8.val N9.val N10.val N11.val N12.val N13.val"],
  ["selected_final_one","(link13.symm.trans Aone)"],
  ["stored_relation","selected := ports"],
  ["stored_values","sixth_values := values"]
 ])add("witness.source_fragment."+label,body.includes(fragment),{fragment});
 const generic=own("caps_phase13_six_cut_one").full_declaration;
 const supplier=direct("Terminal13LowSixZeroExcluded","caps_phase13_six_low_cut_excluded");
 add("supplier.low_six_exact_k11_contract",supplier.full_type.includes("(hw : 6≤width) (k11 : Fin 2)")&&supplier.full_type.includes("[1,7,5*k11.val]"),{supplier:supplier.source});
 add("supplier.low_six_actual_application",generic.includes("width rows hc base hb hw (1 : Fin 2) entry six zero"));
 add("supplier.low_six_bound_separate",generic.includes("(by omega))).2.2.2.2.1 5")&&generic.includes("by_cases zero :"));
 const sx=own("profile_six_cut_one").full_declaration;
 for(const [n,f] of [
  ["width","full.prior.prior.width_nine"],
  ["q11crop","full.prior.prior.prior.late.q11"],
  ["six_actual","full.prior.V13value.symm.trans six"],
  ["A13_actual","exact full.prior.A13cut.trans"],
  ["width_passed","base hb (by omega) entry actual_six"]
 ])add("supplier.profile_six."+n,sx.includes(f),{fragment:f});
 const entry=own("caps_phase2_eleven_nine_low_eight_fifteen_low13_sixth_profile");
 const oldentry=direct("Terminal2ElevenNineLowEightFifteenHighClosedActual","caps_phase2_eleven_nine_low_eight_fifteen_refined_profile");
 const caller=d=>d.full_type.slice(0,d.full_type.indexOf(" :\n    ∃")).replace(/^theorem\s+\S+/,"theorem NAME");
 add("caller.original_same",caller(entry)===caller(oldentry),{caller:caller(entry)});
 add("caller.no_new_width",!caller(entry).includes("(hw")&&!caller(entry).includes("highCarryAt"));
 add("caller.entire_original_prior",entry.full_declaration.includes("Terminal2ElevenNineLowEightFifteenHighClosed.caps_phase2_eleven_nine_low_eight_fifteen_refined_profile")&&entry.full_declaration.includes("profile_refined width rows hc base hb"));
 const last=own("caps_phase2_eleven_nine_low_eight_fifteen_both_one_sixth").full_declaration;
 for(const [n,f] of [
  ["high6","(high6 : highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7=1)"],
  ["high7","(high7 : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=1)"],
  ["join6","full.prior.prior.prior.prior.late.bcut.trans high6"],
  ["join7","full.prior.prior.prior.prior.late.ccut.trans high7"],
  ["M12_projection","full.prior.prior.M12cut.symm.trans mzero"],
  ["L10_projection","full.prior.prior.prior.prior.late.jcut.symm.trans jzero"]
 ])add("caller.projection."+n,last.includes(f),{fragment:f});
 const corr=correction;
 add("correction.old_size",H.utf8ByteLength(corr.old_full_text)===corr.old.bytes);
 add("correction.old_sha",H.sha256Text(corr.old_full_text)===corr.old.sha256);
 add("correction.current_size",H.utf8ByteLength(corr.current_full_text)===corr.current.bytes);
 add("correction.current_sha",H.sha256Text(corr.current_full_text)===corr.current.sha256);
 add("correction.current_exact",corr.current_full_text===raw[0].raw&&eq(corr.current,raw[0].identity));
 add("correction.before_unique",corr.old_full_text.split(corr.region.before).length===2);
 add("correction.after_unique",corr.current_full_text.split(corr.region.after).length===2);
 add("correction.forward_exact",corr.old_full_text.replace(corr.region.before,corr.region.after)===corr.current_full_text);
 add("correction.reverse_exact",corr.current_full_text.replace(corr.region.after,corr.region.before)===corr.old_full_text);
 const lines=(s,p)=>s.split("\n").filter(l=>l.startsWith(p));
 for(const p of ["import ","set_option ","#print axioms "])add("correction.preserved."+p,eq(lines(corr.old_full_text,p),lines(corr.current_full_text,p)));
 add("correction.old_literal_absent_actual",!raw[1].raw.includes("[11,6,4,1,18,6"));
 add("correction.current_literal_actual_four_sites",raw[1].raw.split("[11,5,0,2,18,6").length-1===4,{actual:raw[1].raw.split("[11,5,0,2,18,6").length-1});
 add("correction.no_old_actual_inverse_claim",corr.draft_actual_sites===4&&!Object.hasOwn(corr,"old_actual_full_text"),{qualification:"Old PURE has an exact before/after inverse; current Actual has a separate addition inverse. No historical Actual identity is inferred."});
 const port=own("Port").full_declaration;
 add("pure.free_b_f",!port.match(/\b(?:b|f)\s*=/));
 add("pure.first_separate_g",port.includes("g=1")&&port.includes("y=9"));
 add("pure.second_keeps_g_free",!port.slice(port.indexOf("(d=1")).match(/\bg\s*=/));
 add("pure.final_target_gate_explicit",own("selected").full_type.includes("(old13 : (y+g)/10=1)"));
 add("pure.m_quotient_explicit",own("selected").full_type.includes("(old12 : m=(t+f)/10)"));
 add("pure.no_added_old11_hypothesis",!own("selected").full_type.includes("old11"),{qualification:"Actual retains its old11 gate; the scalar lemma does not require it."});
 add("source.no_unproved_placeholder",!raw.some(s=>/\b(?:sorry|admit|axiom|native_decide)\b/.test(s.raw.replace(/^#print axioms.*$/gm,""))));
 return {schema:"P196_LOW13SIXTH_INDEPENDENT_WITNESS_CHECKS_V1",checks,count:checks.length,failed:checks.filter(c=>!c.pass),qualification:"Own text comparisons and caller-field inventory, not Lean elaboration or finite-certificate evaluation."};
}

// Supply exact immutable JSON/text inputs and the independent text hash utility.
function reviewInputs(input,H) {
 const s=staticReview(input.api,input.inverse,input.parent_overlay,input.registry,input.selection,input.registry_pin,input.ledger_pin,input.record_pin,input.subject_raw,H,equalCanonical);
 const w=witnessReview(input.api,input.preentry_correction,input.subject_raw,H,equalCanonical);
 return {count:s.count+w.count,failed:[...s.failed,...w.failed],sections:[s,w]};
}
