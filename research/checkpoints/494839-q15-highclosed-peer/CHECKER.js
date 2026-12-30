/* Independent static text/API checker. It does not execute reviewed Lean sources, proofs, finite certificates, providers, controllers or native tasks. Supply the exact embedded JSON inputs and the UTF8/SHA256/canonical-equality helpers bound in the review. */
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
 for(const [label,list,count] of [["subjects",api.subjects,2],["own",api.own_declarations,25],["called",api.called_declarations,17],["retained",api.inherited_supplier_contracts,1247]])add("count."+label,list.length===count,{actual:list.length});
 add("count.whole_unique",whole.size===114&&whole.size===api.whole_sources.length,{actual:whole.size});
 add("count.closure_unique",closure.size===197&&closure.size===api.import_closure.length,{actual:closure.size});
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
 add("count.audit_total",audits===14,{audits});
 const pos=new Map(api.import_order.map((m,i)=>[m,i]));
 add("order.unique",pos.size===197&&pos.size===api.import_order.length,{actual:pos.size});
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
 add("graph.exact_edges",same(sorted(actualEdges),sorted(api.import_edges)),{actual:actualEdges.length,recorded:api.import_edges.length});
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
 add("accepted.count",api.accepted_external_import_boundary.length===170,{actual:api.accepted_external_import_boundary.length});
 const pending=api.pending_dependencies;
 add("pending.count",pending.length===27,{actual:pending.length});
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
 "P196.W20ScalarT240.Terminal2ElevenNineLowEightFifteenReturnActual"].sort()),{modules:outside});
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
 return {schema:"P196_HIGHCLOSED_INDEPENDENT_STATIC_CHECKS_V1",checks,count:checks.length,failed:checks.filter(c=>!c.pass),qualification:"Own text/hash/JSON comparisons only. No reviewed source, Lean, proof, finite classifier, controller, provider, guard or native execution."};
}

function witnessChecks(api,parentApi,checksDoc) {
 const r=JSON.parse(JSON.stringify(checksDoc));
 const add=(id,pass,evidence)=>r.checks.push({id,pass:!!pass,evidence});
 const norm=s=>s.replace(/\s+/g," ").trim();
 const own=n=>api.own_declarations.find(d=>d.name===n);
 const called=(mod,n)=>api.called_declarations.find(d=>d.module.endsWith("."+mod)&&d.name===n);
 const actual=api.subjects[1].full_source;
 const pure=api.subjects[0].full_source;
 const parent=called("Terminal2ElevenNineLowEightFifteenReturnActual","ActualProfile");
 const current=own("ActualProfile");
 const header=t=>t.split(" : Prop where")[0];
 add("witness.profile_header_exact",header(current.full_type)===header(parent.full_type),{parent:parent.source,current:current.source});
 const group=t=>[...t.matchAll(/\(([^():]+)\s*:\s*Fin 2\)/g)].flatMap(m=>m[1].trim().split(/\s+/));
 const oldNames=group(header(parent.full_type)),newNames=group(header(current.full_type));
 add("witness.sixty_order_exact",JSON.stringify(oldNames)===JSON.stringify(newNames)&&newNames.length===60,{ordered_names:newNames});
 const paramHeader=header(parent.full_type);
 const allVars=[...paramHeader.matchAll(/\(([^():]+)\s*:\s*(Nat|Fin 19|Fin 2)\)/g)].flatMap(m=>m[1].trim().split(/\s+/)).filter(n=>n!=="width");
 const profileArgs=["width","rows",...allVars].join(" ");
 const expectedPrior="prior : Terminal2ElevenNineLowEightFifteenReturn.ActualProfile "+profileArgs;
 add("witness.complete_prior_field",norm(current.full_type).includes(expectedPrior),{expected:expectedPrior});
 add("witness.prior_constructor_identity",own("profile_refined").full_declaration.includes("prior := full"),{});
 const parentEndpoint=called("Terminal2ElevenNineLowEightFifteenReturnActual","caps_phase2_eleven_nine_low_eight_fifteen_return_profile");
 const newEndpoint=own("caps_phase2_eleven_nine_low_eight_fifteen_refined_profile");
 const typeNoName=d=>norm(d.full_type.replace(/^theorem\s+\S+\s*/,""));
 add("caller.exact_parent_type_shape",typeNoName(parentEndpoint)===typeNoName(newEndpoint),{parent:parentEndpoint.qualified_name,current:newEndpoint.qualified_name});
 const prefix=typeNoName(newEndpoint).split(" : ∃")[0];
 for(const name of ["caps_phase2_eleven_nine_low_eight_fifteen_high13_zero","caps_phase2_eleven_nine_low_eight_fifteen_fifth_cover"]){
  const t=typeNoName(own(name));
  add("caller.same_hypotheses."+name,t.startsWith(prefix+" : "),{prefix});
 }
 const tuple=d=>[...d.full_declaration.matchAll(/obtain\s+⟨([^⟩]+)⟩/g)].map(m=>m[1].replace(/\s+/g,"").split(","));
 const longTuple=tuple(newEndpoint).find(t=>t.length>50);
 const output=/exact\s+⟨([^⟩]+)⟩\s*$/.exec(newEndpoint.full_declaration.trim())?.[1].replace(/\s+/g,"").split(",");
 add("witness.refinement_exact_obtain_return",!!longTuple&&!!output&&JSON.stringify(longTuple.slice(0,-1))===JSON.stringify(output.slice(0,-1))&&longTuple.at(-1)==="full"&&output.at(-1)==="refined",{obtain:longTuple,returned:output});
 for(const name of ["caps_phase2_eleven_nine_low_eight_fifteen_high13_zero","caps_phase2_eleven_nine_low_eight_fifteen_fifth_cover"]){
  const t=tuple(own(name)).find(t=>t.length>50);
  add("witness.projection_obtain."+name,JSON.stringify(t)===JSON.stringify(longTuple),{});
 }
 const col=own("ColumnProfile");
 const expectedFields={
  width_nine:"9≤width",
  A6cut:"A6.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 8",
  B7cut:"B7.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 8",
  C8cut:"C8.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 8",
  D9cut:"D9.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 7",
  old6:"highCarryAt (Q rows base 6) (scalarCarry (base+6)) 7=1",
  old7:"highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=1",
  old8:"d=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 7",
  old9:"i=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 6",
  link6:"(R6+A6.val)/10=1",link7:"(S7+B7.val)/10=1",
  link8:"d=(T8+C8.val)/10",link9:"i=(V9+D9.val)/10"
 };
 for(const [field,type] of Object.entries(expectedFields))add("column.field."+field,norm(col.full_type).includes(field+" : "+type),{type});
 add("column.four_conditional_coordinates",norm(current.full_type).includes("columns : L6.val=1 → L7.val=1 → ∃ R6 S7 T8 V9 : Nat, ∃ N6 N7 N8 N9 : Fin 2, ColumnProfile width rows base R6 S7 T8 V9 L8.val L9.val N6 N7 N8 N9"),{});
 for(const [edge,target] of [[6,8],[7,8],[8,7]])add("column.forward_crop."+edge,actual.includes("caps_forward_prefix width rows hc base hb\n    "+edge+" (by decide) 8 (by decide) hw8 "+target+" (by decide)"),{source_depth:8,target_depth:target});
 for(const [row,index] of [[6,7],[7,7],[8,7],[9,6]])add("column.recurrence."+row,actual.includes("highCarryAt_eq (Q rows base "+row+") (scalarCarry (base+"+row+")) "+index),{old_cut:index,fresh_cut:index+1});
 add("column.width_from_retained_history",actual.includes("have hw9 := full.prior.width_nine\n  have hw8 : 8≤width := by omega"),{});
 const branches=d=>d.full_declaration.slice(d.full_declaration.indexOf(":=")+2).trim().split(/\s+∨\s+/).map(s=>norm(s));
 const oldBranches=branches(called("Terminal2ElevenNineLowEightFifteenReturnAlgebra","ReturnPort"));
 const newBranches=branches(own("RefinedReturnPort"));
 add("return.old_seven",oldBranches.length===7,{count:oldBranches.length});
 add("return.new_five",newBranches.length===5,{count:newBranches.length});
 add("return.exact_kept_branches",JSON.stringify(newBranches)===JSON.stringify([0,1,2,3,6].map(i=>oldBranches[i])),{kept_indices_zero_based:[0,1,2,3,6]});
 add("return.exact_removed_two",[4,5].every(i=>oldBranches[i].startsWith("(b=1 ∧ c=1 ∧ i=0 ∧")),{removed:oldBranches.slice(4,6)});
 add("return.old_relation_premise",own("return_refined").full_type.includes("(old : Terminal2ElevenNineLowEightFifteenReturn.ReturnPort b c i k m K V A z u)"),{});
 add("return.only_required_middle_gate",own("return_refined").full_type.includes("(middle : b=1 → c=1 → i=1)"),{});
 add("actual.high13_exact_old_cut",own("caps_phase2_eleven_nine_low_eight_fifteen_high13_zero").full_declaration.includes("exact full.prior.K13cut.symm.trans full.high13_zero"),{});
 add("actual.fifth_exact_old_coordinate",own("caps_phase2_eleven_nine_low_eight_fifteen_fifth_cover").full_declaration.includes("simpa only [full.prior.V13value] using full.fifth_values"),{});
 add("source.no_admitted_or_executed_proof",![pure,actual].some(s=>/\b(sorry|admit|axiom|native_decide|run_tac)\b/.test(s)),{});
 const historicalParentSubjects=parentApi.subjects;
 for(const ps of historicalParentSubjects){
  const ws=api.whole_sources.find(s=>s.module===ps.module);
  add("parent.subject_body_preserved."+ps.module,!!ws&&ws.full_source===ps.full_source,{source:ps.source});
 }
 r.count=r.checks.length;
 r.failed=r.checks.filter(c=>!c.pass);
 r.witnesses={old_Fin2:newNames,conditional_Fin2:["N6","N7","N8","N9"],conditional_Nat:["R6","S7","T8","V9"],branch_filter:{kept_zero_based:[0,1,2,3,6],removed_zero_based:[4,5]}};
 return r;
}
