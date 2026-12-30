function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
function equalCanonical(a,b){return JSON.stringify(canonical(a))===JSON.stringify(canonical(b));}

function staticRoot97(api,inv,registry,selection,pins,subjects,parent,overlay,H,eq) {
 const checks=[],add=(id,pass,evidence={})=>checks.push({id,pass:!!pass,evidence});
 const imports=s=>[...s.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(m=>m[1]);
 const options=s=>s.split("\n").filter(l=>l.startsWith("set_option "));
 const audits=s=>[...s.matchAll(/^#print axioms\s+([^\r\n]+)$/gm)].map(m=>m[1]);
 const wm=new Map(api.whole_sources.map(s=>[s.module,s]));
 const cm=new Map(api.recursive_import_cone.map(s=>[s.module,s]));
 const rm=new Map(registry.map(s=>[s.module,s]));
 const sm=new Map(selection.subjects.map(s=>[s.module,s]));
 const own=new Set(api.subjects.map(s=>s.module));
 const arrays=[["subjects",api.subjects,2],["own",api.own_declarations,21],["direct",api.directly_called_or_projected_defining_contracts,21],["retained",api.retained_defining_contracts,2659],["whole",api.whole_sources,206],["cone",api.recursive_import_cone,557],["accepted",api.accepted_external_import_boundary,515],["pending",api.pending_external_dependencies,40],["direct_aliases",api.direct_private_helper_bindings,3],["inherited_aliases",api.inherited_private_helper_bindings,61]];
 for(const [n,x,c]of arrays)add("count."+n,x.length===c,{expected:c,actual:x.length});
 add("whole.unique",wm.size===206);add("cone.unique",cm.size===557);
 for(const s of api.whole_sources){
  const key="whole."+s.module;
  add(key+".bytes",H.utf8ByteLength(s.full_source)===s.source.bytes,{expected:s.source.bytes});
  add(key+".sha256",H.sha256Text(s.full_source)===s.source.sha256,{pin:s.source.git_blob});
  add(key+".imports",eq(imports(s.full_source),s.imports));
  add(key+".cone",!!cm.get(s.module)&&eq(s.source,cm.get(s.module).source)&&eq(s.imports,cm.get(s.module).imports));
 }
 for(const [i,s]of api.subjects.entries()){
  const key="subject."+i,ns=s.full_source.match(/^namespace\s+(\S+)$/m)[1];
  add(key+".readback",s.full_source===subjects[i].raw&&eq(s.source,subjects[i].identity));
  add(key+".whole",eq(s.source,wm.get(s.module)?.source)&&s.full_source===wm.get(s.module)?.full_source);
  add(key+".options",eq(options(s.full_source),s.options));
  add(key+".imports",eq(imports(s.full_source),s.imports));
  add(key+".audit_names",eq(audits(s.full_source).map(n=>n.includes(".")?n:ns+"."+n),s.audits));
  add(key+".audit_literals",eq(s.full_source.split("\n").filter(l=>l.startsWith("#print axioms ")),s.literal_ordered_audits));
  const names=[...s.full_source.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(?:theorem|def|abbrev|structure|inductive|opaque|instance)\s+([^\s(:]+)/gm)].map(m=>m[1]);
  add(key+".all_own_declarations",eq(names,api.own_declarations.filter(d=>d.module===s.module).map(d=>d.name)),{names});
  add(key+".no_unproved_placeholder",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(s.full_source.replace(/^#print axioms.*$/gm,"")));
 }
 function declaration(d,label){
  const w=wm.get(d.module),body=d.full_declaration;
  add(label+".whole_present",!!w,{module:d.module});
  add(label+".source_identity",!!w&&eq(w.source,d.source),{source:d.source.git_blob});
  add(label+".exact_body",!!w&&w.full_source.slice(d.source_start_utf16,d.source_start_utf16+body.length)===body,{offset:d.source_start_utf16});
  add(label+".full_type",typeof d.full_type==="string"&&d.full_type.trim().length>0&&body.startsWith(d.full_type));
  add(label+".body_bytes",H.utf8ByteLength(body)===d.declaration_identity.bytes);
  add(label+".body_sha256",H.sha256Text(body)===d.declaration_identity.sha256);
  add(label+".visibility",d.visibility==="private"?/^private\s/.test(body):!/^private\s/.test(body),{visibility:d.visibility});
 }
 for(const [k,list]of [["own",api.own_declarations],["direct",api.directly_called_or_projected_defining_contracts],["retained",api.retained_defining_contracts]])
  for(const [i,d]of list.entries())declaration(d,k+"."+i+"."+d.module+"."+d.name);
 const order=new Map(api.dependency_order.map((m,i)=>[m,i]));
 add("order.unique",order.size===557&&api.dependency_order.length===557);
 const edges=[];
 for(const s of api.recursive_import_cone){
  add("order.member."+s.module,order.has(s.module));
  for(const im of s.imports){
   edges.push({from:s.module,to:im});
   if(im==="Std"||im==="Lean")add("sdk."+s.module+"."+im,api.sdk_imports.includes(im));
   else{
    add("edge.present."+s.module+"."+im,cm.has(im));
    add("edge.order."+s.module+"."+im,order.get(im)<order.get(s.module));
   }
  }
 }
 const sorted=xs=>xs.map(e=>e.from+"->"+e.to).sort();
 add("graph.schema",api.import_edges.every(e=>typeof e.from==="string"&&typeof e.to==="string"));
 add("graph.exact",eq(sorted(edges),sorted(api.import_edges)),{actual:edges.length,recorded:api.import_edges.length,sdk_edges:edges.filter(e=>api.sdk_imports.includes(e.to)).length});
 add("graph.sdk_exact",eq([...api.sdk_imports].sort(),["Lean","Std"]));
 const reachable=new Set();
 function walk(m){if(reachable.has(m))return;reachable.add(m);for(const im of cm.get(m)?.imports||[])if(!api.sdk_imports.includes(im))walk(im);}
 for(const s of api.subjects)walk(s.module);
 add("graph.reachable_complete",reachable.size===557&&[...cm.keys()].every(m=>reachable.has(m)),{count:reachable.size});

 for(const r of api.accepted_external_import_boundary){
  const original=rm.get(r.module),c=cm.get(r.module),key="accepted."+r.module;
  add(key+".whole_record",!!original&&eq(r,original));
  add(key+".cone",!!c&&eq(c.source,r.source)&&eq(c.imports,r.imports));
  add(key+".status",c?.status==="ACCEPTED1006_RESTORE_ONLY");
 }
 const pendingMap=new Map(api.pending_external_dependencies.map(s=>[s.module,s]));
 const outside=[];
 let frozen=0;
 for(const s of api.pending_external_dependencies){
  const c=cm.get(s.module),r=rm.get(s.module),sel=sm.get(s.module),key="pending."+s.module;
  add(key+".cone",!!c&&eq(s.source,c.source)&&eq(s.imports,c.imports));
  add(key+".not_accepted_current",!r||!eq(r.source,s.source));
  add(key+".external",!own.has(s.module));
  if(sel){
   frozen++;
   add(key+".frozen_identity",eq(s.source,sel.source)&&eq(s.imports,sel.imports));
   add(key+".unknown",s.status==="SELECTED_NATIVE58_OUTCOME_UNKNOWN_NO_ACCEPTANCE_CLAIM");
  }else{
   outside.push(s.module);
   add(key+".root95_only",s.module==="P196.W20ScalarT240.Terminal73TenSixthIncomingAlgebra"||s.module==="P196.W20ScalarT240.Terminal73TenSixthIncomingActual");
   add(key+".outside_status",s.status==="SOURCE_ONLY_PARENT_OUTSIDE_NATIVE58");
  }
 }
 add("pending.count_frozen",frozen===38,{actual:frozen});
 add("pending.count_outside",outside.length===2,{outside});
 for(const s of api.recursive_import_cone){
  const accepted=api.accepted_external_import_boundary.some(r=>r.module===s.module);
  add("partition."+s.module,Number(accepted)+Number(pendingMap.has(s.module))+Number(own.has(s.module))===1);
 }
 add("canonical.registry",eq(api.accepted_registry,pins.registry));
 add("canonical.consumption",eq(api.cumulative_consumption,pins.ledger));
 add("canonical.record",eq(api.canonical_original57_record,pins.record));
 add("canonical.selection",eq(api.frozen_native58_selection,pins.selection));
 for(const [i,b]of [...api.direct_private_helper_bindings,...api.inherited_private_helper_bindings].entries()){
  const w=wm.get(b.binding_module),target=wm.get(b.target_module),key="alias."+i+"."+b.alias;
  add(key+".binding_identity",!!w&&eq(w.source,b.binding_source));
  add(key+".whole_binding",!!w&&w.full_source.includes(b.full_binding));
  add(key+".target_identity",!!target&&eq(target.source,b.target_source));
  add(key+".target_private",b.target_declaration.visibility==="private");
  declaration(b.target_declaration,key+".target");
  if(b.full_binding_sha256)add(key+".binding_sha",H.sha256Text(b.full_binding)===b.full_binding_sha256);
  if(b.use_module){
   add(key+".use_identity",eq(wm.get(b.use_module)?.source,b.use_source));
   declaration(b.local_declaration,key+".local");
   for(const [label,route]of [["binding",b.import_route],["target",b.target_import_route]]){
    add(key+"."+label+"_route_present",Array.isArray(route)&&route.length>=2);
    for(let j=1;j<route.length;j++)add(key+"."+label+"_route."+j,cm.get(route[j-1])?.imports.includes(route[j]));
   }
  }
  for(const [j,o]of (b.occurrences||[]).entries()){
   const consumer=wm.get(o.module);
   add(key+".occurrence."+j,!!consumer&&eq(consumer.source,o.source)&&consumer.full_source.includes(o.alias));
  }
 }
 const projection=xs=>xs.map(({module,source,imports})=>({module,source,imports}));
 const before=projection(parent.recursive_import_cone),after=projection(api.recursive_import_cone);
 add("inverse.parent_pin",eq(inv.parent_api,pins.parent));
 add("inverse.parent_projection",eq(inv.prior_module_projection,before));
 for(const [label,value,pin]of [["before",before,inv.exact_parent_projection_identity],["after",after,inv.exact_after_projection_identity]]){
  const text=JSON.stringify(value)+"\n";
  add("inverse."+label+"_bytes",H.utf8ByteLength(text)===pin.bytes);
  add("inverse."+label+"_sha",H.sha256Text(text)===pin.sha256);
 }
 const map=new Map(before.map(x=>[x.module,x]));
 add("inverse.operations_two",inv.source_operations.length===2);
 for(const [i,o]of inv.source_operations.entries()){
  const s=api.subjects.find(x=>x.module===o.module),key="inverse.add."+i;
  add(key+".absent_before",!map.has(o.module)&&o.before===null);
  add(key+".operation",o.operation==="ADD_WHOLE_SOURCE"&&o.inverse.operation==="REMOVE_EXACT_WHOLE_SOURCE");
  add(key+".source",!!s&&eq(o.after,s.source)&&eq(o.inverse.requires,s.source));
  add(key+".body",!!s&&o.full_after===s.full_source);
  add(key+".path",o.path===o.module.replaceAll(".","/")+".lean");
  map.set(o.module,{module:o.module,source:o.after,imports:s?.imports});
 }
 add("inverse.forward",eq([...map.values()],after));
 for(const o of [...inv.source_operations].reverse()){
  add("inverse.remove."+o.module,eq(map.get(o.module)?.source,o.inverse.requires));map.delete(o.module);
 }
 add("inverse.reverse",eq([...map.values()],before));
 const pm=new Map(parent.whole_sources.map(s=>[s.module,s]));
 for(const [m,s]of pm){
  const w=wm.get(m),key="parent."+m;
  add(key+".body_unchanged",!!w&&w.full_source===s.full_source);
  add(key+".source_unchanged",!!w&&eq(w.source,s.source));
  add(key+".imports_unchanged",!!w&&eq(w.imports,s.imports));
 }
 add("parent.only_two_added_wholes",wm.size-pm.size===2&&api.subjects.every(s=>!pm.has(s.module)));
 const contracts=[...parent.retained_defining_contracts,...parent.own_declarations];
 const key=d=>d.module+"::"+d.qualified_name;
 const retained=new Map(api.retained_defining_contracts.map(d=>[key(d),d]));
 add("parent.complete_retained_count",contracts.length===2659&&retained.size===2659);
 for(const [i,d]of contracts.entries()){
  const curr=retained.get(key(d));
  add("parent.contract."+i,!!curr&&d.full_declaration===curr.full_declaration&&d.full_type===curr.full_type&&d.visibility===curr.visibility&&eq(d.source,curr.source)&&eq(d.declaration_identity,curr.declaration_identity));
 }
 for(const [i,r]of api.measured_parent_status_overlay.entries()){
  add("repair."+i+".fresh_identity",eq(cm.get(r.module)?.source,r.current)&&eq(wm.get(r.module)?.source,r.current));
  add("repair."+i+".old_retained",r.consumed_rejected_original.git_blob!==r.current.git_blob);
  add("repair."+i+".not_accepted",!eq(rm.get(r.module)?.source,r.current));
  add("repair."+i+".frozen",eq(sm.get(r.module)?.source,r.current));
 }
 add("repair.count_six",api.measured_parent_status_overlay.length===6);
 add("overlay.identity",eq(api.current_status_overlay,pins.overlay));
 add("overlay.registry",eq(overlay.accepted_registry,pins.registry));
 add("overlay.ledger",eq(overlay.cumulative_consumption,pins.ledger));
 add("overlay.record",eq(overlay.canonical_original57_record,pins.record));
 add("overlay.selection",eq(overlay.frozen58_selection,pins.selection));
 add("overlay.no_admission",overlay.no_source_acceptance_change===true&&overlay.no_frozen_cohort_change===true);
 return {schema:"P196_ROOT97_INDEPENDENT_STATIC_CHECKS_V1",checks,count:checks.length,failed:checks.filter(c=>!c.pass),qualification:"Own text/hash/JSON comparisons. No reviewed Lean/source/certificate/controller/helper/native execution."};
}

function witnessRoot97(api,parent,eq){
 const checks=[],add=(id,pass,evidence={})=>checks.push({id,pass:!!pass,evidence});
 const own=n=>api.own_declarations.find(d=>d.name===n);
 const direct=(m,n)=>api.directly_called_or_projected_defining_contracts.find(d=>d.module.endsWith(m)&&d.name===n);
 const binders=raw=>[...raw.split(" : Prop")[0].matchAll(/\(([^():]+)\s*:\s*(Fin 19|Fin 2|Nat)\)/g)].flatMap(m=>m[1].trim().split(/\s+/).filter(n=>!["width","base"].includes(n)).map(name=>({name,type:m[2]})));
 const old=direct("Terminal73TenSixthIncomingActual","OriginalProfile"),current=own("OriginalProfile");
 const oldNames=binders(old.full_declaration),newNames=binders(current.full_declaration);
 add("witness.original95",oldNames.length===95&&eq(oldNames,api.caller_and_witnesses.full_old_witnesses),{count:oldNames.length});
 add("witness.current97",newNames.length===97&&eq(newNames,api.caller_and_witnesses.full_current_witnesses),{count:newNames.length});
 add("witness.same_order95",eq(newNames.slice(0,95),oldNames));
 add("witness.only_two_added",eq(newNames.slice(95),[{name:"p72",type:"Nat"},{name:"C72",type:"Fin 2"}]));
 add("witness.unique97",new Set(newNames.map(x=>x.name)).size===97);
 const args="width rows base "+oldNames.map(x=>x.name).join(" ");
 add("witness.original_prior_same",current.full_declaration.includes("prior : Terminal73TenSixthIncoming.OriginalProfile "+args));
 const co=own("ColumnProfile").full_declaration;
 add("witness.column_prior_full",co.includes("prior : Terminal73TenSixthIncoming.IncomingProfile width rows base\n    n73 u74s v75s n76 v77 v78 v79 z0 A73 U74 V75 A76 B77 C78 D79"));
 for(const [n,line]of [
  ["actual_p","pvalue : p72=(Q rows base 72).getD 6 0"],
  ["bound","pbound : p72≤18"],
  ["old_cut6","old_cut : D72.val=H rows base 72 6"],
  ["new_cut7","new_cut : C72.val=H rows base 72 7"],
  ["literal72","q72 : (Q rows base 72).take 7=[7,13,8,16,15,4,p72]"],
  ["image","image : n73=sixth73 p72 C72.val"],
  ["link","link : D72.val=(p72+C72.val)/10"],
  ["upper","upper : n73≤14"],
  ["source_values","source_values : n73∈[10,12,13,14]"],
  ["predecessor","predecessor : PreimagePort p72 C72.val n73"],
  ["predecessor_values","predecessor_values : p72∈[6,8,9,15,17,18]"]
 ])add("column."+n,co.includes(line),{line});
 const pc=own("profile_columns").full_declaration;
 for(const [n,line]of [
  ["actual_source","let p := (Q rows base 72).getD 6 0"],
  ["extend","actual_extend width rows hc base hb 72 6 (by decide) hw7"],
  ["extend_literal","[7,13,8,16,15,4] entry72"],
  ["physical_bound","have pb : p≤18 := ext.2"],
  ["forward_depth","width rows hc base hb 72 (by decide) (by decide) 7 (by decide) hw7 6 (by decide)"],
  ["physical_new_cut","change C72.val=H rows base 72 7 at Ccut"],
  ["crop","(step 72 ((Q rows base 72).take 7) C72.val).take 6 at out72"],
  ["same_actual73","exact old.xvalue.trans"],
  ["coordinate5","(image_value _ _ 6 5 (by decide) out).trans"],
  ["image_bounds","(image72 p C72.val pb (Nat.le_of_lt_succ C72.isLt))"],
  ["physical_link","actual_link width rows hc base hb 72 6 (by decide) hw7"],
  ["actual_link_indices","change H rows base 72 6=(p+H rows base 72 7)/10 at link72"],
  ["join_old_new","rw [←oldcut,←Ccut] at link72"],
  ["same_selected","A73.val V75.val A76.val old.selected upper"],
  ["bounded_cert","preimage_certificate ⟨p,by omega⟩ C72"],
  ["cert_same_image","(by simpa only [←neq] using values)"],
  ["prior_stored","prior := old"],
  ["link_stored","link := link72"],
  ["same_pred","predecessor := pred"]
 ])add("profile_columns."+n,pc.includes(line),{line});
 const orig=own("profile_original").full_declaration;
 for(const [n,line]of [
  ["internal_width","Nat.le_trans (by decide : 7≤8) old.prior.prior.width_eight"],
  ["same_earlier_columns","have earlier := old.prior.prior.prior.columns"],
  ["seventh_conjunct","rcases earlier.selected with ⟨_,_,_,_,_,_,w4⟩"],
  ["same_prefix","simpa only [w4] using earlier.q72"],
  ["same_D72","entry72 D72 earlier.dcut"],
  ["same_incoming","A73 U74 V75 A76 B77 C78 D79 old.incoming"],
  ["whole_old","exact ⟨p72,C72,⟨old,columns⟩⟩"]
 ])add("profile_original."+n,orig.includes(line),{line});

 const oldcol=direct("Terminal65SeventeenElevenTwelveNineNextOneActual","ColumnProfile").full_declaration;
 add("parent.exact_q72",oldcol.includes("q72 : (Q rows base 72).take 6=[7,13,8,16,15,w]"));
 add("parent.exact_D72",oldcol.includes("dcut : d.val=H rows base 72 6"));
 add("parent.exact_seventh_conjunct",oldcol.includes("selected : (s=4 ∨ s=9) ∧ a.val=0 ∧ u=9 ∧ b.val=1 ∧\n    v=12 ∧ c.val=0 ∧ w=4"));
 const early=direct("Terminal0SixOneFifthActual","OriginalProfile").full_declaration;
 add("parent.width_eight",early.includes("width_eight : 8≤width"));
 const late=direct("Terminal76OneSixthNextFifthActual","OriginalProfile").full_declaration;
 add("parent.late_full_fields",late.includes("prior : Terminal0SixOneFifth.OriginalProfile")&&late.includes("late : ColumnProfile width rows base n76 v77 v78 v79 z0 A76 B77 C78 D79"));
 add("parent.incoming_prior89",old.full_declaration.includes("prior : Terminal76OneSixthNextFifth.OriginalProfile"));
 const inc=direct("Terminal73TenSixthIncomingActual","IncomingProfile").full_declaration;
 add("parent.actual_n73",inc.includes("xvalue : x=(Q rows base 73).getD 5 0"));
 add("parent.selected_bits",inc.includes("selected : IncomingPort x u v n76 v77 A73.val V75.val A76.val"));
 const pub=own("caps_phase57_five_seventeen_four69two_seventh72_profile");
 const oldpub=direct("Terminal73TenSixthIncomingActual","caps_phase57_five_seventeen_four69two_sixth73_profile");
 const caller=d=>d.full_type.slice(0,d.full_type.indexOf(" :\n    ∃")).replace(/^theorem\s+\S+/,"theorem NAME");
 add("caller.same_original",caller(pub)===caller(oldpub),{caller:caller(pub)});
 add("caller.no_new_width_or_cut",!/\bhw|\bhighCarryAt/.test(caller(pub)));
 add("caller.full_return",pub.full_declaration.includes(args+" p72 C72"));
 add("caller.same_argument_call",pub.full_declaration.includes("width rows hc base hb hfive hseventeen hfifth hone htwo"));
 const values=own("caps_phase57_five_seventeen_four69two_seventh72_values").full_declaration;
 add("projection.actual73",values.includes("rw [←profile.columns.prior.xvalue]")&&values.includes("exact profile.columns.source_values"));
 add("projection.actual72",values.includes("rw [←profile.columns.pvalue]")&&values.includes("exact profile.columns.predecessor_values"));
 const forward=direct("Terminal73ThirdLowerActual","late_forward").full_type;
 add("supplier.late_depth",forward.includes("(s : Nat) (hs0 : 53≤s) (hs1 : s≤78)")&&forward.includes("(r : Nat) (hr : r≤k-advance s)"));
 for(const [n,f]of [["actual_extend","(s n : Nat) (hs : s≤78) (hw : n+1≤width)"],["actual_link","(s n : Nat) (hs : s≤78) (hw : n+1≤width)"]])
  add("supplier."+n,direct("Terminal65SeventeenElevenTwelveNineNextOneActual",n).full_type.includes(f));
 add("pure.new_certificate_domain",own("preimage_certificate").full_type.includes("∀ (p : Fin 19) (c : Fin 2)"));
 add("pure.certificate_unexecuted_source",own("preimage_certificate").full_declaration.includes("decide +kernel"));
 add("pure.empty_tail_normalization",["source_values","preimage_values"].every(n=>own(n).full_declaration.includes("[List.mem_cons,List.not_mem_nil,or_false]")));
 add("pure.only_numerical_inlet_bounds",own("image72").full_type.includes("(hp : p≤18) (hc : c≤1)"));
 add("pure.no_hypothesis_strengthening",own("refine_incoming").full_type.includes("(upper : x≤14)")&&own("refine_incoming").full_type.includes("Terminal73TenSixthIncoming.IncomingPort"));
 return {schema:"P196_ROOT97_INDEPENDENT_WITNESS_CHECKS_V1",count:checks.length,checks,failed:checks.filter(c=>!c.pass),qualification:"Text and physical-caller inventory. The38-case certificate and all Lean bodies remain unexecuted."};
}

function applyExactMetadataOverlay(api,ops) {
 const out=JSON.parse(JSON.stringify(api));
 for(const op of ops){
  let target=out;
  for(const k of op.path.slice(0,-1))target=target[k];
  const last=op.path[op.path.length-1];
  if(!equalCanonical(target[last],op.before))throw new Error("Metadata before-value mismatch");
  target[last]=op.after;
 }
 return out;
}
// Supply immutable inputs and the effective API to the independent text/JSON checks.
// No reviewed source or finite certificate is evaluated.
