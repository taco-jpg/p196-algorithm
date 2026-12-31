function verifySixEightRefined(api, selection, registry, inverse, parentApi, rootPureRaw, P) {
 const checks=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const add=(name,ok,detail)=>checks.push({name,ok:!!ok,...(ok?{}:{detail})});
 const identity=(raw,pin,label)=>{const p=P.textPin(raw);add(label+".git",p.git_blob===pin.git_blob);add(label+".bytes",p.bytes===pin.bytes);add(label+".sha256",p.sha256===pin.sha256);};
 add("status.source_only",api.status==="SOURCE_COMPLETE_UNCOMPILED_SHARED_AUTHOR_PACKET_OUTSIDE_NATIVE64");
 add("execution.none",Object.values(api.execution).every(x=>x===false));
 add("independence.shared_author",api.authorship.author_review_is_independent===false&&api.independence.full_pair_peer==="PENDING_NOT_ASSERTED");
 const whole=new Map(api.whole_sources.map(s=>[s.module,s]));
 const all=api.retained_defining_contracts.concat(api.own_declarations);
 const records=new Map(all.map(d=>[d.module+"::"+d.qualified_name,d]));
 const bySimple=(mod,name)=>all.find(d=>d.module==="P196.W20ScalarT240."+mod&&d.name===name);
 const nodes=new Map(api.current_boundary.nodes.map(n=>[n.module,n]));
 const selected=new Map(selection.subjects.map(s=>[s.module,s]));
 const accepted=new Map(registry.map(s=>[s.module,s]));
 add("subjects.two",api.subjects.length===2);
 add("whole.unique",whole.size===api.whole_sources.length);
 add("declarations.unique",records.size===all.length);
 let totalAudits=0;
 for(const s of api.subjects){
  identity(s.full_source,s.source,s.module+".source");
  add(s.module+".whole_exact",whole.get(s.module)?.full_source===s.full_source);
  add(s.module+".literal_imports",same([...s.full_source.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),s.imports));
  add(s.module+".literal_options",same([...s.full_source.matchAll(/^set_option .+$/gm)].map(m=>m[0]),s.options));
  const audits=[...s.full_source.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[0]);
  add(s.module+".audit_order",same(audits,s.ordered_audits.map(a=>a.command)));
  add(s.module+".printed_names",same(s.expected_printed_names,s.ordered_audits.map(a=>a.qualified_name)));
  add(s.module+".no_escape",!/(^|\n)\s*(axiom\s|sorry\b|admit\b|#eval\b|native_decide\b|run_tac\b)/m.test(s.full_source));
  add(s.module+".no_nonstock_by_contra",!/\bby_contra\b/.test(s.full_source));
  for(const a of s.ordered_audits){
   const d=records.get(s.module+"::"+a.qualified_name);
   add(a.qualified_name+".public_audit",!!d&&d.visibility==="public");
   add(a.qualified_name+".literal_command",a.command==="#print axioms "+a.name);
  }
  totalAudits+=s.ordered_audits.length;
 }
 add("audits.six",totalAudits===6&&api.counts.ordered_audits===6);
 add("pure.root_source_exact",api.subjects[0].full_source===rootPureRaw);
 add("pure.root_pin",api.subjects[0].source.git_blob==="a880bedd14c4c8e8c5bcf3f17246b4e1c73ace14");
 for(const s of api.whole_sources){
  identity(s.full_source,s.source,s.module+".whole");
  const n=nodes.get(s.module);
  add(s.module+".current_node",!!n&&same(n.source,s.source));
  add(s.module+".literal_imports",same([...s.full_source.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),s.imports));
  add(s.module+".node_imports",same(n?.imports,s.imports));
 }
 for(const d of all){
  const key=d.module+"::"+d.qualified_name,s=whole.get(d.module);
  add(key+".source_identity",!!s&&same(s.source,d.source));
  add(key+".complete_body",!!s&&s.full_source.includes(d.full_declaration));
  add(key+".source_offset",!!s&&s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
  add(key+".type_prefix",d.full_declaration.startsWith(d.full_type));
  identity(d.full_declaration,d.declaration_identity,key+".body");
  if(d.kind==="theorem"&&/\blet\s/.test(d.full_type)){
   const proof=d.full_declaration.match(/\s*:=\s*by\b/);
   const boundary=proof?proof.index:(d.qualified_name==="W20ScalarT240.norm_append_eq"?d.full_declaration.lastIndexOf(":="):-1);
   add(key+".type_let_complete",boundary>=0&&d.full_type===d.full_declaration.slice(0,boundary).trimEnd());
  }
 }
 for(const d of api.direct_contracts)add("direct."+d.qualified_name,same(records.get(d.module+"::"+d.qualified_name),d));
 for(const d of api.own_bridge_contracts)add("own_bridge."+d.qualified_name,api.own_declarations.some(x=>same(x,d)));
 const edges=api.current_boundary.edges,edgeSet=new Set(edges.map(e=>e.from+"->"+e.to));
 add("graph.nodes_unique",nodes.size===api.current_boundary.nodes.length);
 add("graph.edges_unique",edgeSet.size===edges.length);
 add("graph.no_missing",api.current_boundary.missing.length===0);
 add("graph.no_cycles",api.current_boundary.cycles.length===0);
 const order=new Map(api.current_boundary.topological_modules.map((m,i)=>[m,i]));
 let project=0,sdk=0;const statuses={};
 for(const n of api.current_boundary.nodes){
  statuses[n.status]=(statuses[n.status]||0)+1;
  add(n.module+".pin_shape",/^[0-9a-f]{40}$/.test(n.source.git_blob)&&/^[0-9a-f]{64}$/.test(n.source.sha256)&&n.source.bytes>0);
  if(n.status==="ACCEPTED1073_RESTORE_ONLY"){
   const r=accepted.get(n.module);
   add(n.module+".accepted_source",!!r&&same(r.source,n.source));
   add(n.module+".accepted_imports",!!r&&same(r.imports,n.imports));
   add(n.module+".accepted_object",!!r&&same(r.object,n.accepted_object));
  }else if(n.status==="SELECTED_NATIVE64_OUTCOME_UNASSESSED"){
   const r=selected.get(n.module);
   add(n.module+".selected_source",!!r&&same(r.source,n.source));
   add(n.module+".selected_imports",!!r&&same(r.imports,n.imports));
   add(n.module+".selected_index",!!r&&r.index===n.current_selection.index);
   add(n.module+".selected_whole",whole.has(n.module));
  }else if(n.status==="SOURCE_ONLY_PARENT_OUTSIDE_NATIVE64"){
   const r=parentApi.subjects.find(s=>s.module===n.module);
   add(n.module+".parent_source",!!r&&same(r.source,n.source));
   add(n.module+".parent_imports",!!r&&same(r.imports,n.imports));
  }else{
   const r=api.subjects.find(s=>s.module===n.module);
   add(n.module+".own_source",n.status==="SOURCE_ONLY_NEW_OUTSIDE_NATIVE64"&&!!r&&same(r.source,n.source));
  }
  for(const imp of n.imports){
   add(n.module+"->"+imp+".edge",edgeSet.has(n.module+"->"+imp));
   if(imp.startsWith("P196."))add(n.module+"->"+imp+".topological",order.get(imp)<order.get(n.module));
   else add(n.module+"->"+imp+".exact_sdk",["Std","Lean"].includes(imp));
  }
 }
 for(const e of edges){
  add(e.from+"->"+e.to+".literal",nodes.get(e.from)?.imports.includes(e.to));
  if(e.kind==="project"){project++;add(e.from+"->"+e.to+".defined",nodes.has(e.to));}
  else {sdk++;add(e.from+"->"+e.to+".sdk_kind",e.kind==="sdk"&&["Std","Lean"].includes(e.to));}
 }
 add("graph.status_counts",same(statuses,api.current_boundary.status_counts));
 add("counts.nodes",nodes.size===api.counts.project_nodes);
 add("counts.edges",project===api.counts.project_edges&&sdk===api.counts.sdk_edges);
 add("counts.sources",whole.size===api.counts.whole_sources);
 add("counts.contracts",all.length===api.counts.inclusive_contracts&&api.own_declarations.length===api.counts.own_declarations&&api.retained_defining_contracts.length===api.counts.retained_contracts);
 add("counts.direct_aliases",api.direct_contracts.length===api.counts.direct_contracts&&api.direct_private_helper_bindings.length===api.counts.private_aliases);
 add("counts.status_partition",statuses.ACCEPTED1073_RESTORE_ONLY===api.counts.accepted1073&&statuses.SELECTED_NATIVE64_OUTCOME_UNASSESSED===api.counts.selected64_pending&&statuses.SOURCE_ONLY_PARENT_OUTSIDE_NATIVE64===2&&statuses.SOURCE_ONLY_NEW_OUTSIDE_NATIVE64===2);
 for(const a of api.direct_private_helper_bindings){
  const binding=whole.get(a.binding_module),target=whole.get(a.target_module),use=whole.get(a.use_module);
  add(a.alias+".binding_pin",!!binding&&same(binding.source,a.binding_source));
  add(a.alias+".binding_text",!!binding&&binding.full_source.includes(a.full_binding));
  add(a.alias+".target_pin",!!target&&same(target.source,a.target_source));
  add(a.alias+".target_body",!!target&&target.full_source.includes(a.target_declaration.full_declaration));
  add(a.alias+".use_pin",!!use&&same(use.source,a.use_source));
  add(a.alias+".local_body",!!use&&use.full_source.includes(a.local_declaration.full_declaration));
  add(a.alias+".local_calls_alias",a.local_declaration.full_declaration.includes(":= "+a.alias));
  for(const route of [a.import_route,a.target_import_route]){
   for(let i=0;i+1<route.length;i++)add(a.alias+".route."+i+"."+route[i+1],nodes.get(route[i])?.imports.includes(route[i+1]));
  }
 }
 for(const s of parentApi.subjects){
  add(s.module+".immutable_source",whole.get(s.module)?.full_source===s.full_source);
  const n=nodes.get(s.module);add(s.module+".outside64",n?.status==="SOURCE_ONLY_PARENT_OUTSIDE_NATIVE64");
 }
 const completion=inverse.partial_completion,o=completion.operation,r=completion.inverse;
 add("inverse.completion_forward",completion.full_before.slice(0,o.offset_utf16)+o.after+completion.full_before.slice(o.offset_utf16+o.before.length)===completion.full_after);
 add("inverse.completion_reverse",completion.full_after.slice(0,r.offset_utf16)+r.after+completion.full_after.slice(r.offset_utf16+r.before.length)===completion.full_before);
 identity(completion.full_before,completion.before,"inverse.partial");
 identity(completion.full_after,completion.after,"inverse.actual");
 add("inverse.current_actual",completion.full_after===api.subjects[1].full_source);
 for(const a of inverse.additions){
  const s=api.subjects.find(s=>s.module===a.module);
  add(a.module+".addition_exact",!!s&&same(s.source,a.after)&&s.full_source===a.full_after);
  add(a.module+".addition_reverse",a.before===null&&a.operation==="add_new_file"&&a.inverse_operation==="delete_only_this_new_file");
 }
 const actual=api.subjects[1].full_source;
 const structure=bySimple("Terminal69SixSeventhEightLateReturnRefinedActual","OriginalProfile");
 const parentStructure=parentApi.own_declarations.find(d=>d.name==="OriginalProfile");
 add("caller.original105",api.original_caller.original_witness_order.length===105&&new Set(api.original_caller.original_witness_order).size===105);
 add("caller.structure_header_exact",structure.full_type===parentStructure.full_type);
 const oldPublic=parentApi.own_declarations.find(d=>d.name==="caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_return_profile");
 const newPublic=bySimple("Terminal69SixSeventhEightLateReturnRefinedActual","caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_return_refined_profile");
 add("caller.public105_header_exact",oldPublic.full_type.replace(oldPublic.name,newPublic.name)===newPublic.full_type);
 const commonArgs=api.original_caller.original_witness_order.join(" ");
 add("caller.same_prior_argument_order",structure.full_declaration.includes("prior : Terminal69SixSeventhEightLateReturn.OriginalProfile width rows base "+commonArgs));
 add("caller.same_return_profile_path",actual.includes(api.original_caller.same_ten_profile_path.replace(/\.future$/,"")));
 add("caller.old_ten_bits_reused",actual.includes("simpa only [nthree] using returning.future"));
 add("caller.old_third_literal_join",actual.includes("nvalue.symm.trans returned.next5_three"));
 add("caller.no_seventh_five",!actual.includes("seventh69_five"));
 for(const guard of ["69).getD 6 0=6","67).getD 7 0=7","69).getD 7 0=8","75).getD 6 0=8"])add("caller.guard."+guard,structure.full_declaration.includes(guard));
 add("witness.retained16",api.witnesses.retained_late_naturals.length===8&&api.witnesses.retained_late_cuts.length===8);
 add("witness.retained_ten_inlets",api.witnesses.retained_ten_inlets.length===10);
 add("witness.new_thirteen",api.witnesses.new_naturals.length===7&&api.witnesses.new_cuts.length===6);
 add("witness.outer39",api.witnesses.conditional_outer_binders===39);
 for(const join of api.witnesses.retained_physical_joins)add("witness."+join,structure.full_declaration.includes(join));
 const generic=bySimple("Terminal69SixSeventhEightLateReturnRefinedActual","profile_refined").full_declaration;
 const history=bySimple("Terminal69SixSeventhEightLateReturnRefinedActual","RefinedHistory").full_declaration;
 add("generic.internal_width",generic.includes("old.prior.width_seven")&&generic.includes("have hw4 : 4≤width"));
 add("generic.same_actual_extend",generic.includes("5 3 (by decide) hw4 [7,10,3] ten.entry"));
 add("generic.fresh_actual_cut",generic.includes("change A.val=H rows (nextBase base) 5 4 at Acut"));
 add("generic.selection",generic.includes("unfold Terminal5TenThird.Selection at selected"));
 add("generic.actual_link",generic.includes("change H rows (nextBase base) 5 3=(u+H rows (nextBase base) 5 4)/10 at link"));
 add("generic.same_link_rewrites",generic.includes("rw [←ten.acut,←Acut] at link"));
 add("generic.root_same_ten_inlets",generic.includes("refined_certificate I75 I76 I77 I78 I79 K0 K1 K2 K3 K4 old.gate model_lower"));
 add("generic.same_q0",generic.includes("take_value _ _ 6 5 (by decide) old.prior.q0"));
 add("generic.same_q2",generic.includes("take_value _ _ 5 4 (by decide) old.prior.q2"));
 add("generic.same_q5",generic.includes("take_value _ _ 4 3 (by decide) old.prior.q5"));
 add("generic.complete_menu_normalization",generic.includes("[List.mem_cons,List.not_mem_nil,or_false]"));
 add("generic.exact_column_call",generic.includes("u p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A ten source choices Acut out5"));
 add("generic.exact_values_call",generic.includes("A B C D E F v w x y z t col"));
 add("generic.full_history_retained",history.includes("column : Terminal5TenThreeNineFuture.ColumnProfile"));
 add("generic.full_ten_retained",history.includes("ten : Terminal5TenThird.ActualProfile"));
 add("generic.full_return_retained",history.includes("prior : Terminal69SixSeventhEightLateReturn.ReturnProfile"));
 add("generic.no_new_public_width_premise",!newPublic.full_type.includes("hw"));
 const provider=bySimple("Terminal5TenThreeNineFutureActual","profile_columns");
 add("provider.exact_selected64_70",selected.get(provider.module)?.index===70&&provider.source.git_blob==="1418d8df1331afdc798cb8db58dc53f9cfcd13f5");
 add("provider.generic_no_original_five",!provider.full_type.includes("seventh69_five")&&!provider.full_type.includes("hfive")&&!provider.full_type.includes("base 69"));
 add("provider.future_values_retained",bySimple("Terminal5TenThreeNineFutureActual","ColumnProfile").full_declaration.includes("future : ∃ a11 b12 c13 d14 e15 f16 s12 u13 v14 w15 z16 : Nat"));
 add("provider.complete_ElevenHistory",!!bySimple("Terminal5TenThreeNineFutureActual","ElevenHistory"));
 add("result.exact_port",bySimple("Terminal69SixSeventhEightLateReturnRefinedAlgebra","RefinedPort").full_declaration.includes("(n=7 ∧ (x=4 ∨ x=5))"));
 add("result.next17",bySimple("Terminal69SixSeventhEightLateReturnRefinedActual","FutureValues").full_declaration.includes("(Q rows base 17).take 1=[10]"));
 for(const c of api.metadata_qualification.additional_type_corrections){
  const d=all.find(d=>d.module===c.module&&d.qualified_name===c.name);
  add(c.name+".complete_type_overlay",!!d&&d.full_type===c.after&&c.after.length>c.before.length);
 }
 for(const c of api.metadata_qualification.inherited_type_corrections){
  const d=all.find(d=>d.module===c.module&&d.qualified_name===c.name);
  add(c.name+".inherited_complete_type",!!d&&d.full_type===c.new_type);
 }
 return {schema:"P196_SIX_EIGHT_RETURN_REFINED_AUTHOR_STATIC_CHECKS_V1",status:checks.every(c=>c.ok)?"PASS_STATIC_ONLY":"FINDINGS",count:checks.length,findings:checks.filter(c=>!c.ok),checks,execution:{lean:false,classifier:false,certificate:false,provider_replay:false,native:false}};
}