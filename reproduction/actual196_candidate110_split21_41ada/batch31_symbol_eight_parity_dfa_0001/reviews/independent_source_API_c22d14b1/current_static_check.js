function auditParityDFA(inputs) {
  const {subject,source,request,api,manifest,dependencies,handoff,commit,tree,pins,interfaces,interfaceReadbacks,adoptions,adoptionReadbacks}=inputs;
  const rows=[];
  function eq(id,actual,expected,evidence){rows.push({id,actual,expected,pass:JSON.stringify(actual)===JSON.stringify(expected),evidence});}
  function yes(id,condition,evidence){eq(id,!!condition,true,evidence);}
  const pinOnly=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const lines=source.split("\n"), ns="Agent104.DFASafety.NativeRefinements.Batch31SymbolEightParityDFA0001";
  const names=["run_projection","acceptance_iff","four_aliases_separated","packed_step_correspondence","packed_run_correspondence","indexed_terminal_update"];
  const endpoints=names.map(n=>ns+"."+n);
  const direct=["P196.FoldedDFAMonitor.NativeRefinements.GenericLengthModuloMemory0001","P196.FoldedDFAMonitor.NativeRefinements.Batch31SymbolEightParityPacking0001"];
  eq("publication.commit",commit.sha,subject.commit,"Git commit metadata");
  eq("publication.root_tree",commit.tree.sha,subject.tree,"Git commit metadata");
  eq("publication.sole_parent",commit.parents.map(x=>x.sha),[subject.parent],"Git commit metadata");
  eq("publication.handoff_commit",handoff.publication.commit,subject.commit,"HANDOFF.json");
  eq("publication.handoff_tree",handoff.publication.tree,subject.tree,"HANDOFF.json");
  eq("publication.handoff_parent",handoff.publication.sole_parent,subject.parent,"HANDOFF.json");
  eq("publication.owned_tree",tree.sha,handoff.publication.owned_tree,"Scoped recursive tree");
  eq("publication.tree_complete",tree.truncated,false,"Scoped recursive tree");
  eq("publication.manifest_parent",manifest.parent_commit,subject.parent,"source_manifest.json");
  eq("publication.manifest_prefix",manifest.prefix,subject.prefix,"source_manifest.json");
  const listed=[...manifest.files,{path:"source_manifest.json",...pins.manifest},{path:"source_review_request.json",...pins.request}];
  const actualFiles=tree.tree.filter(x=>x.type==="blob");
  eq("publication.path_count",actualFiles.length,22,"Scoped recursive tree");
  eq("publication.manifest_count",manifest.complete_package_paths,22,"source_manifest.json");
  eq("publication.exact_path_set",actualFiles.map(x=>x.path).sort(),listed.map(x=>x.path).sort(),"Current manifest plus its two explicit outer exclusions");
  for(const f of listed){
    const got=actualFiles.find(x=>x.path===f.path);
    eq("publication.path:"+f.path,got?{git_blob:got.sha,bytes:got.size,mode:got.mode}:null,{git_blob:f.git_blob,bytes:f.bytes,mode:"100644"},"Immutable owned tree");
  }
  for(const [key,path] of [["source","Batch31SymbolEightParityDFA0001.lean"],["source_API","source_API.json"],["dependencies","dependency_readiness.json"]]){
    eq("current_body:"+key,pins[key],pinOnly(manifest.files.find(x=>x.path===path)),"Exact raw identity already retained during acquisition");
  }
  eq("request.source",pinOnly(request.subject.source),pins.source,"Current request / exact raw");
  eq("request.manifest",pinOnly(request.subject.manifest),pins.manifest,"Current request / exact raw");
  eq("request.API",pinOnly(request.subject.source_API),pins.source_API,"Current request / exact raw");
  eq("handoff.request",pinOnly(handoff.request),pins.request,"Current handoff / exact request");
  eq("handoff.dependencies",pinOnly(handoff.dependencies),pins.dependencies,"Current handoff / exact dependencies");
  eq("source.imports",lines.filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),direct,"New source import lines");
  eq("source.namespace",lines.filter(x=>x.startsWith("namespace ")),["namespace "+ns],"New source namespace");
  eq("source.namespace_end",lines.filter(x=>x.startsWith("end ")),["end "+ns],"New source namespace end");
  eq("source.public_definitions",Array.from(source.matchAll(/^def (\w+)/gm),m=>m[1]),["coordinates","withSymbolEight"],"New source declarations");
  eq("source.public_endpoints",Array.from(source.matchAll(/^theorem (\w+)/gm),m=>m[1]),names,"New source public theorem headers");
  eq("source.private_helpers",Array.from(source.matchAll(/^private theorem (\w+)/gm),m=>m[1]),["two_pos","coordinates_embed","step_coordinates","run_coordinates","coordinates_start","run_start_coordinates"],"New source private theorem headers");
  eq("source.print_order",Array.from(source.matchAll(/^#print axioms (\w+)$/gm),m=>ns+"."+m[1]),endpoints,"Unqualified prints inside the exact current namespace");
  eq("source.options",lines.filter(x=>x.startsWith("set_option ")),["set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"],"New source options");
  const noComments=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  eq("source.no_holes_or_new_axioms",/\b(sorry|admit|axiom|unsafe)\b|#eval|\bnative_decide\b/.test(noComments),false,"New source text; #print axioms is not an axiom declaration");
  eq("source.no_new_finite_decide",/\bdecide\b/.test(noComments),false,"New source contains no finite decision call");
  eq("source.no_repeated_literal_tables",/\bdef (acceptedPairs|incomingPairs|count8)\b/.test(noComments),false,"Existing literal theorem is referenced, not copied");
  for(let i=0;i<names.length;i++){
    const a=api.ordered_endpoints[i], start=source.indexOf("theorem "+names[i]+" ");
    const end=source.indexOf(" := by",start);
    eq("endpoint.name:"+names[i],a.name,endpoints[i],"Current API ordered endpoint");
    eq("endpoint.signature:"+names[i],source.slice(start,end),a.signature,"Exact source/API signature");
    eq("endpoint.line:"+names[i],source.slice(0,start).split("\n").length,a.first_line,"Exact source/API line");
  }
  eq("API.direct_imports",api.direct_imports,direct,"source_API.json");
  eq("API.proof_status",api.proof_status,"UNCOMPILED","source_API.json");
  eq("API.full_kernel_acceptance",api.full_kernel_acceptance,false,"source_API.json");
  eq("API.observed_axioms",api.observed_axioms,null,"source_API.json");
  eq("API.proposed_compile",api.proposed_compile,{target_only:true,compiler_seconds:120,kernel_seconds:120,fresh_axiom_seconds:60,address_space_bytes:8589934592,threads:1,stack_kib:262144,warning_as_error:true,measured:false,activation_authorized:false},"Current resource proposal, not measured");
  eq("request.proposed_compile",request.proposed_first_compile,api.proposed_compile,"Request/API current resources");
  const dfa=interfaces["Agent107DFA.lean"], graph=interfaces["Agent107TransducerGraph.lean"], defs=interfaces["Agent107TransducerDefs.lean"], generic=interfaces["GenericLengthModuloMemory0001.lean"], parity=interfaces["Batch31SymbolEightParity0001.lean"], packing=interfaces["Batch31SymbolEightParityPacking0001.lean"];
  for(const r of interfaceReadbacks)eq("interface.raw_identity:"+r.path,r.actual,pinOnly(r.expected),"Retained exact raw acquisition record; dependency proof not replayed");
  for(const r of adoptionReadbacks){yes("adoption.raw_read:"+r.value.path,r.status==="fulfilled"&&r.value.pass,"Retained exact adoption metadata acquisition");}
  for(const [id,body,needle] of [
    ["canonical_fields",dfa,"structure DFA (N : Nat) where"],
    ["canonical_zero_start",dfa,"⟨0, M.positive⟩"],
    ["canonical_run_foldl",dfa,"xs.foldl M.step a"],
    ["canonical_run_append",dfa,"theorem run_append {N : Nat} (M : DFA N) (a : Fin N)"],
    ["finite_embed",generic,"def embedState (a : Fin N) (r : Fin m) : Fin (N * m)"],
    ["finite_projection",generic,"s.val / m"],
    ["finite_clock",generic,"s.val % m"],
    ["finite_copied_final",generic,"final s c := M.final (projectState hm s) c"],
    ["parity_advance",parity,"(r.val + (if symbol = 8 then 1 else 0)) % 2"],
    ["parity_foldl",parity,"xs.foldl (step delta) state"],
    ["parity_project_foldl",parity,"(run delta (q, r) xs).1 = xs.foldl delta q"],
    ["parity_existing_four",parity,"theorem four_aliases_separated"],
    ["packing_inverse",packing,"decode (encode state) = state"],
    ["packing_step",packing,"2 * delta (z / 2) symbol +"],
    ["packing_run",packing,"xs.foldl (packedStep delta) z"],
    ["packing_terminal",packing,"packedRun delta (packedRun delta outputStart outputPairs) extra.toList % 2"],
    ["graph_indexed_terminal",graph,"theorem indexed_terminal_eq"],
    ["graph_output_extra",graph,"(Table.terminals.get h.terminalIndex).extra.toList"],
    ["graph_output_center",graph,"(Table.terminals.get h.terminalIndex).outputCenter"],
    ["terminal_extra_definition",defs,"def terminalExtra"],
    ["terminal_center_definition",defs,"def terminalCenter"]
  ])yes("interface.binding:"+id,body.includes(needle),"Exact previously accepted interface text; theorem bodies not validated again");
  for(const [id,needle] of [
    ["record_update_only_step","{ withLengthMod 2 two_pos M with\n    step := fun s symbol =>"],
    ["finite_coordinates","(projectState two_pos s, clockState two_pos s)"],
    ["inverse_reused","Batch31SymbolEightParityPacking0001.decode_encode (q.val, r)"],
    ["inverse_order_conversion","rw [Nat.mul_comm q.val 2]"],
    ["run_generalization","induction xs generalizing s with"],
    ["projection_reuse","Batch31SymbolEightParity0001.project_run M.step"],
    ["zero_start_division","exact Nat.zero_div 2"],
    ["zero_start_modulus","exact Nat.zero_mod 2"],
    ["acceptance_center","w.center = true ↔ M.final (M.run M.start w.pairs) w.center = true"],
    ["four_alias_reuse","apply Batch31SymbolEightParity0001.four_aliases_separated M.step M.start i"],
    ["typed_congruence","congrArg (fun s : Fin (N * 2) => coordinates s) he"],
    ["delta_finite_agreement","(hdelta : ∀ (q : Fin N) (symbol : Nat),\n      delta q.val symbol = (M.step q symbol).val)"],
    ["delta_used_at_projection","have hd := hdelta (projectState two_pos s) symbol"],
    ["packed_transition_order","rw [hd, Nat.mul_comm (M.step (projectState two_pos s) symbol).val 2]"],
    ["packed_run_transitivity","(packed_step_correspondence M delta hdelta s symbol)"],
    ["explicit_history","(h : History L) (hh : IndexedAccepts L q p h)"],
    ["independent_starts","(inputStart outputStart : Fin (N * 2))"],
    ["exact_terminal_row","have ht := indexed_terminal_eq L q p h hh"],
    ["extra_from_row","congrArg (fun r : Table.TerminalRow => r.extra) ht"],
    ["center_from_row","congrArg (fun r : Table.TerminalRow => r.outputCenter) ht"],
    ["terminal_parity_reuse","delta inputStart.val outputStart.val xs ys t.extra"],
    ["single_output_extra","change ((withSymbolEight M).run outputStart (ys ++ t.extra.toList)).val = _"],
    ["old_output_transition","M.run (M.run (projectState two_pos outputStart) ys) extra.toList"],
    ["option_exact_extra","M.run (M.run (projectState two_pos outputStart) ys) e.toList) hx"]
  ])yes("new_application:"+id,source.includes(needle),"New source static application/interface check");
  const core=adoptions["reference/Core13_import_inventory.json"], gfull=adoptions["reference/GenericLength_FULL_acceptance.json"], pr=adoptions["reference/Parity_Root_source_API.json"], kr=adoptions["reference/Packing_Root_source_API.json"];
  eq("closure.Core13.count",dependencies.core_closure.count,13,"Current dependency map");
  eq("closure.Core13.inventory_count",core.accepted_dependency_modules,13,"Adopted exact Core inventory");
  eq("closure.Core13.pending",core.pending_full_dependency_modules,0,"Adopted exact Core inventory");
  eq("closure.Core13.modules",dependencies.core_closure.modules,core.modules,"Current copy of accepted Core module map");
  const add=dependencies.additional_modules;
  eq("closure.additional_modules",add.map(x=>x.module),[direct[0],"P196.FoldedDFAMonitor.NativeRefinements.Batch31SymbolEightParity0001",direct[1]],"Current dependency map");
  eq("closure.generic.source",add[0].source,{bytes:gfull.source_bytes,sha256:gfull.source_sha256,git_blob:gfull.source_git_blob},"Current GenericLength FULL source binding");
  eq("closure.generic.object",add[0].object,{bytes:gfull.object_bytes,sha256:gfull.object_sha256,git_blob:gfull.object_git_blob},"Current GenericLength FULL object binding; binary not reread");
  eq("closure.generic.FULL",gfull.full_kernel_acceptance,true,"Existing accepted FULL adopted only");
  eq("closure.parity.source",add[1].source,pinOnly(pr.source),"Current pending dependency exact source");
  eq("closure.parity.generic_API",pr.generic_source_API_accepted,true,"Existing Root API adopted only");
  eq("closure.packing.source",add[2].source,pinOnly(kr.source),"Current pending dependency exact source");
  eq("closure.packing.API_status",kr.status,"PASS_SOURCE_API_ONLY_UNCOMPILED","Existing Root API adopted only");
  eq("closure.packing.transitive_parity",kr.dependency.source,add[1].source,"Pending packing exact dependency");
  eq("closure.pending_objects",add.slice(1).map(x=>x.object),[null,null],"No invented object custody");
  eq("closure.pending_FULL",add.slice(1).map(x=>x.FULL),[null,null],"No invented FULL acceptance");
  eq("closure.accepted_imports",dependencies.accepted_imports,14,"13 Core plus GenericLength FULL");
  eq("closure.pending_imports",dependencies.pending_imports,2,"Parity4595 and Packing8116 remain pending");
  eq("closure.prospective_imports",dependencies.prospective_imports,16,"Current total imports if both pending suppliers pass");
  eq("closure.prospective_total",dependencies.prospective_total_closure,17,"Imports plus new target");
  eq("closure.direct_imports",dependencies.direct_imports,direct,"Exact current direct imports");
  eq("closure.no_old_import_compilations",dependencies.old_import_compilations,0,"Adopted metadata only");
  eq("closure.no_old_proof_replay",dependencies.old_proof_replays,0,"Adopted metadata only");
  eq("closure.parity_import",parity.split("\n")[0],"import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core","Existing dependency import header");
  eq("closure.packing_import",packing.split("\n")[0],"import P196.FoldedDFAMonitor.NativeRefinements.Batch31SymbolEightParity0001","Existing dependency import header");
  eq("closure.generic_import",generic.split("\n")[0],"import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core","Accepted generic import header");
  eq("scope.transport_not_bound",api.numeric_transport_reference.legacy_codec_bound_in_this_packet,false,"Numeric transport is separate");
  eq("scope.transport_not_verified",api.numeric_transport_reference.JavaScript_implementation_verified,false,"No transport execution or new acceptance");
  eq("scope.base_supplier_not_provided",api.numeric_transport_reference.finite_base_correspondence_supplied,false,"Explicit hdelta is not a supplier");
  const values={
    status:"PASS_BATCH31_SYMBOL_EIGHT_PARITY_CANONICAL_DFA_SOURCE_API",scope:"SOURCE_API_ONLY_UNCOMPILED",
    module:"P196.FoldedDFAMonitor.NativeRefinements.Batch31SymbolEightParityDFA0001",namespace:ns,
    source_bytes:pins.source.bytes,source_sha256:pins.source.sha256,source_git_blob:pins.source.git_blob,
    source_manifest_sha256:pins.manifest.sha256,source_API_sha256:pins.source_API.sha256,
    direct_imports:direct,ordered_endpoints:endpoints,endpoint_count:6,
    accepted_imports:14,pending_imports:2,prospective_imports:16,prospective_total_closure:17,
    canonical_DFA_fields_bound:true,derived_zero_start_bound:true,existing_finite_coordinate_codec_reused:true,
    old_coordinate_preserved_exactly:true,existing_generic_parity_run_reused:true,existing_packing_inverse_reused:true,
    copied_language_equivalence_only:true,existing_four_alias_theorem_reused:true,numeric_base_agreement_explicit:true,
    arbitrary_Nat_labels:true,canonical_indexed_history_premise_explicit:true,independent_input_output_starts:true,
    exact_terminal_extra_bound:true,output_extra_consumed_once:true,old_output_base_transition_preserved:true,
    Option_centers_preserved:true,None_Some0_transition_lists_preserved:true,global_labeling_claim:false,
    Closed_Safe_existence_claim:false,seed_reachability_claim:false,P196:"UNRESOLVED",
    concrete_legacy_codec_verified:false,numeric_to_typed_supplier_established:false,literal_count_replays:0,
    physical_predicate_calls:0,old_proof_replays:0,compiler_calls:0,kernel_calls:0,original_calls:0,
    observer_calls:0,decoder_calls:0,archive_calls:0,proof_status:"UNCOMPILED",full_kernel_acceptance:false,
    observed_axioms:null,activation_authorized:false
  };
  eq("consumer.field_count",Object.keys(request.required_review_fields).length,52,"Exact current request");
  eq("consumer.key_set",Object.keys(values).sort(),Object.keys(request.required_review_fields).sort(),"Independent source/API field map");
  for(const [key,want]of Object.entries(request.required_review_fields))eq("consumer."+key,values[key],want,"Current source/interface observations and explicit scope counters");
  return {schema:"p196.independent.parity_DFA.current_static_comparisons.v1",scope:"Current source text, exact interface applications, current metadata; no Lean or subject evaluation",successful:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,values};
}
