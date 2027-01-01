function checkGuard36FinalDelivery(input,readText,H){
 const rows=[],ok=(name,pass)=>rows.push({name,pass:!!pass}),same=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256,eq=(a,b)=>H.canonical(a)===H.canonical(b),raw=p=>readText(p.git_blob),doc=p=>JSON.parse(raw(p)),R=input.references;
 for(const[k,p]of Object.entries(R))ok("Complete final delivery reference "+k,same(H.textPin(raw(p)),p));
 const A=doc(R.API),I=doc(R.INDEX),M=doc(R.MAP),P=doc(R.APPEND),RB=doc(R.READBACK),HO=doc(R.HANDOFF),IF=doc(R.interface),F=doc(R.freeze),B=doc(I.canonical_binding),MAN=doc(R.manifest);
 ok("API and index bind exact current interface",same(A.interface,R.interface)&&same(I.interface,R.interface));
 const expected={...IF.artifacts,controller:R.controller,authority:R.authority,workflow:R.workflow};
 for(const[k,p]of Object.entries(expected))ok("Canonical API artifact "+k,same(A.artifacts[k],p));
 for(const k of ["controller","authority","workflow","manifest","selection"]){
  ok("Canonical INDEX primary "+k,same(I.primary[k],R[k]));
  const path=k==="workflow"?MAN.workflow_path:MAN.checkpoint_root+"/"+({controller:"CONTROLLER.py",authority:"AUTHORITY.json",manifest:"MANIFEST.json",selection:"SELECTION.json"}[k]);
  ok("Canonical physical path "+k,M.files.some(r=>r.path===path&&same(r.pin||r,R[k])));
 }
 ok("API freeze matches Root complete inverse and frozen primaries",same(A.root_freeze.whole_inverse,R.freeze)&&eq(A.root_freeze.frozen_primary,{authority:R.authority,controller:R.controller,workflow:R.workflow}));
 ok("INDEX and handoff retain exact Root freeze",same(I.whole_Root_freeze,R.freeze)&&same(HO.whole_Root_freeze,R.freeze));
 ok("Canonical binding retains complete disabled history",same(B.author_interface,R.interface)&&same(B.whole_root_freeze,R.freeze)&&eq(B.disabled_primary,{controller:IF.artifacts.controller,authority:IF.artifacts.authority,workflow:IF.artifacts.workflow})&&eq(B.frozen_primary,{authority:R.authority,controller:R.controller,workflow:R.workflow}));
 ok("No hidden freeze metadata source/provider changes",B.source_data_changed===false&&B.provider_qualification_changed===false&&B.execution_by_author===false&&eq(B.only_five_fields,F.permitted_fields));
 ok("Current counts and nineteen source order exact",eq(A.counts,IF.counts)&&eq(I.counts,IF.counts)&&eq(A.fixed_source_order,IF.source_order)&&A.fixed_source_order.length===19);
 ok("Retained source bundle identity and bytes",same(A.whole_source_driver_bundle.document,IF.artifacts.bundle)&&A.whole_source_driver_bundle.sources===19&&A.whole_source_driver_bundle.source_bytes===232310&&A.whole_source_driver_bundle.byte_literal_from_original35===true);
 ok("Retained complete type table identity and bytes",same(A.complete_public_type_bindings.document,IF.artifacts.types)&&A.complete_public_type_bindings.public_types===75&&A.complete_public_type_bindings.exact_driver_bytes===99038&&A.complete_public_type_bindings.byte_literal_from_original35===true);
 ok("Retained dependency graph58 plus19",same(A.complete_dependency_graph.document,IF.artifacts.graph)&&A.complete_dependency_graph.modules===77&&A.complete_dependency_graph.providers===58&&A.complete_dependency_graph.selected===19);
 ok("Current source-owner metadata matches whole reviewed interface",same(A.current_source_owner_qualification.document,IF.artifacts.owner)&&same(A.current_source_owner_qualification.root_graph,IF.current_source_scope.root_graph)&&same(A.current_source_owner_qualification.root_targets,IF.current_source_scope.root_targets)&&same(A.current_source_owner_qualification.root_qualification,IF.current_source_scope.root_owner_qualification));
 ok("Measured successor correction exact metadata",eq(A.measured_correction,IF.measured_correction));
 ok("Saved58 component and prior scopes exact metadata",eq(A.saved58_component,IF.saved58));
 ok("Historical35 zero-entry field contract exact",eq(A.original35_pre_entry,IF.historical35_pre_entry_binding)&&A.original35_pre_entry.source_partition_claim===false&&A.original35_pre_entry.adoption_claim===false);
 ok("Output contract explicitly points to complete interface",same(A.output_contract.interface,R.interface)&&eq(A.output_contract.path,["actual_result_contract"]));
 const files=M.files.concat(P.files),paths=files.map(r=>r.path);
 ok("Exactly44 canonical plus3 appended placements",M.files.length===44&&P.files.length===3&&files.length===47&&new Set(paths).size===47);
 ok("All publication files exclude activation leaf",M.no_ACTIVATE===true&&files.every(r=>!r.path.endsWith("/ACTIVATE.json")));
 for(const r of files)ok("Complete author placement: "+r.path,same(H.textPin(raw(r.pin||r)),r.pin||r));
 const mapped=new Set(files.map(r=>(r.pin||r).git_blob));
 ok("All literal disabled primary aliases remain mapped",["controller","authority","workflow"].every(k=>mapped.has(IF.artifacts[k].git_blob)));
 ok("All historical disabled metadata remains mapped",mapped.has(A.historical_disabled_API.git_blob)&&mapped.has(I.historical_disabled_INDEX.git_blob)&&mapped.has(I.historical_disabled_MAP.git_blob));
 ok("Append and complete readback bind current canonical map",same(P.parent_map,R.MAP)&&same(RB.map,R.MAP)&&RB.paths===44);
 ok("Whole canonical root freeze and binding are mapped",mapped.has(R.freeze.git_blob)&&mapped.has(I.canonical_binding.git_blob));
 ok("Handoff exact current API/index/map/readback",same(HO.API,R.API)&&same(HO.INDEX,R.INDEX)&&same(HO.MAP,R.MAP)&&same(HO.READBACK,R.READBACK));
 ok("Current canonical handoff frozen triple",eq(HO.frozen,{authority:R.authority,controller:R.controller,workflow:R.workflow}));
 const AC=doc(I.checks);
 ok("Author narrow checks remain337 with zero failures",AC.comparisons===337&&AC.failures===0&&I.check_comparisons===337&&I.check_failures===0&&same(A.static.results,I.checks));
 ok("Author claims no source/native/ref/endpoint execution",Object.values(A.execution).every(v=>v===false)&&Object.values(HO.execution).every(v=>v===false));
 ok("Final metadata retains Root stage and observer holds",eq(A.root_freeze.holds,F.holds)&&A.root_freeze.activation_authorization_by_this_metadata===false&&A.root_freeze.no_staging_or_activation_authorized_by_this_API===true);
 return{schema:"P196_GUARD36_FINAL_AUTHOR_DELIVERY_DISTINCT_CHECKS_V1",comparisons:rows.length,findings:rows.filter(x=>!x.pass),rows,scope:"Finite current canonical API/map/readback join atop closed code/data and five-field freeze checks.",execution:{native:0,original_endpoints:0,refs:0,activation:0}};
}
