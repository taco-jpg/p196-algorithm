export const checkDelivery = function(x,H){
 const out=[],ck=(label,pass)=>out.push({label,pass:!!pass}),eq=(a,b)=>H.canonical(a)===H.canonical(b),p3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const rows=[...x.map.files,...x.append.files],seen=new Set();
 ck("58_author_paths",rows.length===58);
 for(const r of rows){ck("readback_"+r.path,x.readbacks.some(q=>q.pin.git_blob===r.git_blob&&q.pass&&eq(q.pin,p3(r))));ck("unique_path_"+r.path,!seen.has(r.path));seen.add(r.path);}
 ck("no_ACTIVATE_or_active_Lean_source",rows.every(r=>!r.path.endsWith("/ACTIVATE.json")&&!r.path.startsWith("lean/")));
 const byPath=new Map(rows.map(r=>[r.path,p3(r)])),root=x.map.root;
 for(const [path,p]of [[root+"/CONTROLLER.py",x.current.controller],[root+"/AUTHORITY.json",x.current.authority],[root+"/MANIFEST.json",x.current.manifest],[root+"/SELECTION.json",x.current.selection],[x.interface.primary_paths.workflow,x.current.workflow],[root+"/INTERFACE.json",x.interfacePin],[root+"/FULL_API.json",x.apiPin],[root+"/INDEX.json",x.indexPin]])ck("canonical_path_"+path,eq(byPath.get(path),p));
 for(const k of ["controller","authority","workflow","manifest","selection"])ck("API_current_"+k,eq(x.api.artifacts[k],x.current[k]));
 for(const [k,p]of Object.entries(x.interface.artifacts))if(!["controller","authority","workflow"].includes(k))ck("API_inherited_artifact_"+k,eq(x.api.artifacts[k],p));
 for(const k of ["counts","fixed_source_order","complete_63_type_bindings","whole_source_driver_bundle","complete_68_module_graph","current_source_owner_qualification","actual32","saved54_component","parent_executed_guard32","root_independent_target_binding","root_current54_qualification","whole_inverse","output_contract","source_and_driver_extent_convention","source_status","work","execution","preentry_correction"])ck("API_current_literal_"+k,eq(x.api[k],x.disabledAPI[k]));
 ck("API_current_interface",eq(x.api.interface,x.interfacePin));
 ck("API_disabled_history",eq(x.api.disabled_author_api,x.disabledAPIPin));
 ck("API_whole_refreeze",eq(x.api.root_freeze.complete,x.freezePin));
 ck("API_five_fields",eq(x.api.root_freeze.prescribed_fields,x.interface.root_freeze.permitted_fields));
 ck("API_held_original_freeze",x.api.root_freeze.historical_held_freeze.git_blob==="9aa5bc877bc1419461f004c5bfd67541c3d805f3");
 ck("API_current_bounded_peer",JSON.stringify(x.api.bounded_bootstrap_peer).includes(x.bootstrapPeerPin.git_blob));
 ck("bootstrap_current_triple",eq(x.bootstrapPeer.subject,x.currentTriple));
 ck("bootstrap_no_findings",eq(x.bootstrapPeer.findings,[]));
 const indexMap={API:x.apiPin,INTERFACE:x.interfacePin,CONTROLLER:x.current.controller,AUTHORITY:x.current.authority,WORKFLOW:x.current.workflow,MANIFEST:x.current.manifest,SELECTION:x.current.selection,ROOT_FREEZE:x.freezePin,STATUS_CORRECTION:x.correctionPin};
 for(const[k,p]of Object.entries(indexMap)){ck("INDEX_"+k,eq(x.index[k],p));if(k in x.handoff)ck("HANDOFF_"+k,eq(x.handoff[k],p));}
 ck("handoff_counts",x.handoff.source_count===14&&x.handoff.source_bytes===176833&&x.handoff.driver_bytes===77365&&x.handoff.complete_public_types===63&&x.handoff.ordered_source_audits===49&&x.handoff.restored_providers===54&&x.handoff.restored_object_bytes===37465576&&x.handoff.excluded_source_identities===953);
 ck("handoff_current_findings",x.handoff.current_findings===0);
 ck("handoff_exact_map",eq(x.handoff.MAP,x.mapPin));
 ck("root_only_native_owner",x.interface.activation_owner==="ROOT_ONLY"||/Root|ROOT/.test(JSON.stringify(x.interface.activation_owner)));
 return out;
};
