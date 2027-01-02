function replayCurrent28Assembly(B,H,U){
 const J=k=>JSON.parse(B[k].text),canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const checks=[],ck=(label,a,b=true)=>{const pass=eq(a,b);checks.push({label,pass});if(!pass)throw Error(label);};
 for(const [name,r]of Object.entries(B))ck("complete input "+name,H(r.text),r.identity);
 const d=J("delta"),m=J("manifest"),c=J("catalog"),p=J("providers"),t=J("templates"),protocol=J("protocol"),selection=J("selection"),rows=[...p.accepted_pairs,...p.compiled_proof_providers];
 ck("delta exact basis/current",[d.basis,d.current],[B.basis_controller.identity,B.controller.identity]);
 ck("delta stored-order UTF16",[d.operations.length,d.offset_units,d.offset_basis],[20,"UTF16_CODE_UNITS","SEQUENTIAL_CURRENT_TEXT_IN_STORED_ORDER"]);
 let f=B.basis_controller.text;
 d.operations.forEach((o,i)=>{ck("forward span "+(i+1),f.slice(o.offset_utf16,o.offset_utf16+o.before.length),o.before);f=f.slice(0,o.offset_utf16)+o.after+f.slice(o.offset_utf16+o.before.length);});
 ck("whole forward result",f,B.controller.text);
 let r=f;
 [...d.operations].reverse().forEach((o,i)=>{ck("inverse span "+(i+1),r.slice(o.offset_utf16,o.offset_utf16+o.after.length),o.after);r=r.slice(0,o.offset_utf16)+o.before+r.slice(o.offset_utf16+o.after.length);});
 ck("whole inverse result",r,B.basis_controller.text);
 const source=selection.map((_,i)=>B["source"+(i+1)]),driver=selection.map((_,i)=>B["driver"+(i+1)]);
 ck("all original selected source bytes",source.map(x=>x.identity),selection.map(x=>x.source));ck("all selected driver bytes",driver.map(x=>x.identity),selection.map(x=>x.driver));
 const build=Function(B.catalog_generator.text+";return buildCurrent28Catalog;")(),catalog=build(source,driver,selection,J("source_review_map"),J("source_claims"),H);
 ck("full exact catalogue regeneration",JSON.stringify(catalog,null,2)+"\n",B.catalog.text);
 const initial=new Map(rows.map(x=>[x.module,x])),selected=new Map(c.sources.map(x=>[x.module,x])),needed=new Set();
 function visit(module){if(selected.has(module)){for(const q of selected.get(module).imports.filter(x=>x.startsWith("P196.")))visit(q);return;}const q=initial.get(module);if(!q)throw Error("missing copied module "+module);if(needed.has(module))return;needed.add(module);for(const parent of q.imports.filter(x=>x.startsWith("P196.")))visit(parent);}
 c.sources.forEach(x=>visit(x.module));
 ck("exact all28 required copies",rows.every(x=>needed.has(x.module))&&needed.size===28);
 const seen=new Set(),edges=[];rows.forEach(x=>{for(const q of x.imports.filter(y=>y.startsWith("P196."))){if(!seen.has(q))throw Error("copy order "+q);edges.push([x.module,q]);}seen.add(x.module);});
 ck("copied edge count",edges.length,33);ck("selected edge vector",c.selected_target_dependencies.map(x=>[x.consumer_index,x.provider_index]),[[2,1],[4,3]]);
 ck("native limits frozen",[m.limits,m.cohort_budget_seconds,m.job_timeout_seconds],[{address_space_bytes:8589934592,per_process_seconds:1200,threads:1},19800,21600]);
 ck("complete templates",[t.prepared_manifest,t.renderer,t.source_catalog,t.provider_catalog,t.fixture_checker,t.fixture_report],[B.manifest.identity,B.renderer.identity,B.catalog.identity,B.providers.identity,B.integration_checker.identity,B.integration_report.identity]);
 ck("full protocol operative tuple",protocol.operative,Object.fromEntries([["controller","controller"],["prepared_manifest","manifest"],["catalog","catalog"],["providers","providers"],["renderer","renderer"],["workflow","workflow"],["action","action"],["launcher","launcher"]].map(([k,v])=>[k,B[v].identity])));
 ck("protocol selected source IDs",protocol.activation.source_git_blobs,c.sources.map(x=>x.source_identity.git_blob));ck("protocol prefix/owner",[protocol.prefix,protocol.live_owner],[m.prefix,m.owner_anchor]);
 ck("exact three-field freeze whitelist",protocol.freeze_whitelist,["status","review_evidence.current_distinct_control_review","review_evidence.Root_freeze_review"]);
 ck("template current fresh paths",t.selected_sources.map(x=>x.global_entry_path),c.sources.map(x=>m.global_source_entry_prefix+"/"+x.source_identity.git_blob+".json"));
 const gen=Function(B.fixture_generator.text+";return renderEvenZeroCompleteRawSyntheticFixture;")(),fixture=gen(B,H);
 ck("exact complete typed fixture regeneration",JSON.stringify(fixture,null,2)+"\n",B.typed_fixture.text);
 ck("fixture has no native authority",[fixture.synthetic,fixture.output.repository_mutations_performed,fixture.output.native_processes_performed],[true,0,0]);
 const F=U.pythonFunctionSpans(B.controller.text),old=U.pythonFunctionSpans(B.basis_controller.text);
 for(const n of["run_process","limit_child","required_run","check_target","reserve_original","resolve_direct_dependencies","direct_dependency_plan","root_binding_expected","build_imported_audit","audit_output","live_claim","read_root_binding"])ck("literal guard "+n,F[n].text,old[n].text);
 return{schema:"P196_CURRENT28_EXACT_ASSEMBLY_REPLAY_V1",qualification:"Pure JavaScript exact text/identity/metadata checks only; no Python/native/payload/claim/ref action.",comparison_count:checks.length,findings:0,checks,delta_spans:20,copied_required:needed.size,copied_edges:edges.length,selected_edges:[[2,1],[4,3]],input_identities:Object.fromEntries(Object.entries(B).map(([k,v])=>[k,v.identity]))};
}
