function joinGuard30Delivery(d,H){
 const checks=[];const ck=(label,ok)=>checks.push({label,ok:!!ok}),eq=(label,a,b)=>ck(label,H.equal(a,b));
 const p3=p=>Object.fromEntries(["git_blob","bytes","sha256"].map(k=>[k,p[k]]));
 const a=d.api,i=d.index,m=d.map,h=d.handoff,it=d.interface;
 eq("API current interface",a.interface,d.pins.interface);eq("INDEX API",i.api,d.pins.api);eq("INDEX interface",i.interface,d.pins.interface);
 eq("HANDOFF API",h.api,d.pins.api);eq("HANDOFF INDEX",h.index,d.pins.index);eq("HANDOFF MAP",h.map,d.pins.map);
 eq("HANDOFF interface",h.interface,d.pins.interface);eq("APPEND base map",d.append.base_map,d.pins.map);
 eq("all disabled current artifact bindings",a.disabled_author_artifacts,it.artifacts);
 for(const [k,v]of Object.entries(d.artifactPins)){eq("complete artifact "+k,a.disabled_author_artifacts[k],v);}
 eq("API exact fourteen selected rows",a.selected_sources,d.manifest.build_order);
 eq("API exact current counts",a.counts,d.manifest.counts);eq("handoff exact counts",h.counts,d.manifest.counts);
 eq("API source bundle",a.complete_source_bundle,d.pins.bundle);eq("API public types",a.complete_public_types,d.pins.types);
 eq("API graph",a.current_dependency_bindings,d.pins.graph);eq("API owner",a.current_source_owner_qualification,d.pins.owner);
 eq("API manifest",a.manifest,d.pins.manifest);eq("API selection",a.selection,d.pins.selection);
 eq("API exact actual29 snapshot",a.original29.snapshot,d.manifest.guard29_consumption_snapshot);
 eq("API941 context",a.original29.context,d.pins.context);
 eq("API actual29 outcome partition",[a.original29.entered_sources,a.original29.rejected,a.original29.uninvoked,a.original29.new_admissions,a.original29.excluded_source_id_count],[1,1,13,0,941]);
 eq("API source review bindings",a.source_reviews,d.manifest.source_reviews);
 eq("API result contract",a.actual_result_contract,it.actual_result_contract);
 eq("API saved42 literal scope",a.saved42,it.saved42);eq("API affine5 literal scope",a.saved_affine,it.saved_affine);
 for(const k of ["controller","authority","workflow"]){eq("API frozen "+k,a.canonical_root_frozen[k],d.frozen[k]);eq("INDEX frozen "+k,i.root_frozen[k],d.frozen[k]);eq("HANDOFF frozen "+k,h.root_frozen[k],d.frozen[k]);}
 eq("API exact freeze",a.canonical_root_frozen.whole_inverse,d.pins.freeze);eq("INDEX exact freeze",i.root_frozen.inverse,d.pins.freeze);eq("HANDOFF exact freeze",h.root_freeze_inverse,d.pins.freeze);
 eq("API current bootstrap peer",a.canonical_root_frozen.bootstrap_peer,d.pins.bootstrapPeer);
 eq("INDEX current source0 peer",i.source0_current_peer,d.pins.sourcePeer);eq("HANDOFF current source0 peer",h.source0_peer,d.pins.sourcePeer);
 eq("INDEX scope",i.source_scope,{providers:47,sources:14,types:82,audits:65,source_bytes:200404,driver_bytes:72788});
 eq("author static comparisons",a.static.comparisons,395);eq("author static findings",a.static.findings,0);
 eq("author saved checks comparisons",d.authorChecks.comparisons,395);eq("author saved checks findings",d.authorChecks.findings,[]);
 eq("author checker pin",i.author_checker,a.static.checker);eq("author checks pin",i.author_checks,a.static.checks);
 eq("no author subject execution",Object.values(a.execution_by_author).every(x=>x===0),true);
 ck("no activation in map",![...m.files,...d.append.files].some(x=>x.path.endsWith("/ACTIVATE.json")));
 ck("no active source file in map",![...m.files,...d.append.files].some(x=>x.path.endsWith(".lean")));
 eq("map path uniqueness",new Set([...m.files,...d.append.files].map(x=>x.path)).size,37);
 eq("complete delivery paths",d.readback.rows.length,37);
 for(const row of d.readback.rows){ck("whole author text readback "+row.path,row.whole_text_readback);eq("author physical identity "+row.path,row.actual,row.expected);}
 const all=[...m.files,...d.append.files],lookup=path=>all.find(x=>x.path===path);
 for(const [key,path]of Object.entries(it.primary_paths)){if(key==="activation")continue;const row=lookup(path);ck("required active path present "+key,!!row);if(row)eq("required active path exact "+key,p3(row),d.frozen[key]??d.pins[key]);}
 for(const k of ["controller","authority","workflow"]){const suffix=k==="controller"?"CONTROLLER.py":k==="authority"?"AUTHORITY.json":"WORKFLOW.yml.txt";const row=all.find(x=>x.path.endsWith("/author-disabled/"+suffix));ck("disabled history path "+k,!!row);if(row)eq("disabled history identity "+k,p3(row),d.artifactPins[k]);}
 eq("findings preserved in current freeze",d.freeze.preserved_schema_finding,d.pins.finding);
 eq("held schema history remains",a.qualifications.some(x=>x.includes("initial authority schema defect")),true);
 return {schema:"P196_GUARD30_INDEPENDENT_FINAL_DELIVERY_JOIN_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),author_paths:37,execution:{native:0,source:0,provider:0,observer:0,endpoints:0,refs:0}};
}
