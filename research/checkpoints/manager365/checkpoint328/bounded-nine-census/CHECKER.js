"use strict";
function reviewNine(input,H,S,P){
 const rows=[],check=(name,actual,expected)=>rows.push({name,pass:JSON.stringify(actual)===JSON.stringify(expected),actual,expected});
 const spec=input.report,body=pin=>{if(typeof input.bodies[pin]!=="string")throw Error("Missing exact input "+pin);return input.bodies[pin];};
 const census=JSON.parse(body(spec.original_census)),cur=JSON.parse(body(spec.checkpoint.current)),fr=JSON.parse(body(spec.checkpoint.frontier)),graph=JSON.parse(body(spec.checkpoint.parent_graph));
 const get=(x,p)=>p.split(".").reduce((a,k)=>a[k],x);
 for(const ref of input.manifest){check("identity:"+ref.git_blob,H.ident(body(ref.git_blob)),ref);}
 check("original_uncached_inventory",census.prior_bounded_census.filter(x=>x.cached===false).map(x=>x.pin),spec.sources.map(x=>x.pin));
 check("current_parent_graph",cur.frontier_inheritance.exact_parent_blob,spec.checkpoint.parent_graph);
 check("frontier_parent_graph",fr.parent_graph.blob,spec.checkpoint.parent_graph);
 check("inherit_all_unmodified",fr.parent_graph.inherit_all_unmodified_nodes,true);
 let count=0;const map=new Map(spec.sources.map(x=>[x.module,x.pin])),edges=[];
 for(const r of spec.sources){
  const b=body(r.pin),ds=S.scan(b),masked=P.mask(b),sites=[...masked.matchAll(/\bby_contra\b/g)],node=get(graph,r.owner_graph_path);
  check(r.pin+":identity",H.ident(b),r.identity);
  check(r.pin+":graph_source",node[r.owner_source_key],r.pin);
  check(r.pin+":graph_owner",node.owner,r.owner);
  check(r.pin+":graph_complete",node.complete,r.prior_complete);
  check(r.pin+":graph_receipt",node.receipt,r.prior_receipt);
  check(r.pin+":namespace","P196."+b.match(/^namespace (.+)$/m)[1],r.module);
  const imports=[...b.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  check(r.pin+":imports",imports,r.imports);
  check(r.pin+":executable_site_count",sites.length,r.direct_owned_by_contra);
  check(r.pin+":postfreeze_path_qualification",r.reachability_from_post_freeze_entry_sources,"UNKNOWN_NOT_RECONSTRUCTED_IN_THIS_BOUNDED_REVIEW");
  for(const imp of imports)if(map.has(imp))edges.push({from:r.pin,to:map.get(imp),literal_import:imp});
  count+=sites.length;
  for(let z=0;z<sites.length;z++){
   const m=sites[z],site=r.sites[z],d=ds.find(d=>m.index>=d.offset&&m.index<d.end);
   check(r.pin+":offset",m.index,site.offset_utf16);
   check(r.pin+":line",b.slice(0,m.index).split("\n").length,site.line);
   check(r.pin+":header",d.header,site.header);
   check(r.pin+":target",d.type,site.target);
   check(r.pin+":positive_goal",site.target,"9 < L");
   check(r.pin+":local_name",b.slice(m.index).match(/^by_contra ([^\s]+)/)[1],site.negated_local_name);
   check(r.pin+":exact_old_line",b.split("\n")[site.line-1],site.old_span);
   check(r.pin+":core_replacement",site.proposed_span,"  apply Classical.byContradiction\n  intro small");
   check(r.pin+":remaining_proof",d.body.includes("have width : L = 9 := by omega")&&d.body.includes("exact notFive mirror"),true);
  }
 }
 check("nine_sources",spec.sources.length,9);check("one_direct_site",count,1);
 check("verified_direct_edges",edges,spec.verified_bounded_import_edges);
 check("available_core_signature",body(spec.available_core.source).includes(spec.available_core.signature+" :="),true);
 check("separate_measured_log",body(spec.external_measured_log).includes(":29:3: error: unknown tactic"),true);
 return{schema:"p196.agent295.bounded-nine-independent-checks.v1",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),rows,execution:"CLOUD_JS_TEXT_DATA_ONLY",native:0};
}
return reviewNine;