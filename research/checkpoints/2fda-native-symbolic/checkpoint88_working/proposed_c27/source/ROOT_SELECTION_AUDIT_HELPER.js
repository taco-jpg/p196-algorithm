function(){
 const cut=load("c27SourceCut"),draft=load("c27SourceProposalCut"),old=load("c25V2SourceCut"),d=load("c27SourceProposalDelta"),pd=load("c27SourceParentDelta"),reg=load("acceptedCap372Registry"),mods=load("accepted372ModuleMap"),bodies=load("c27SourceBodies"),h=eval("("+load("rootTextPinsFastHelper")+")"),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=x=>({blob:x.blob,sha256:x.sha256,bytes:x.bytes}),clone=x=>JSON.parse(JSON.stringify(x)),checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const srcpin=v=>({blob:v.source_blob,sha256:v.source_sha256,bytes:v.source_bytes});
 ck("exact-frozen-parent",cut.parent.commit==="fefb0a7a4241177fa46631673acae8823ac67e6c"&&cut.parent.tree==="b998f77b5eb9ba2539f65a69656fe81e370652f5"&&load("c27SourceParentFreshCommit").sha===cut.parent.commit&&load("c27SourceParentFreshCommit").tree.sha===cut.parent.tree);
 ck("original-current-cut-body-pins",eq(h(load("c27SourceCutBody")),load("c27SourceCutPins"))&&eq(h(load("c27SourceProposalCutBody")),load("c27SourceProposalCutPins")));
 ck("source-selection-author-checks-all-complete",load("c27SourceProposalAuthorAudit").check_count===1146&&load("c27SourceProposalAuthorAudit").checks.length===1146&&load("c27SourceProposalAuthorAudit").checks.every(x=>x.pass)&&load("c27SourceParentAuthorAudit").check_count===24&&load("c27SourceParentAuthorAudit").checks.every(x=>x.pass));
 ck("exact372-registry-and-metadata-pins",eq(pin(cut.accepted_registry),load("acceptedCap372RegistryPins"))&&eq(pin(cut.accepted_module_metadata),load("accepted372ModuleMetadataPins"))&&cut.accepted_pairs===372&&cut.input_files===744&&cut.accepted_raw_member_bytes===261640078);
 ck("global373-separate-exact-prefix",eq(load("acceptedCap373Registry").pairs.slice(0,372),reg.pairs)&&!Object.hasOwn(mods,"P196.NeutralNineCap.EightBulkPhaseNineLatePredecessors"));
 let rawBytes=0,baseEdges=0;
 for(const r of reg.pairs){
  const v=mods[r.module];ck("exact-base-pair:"+r.module,!!v&&v.source_sha256===r.source_sha256&&v.object_sha256===r.object_sha256);rawBytes+=v.source_bytes+v.object_bytes;
  for(const x of v.imports.filter(x=>x.startsWith("P196."))){baseEdges++;ck("closed-base-edge:"+r.module+":"+x,!!mods[x]);}
 }
 ck("exact-base-totals",reg.pairs.length===372&&Object.keys(mods).length===372&&rawBytes===261640078&&baseEdges===642);
 const selected=Object.values(cut.target_orders).flat(),removed=d.removed_complete_modules,repair=d.replacements.map(x=>x.module);
 ck("13-minus4-original-complete-equals9",Object.keys(old.sources).length===13&&selected.length===9&&new Set(selected).size===9&&removed.length===4&&eq(Object.keys(cut.sources),selected));
 ck("exact-two-groups-and-retained-order",eq(Object.keys(cut.target_orders),["five_five","late_predecessors"])&&eq(cut.target_orders.five_five,old.target_orders.five_five.slice(2))&&eq(cut.target_orders.late_predecessors,old.target_orders.late_predecessors));
 for(const m of removed){const a=load("accepted373ModuleMap")[m];ck("removed-original-accepted-target:"+m,!!a&&!cut.sources[m]&&a.source_sha256===old.sources[m].source_sha256&&a.original_run_id===51874070642&&a.original_attempt===1);}
 ck("exact-seven-original-blocked-records",d.unchanged_blocked_modules.length===7&&d.unchanged_blocked_modules.every(m=>eq(cut.sources[m],old.sources[m])));
 let fwd=clone(old.sources);for(const m of removed)delete fwd[m];for(const r of d.replacements){ck("exact-two-record-replacement:"+r.module,eq(r.before,old.sources[r.module])&&eq(r.after,cut.sources[r.module]));fwd[r.module]=clone(r.after);}fwd=Object.fromEntries(selected.map(m=>[m,fwd[m]]));
 ck("exact-source-record-forward-delta",eq(fwd,draft.sources)&&eq(fwd,cut.sources));
 let rev=clone(cut.sources);for(const r of d.replacements)rev[r.module]=clone(r.before);for(const m of removed)rev[m]=clone(old.sources[m]);rev=Object.fromEntries(Object.keys(old.sources).map(m=>[m,rev[m]]));ck("exact-source-record-reverse-delta",eq(rev,old.sources));
 let parentForward=clone(draft);
 for(const x of pd.changes){ck("parent-metadata-delta:"+x.key,Object.hasOwn(parentForward,x.key)===x.old_present&&eq(x.old_present?parentForward[x.key]:null,x.before));if(x.new_present)parentForward[x.key]=clone(x.after);else delete parentForward[x.key];}
 parentForward=Object.fromEntries(pd.new_key_order.map(k=>[k,parentForward[k]]));
 ck("parent-delta-exact-forward-raw",JSON.stringify(parentForward,null,2)+"\n"===load("c27SourceCutBody"));
 let parentReverse=clone(cut);for(const x of [...pd.changes].reverse()){if(x.old_present)parentReverse[x.key]=clone(x.before);else delete parentReverse[x.key];}parentReverse=Object.fromEntries(pd.old_key_order.map(k=>[k,parentReverse[k]]));
 ck("parent-delta-exact-reverse-raw",JSON.stringify(parentReverse,null,2)+"\n"===load("c27SourceProposalCutBody")&&pd.changes.length===9);
 const derivedEdges=[];let sourceBytes=0;const endpoints=[];
 for(const m of selected){
  const v=cut.sources[m],b=bodies[m],prior=old.sources[m],pp=m.replaceAll(".","/");
  ck("source-raw-pins:"+m,eq(h(b),srcpin(v)));sourceBytes+=v.source_bytes;endpoints.push(...v.endpoints);
  ck("source-paths:"+m,v.source==="sources/"+pp+".lean"&&v.object==="lib/"+pp+".olean"&&v.control_source==="targets/"+pp+".lean");
  ck("source-imports:"+m,eq(b.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),v.imports));
  const prints=b.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14));
  ck("source-namespace-prints:"+m,b.includes("namespace "+v.namespace+"\n")&&eq(prints,v.printed_endpoint_literals)&&eq(prints.map(x=>x.startsWith(v.namespace+".")?x:v.namespace+"."+x),v.endpoints));
  ck("source-options:"+m,eq(b.split("\n").filter(x=>x.startsWith("set_option ")).map(x=>x.slice(11)),v.resource_options));
  ck("source-unaccepted-and-no-C26-overlap:"+m,!mods[m]&&!load("c26SourceCut")?.sources?.[m]&&!cut.exclusions.C26_all9_targets.includes(m)&&v.accepted===false&&v.new_strict_execution==="NOT_INVOKED");
  ck("prior-source-review-prefix-preserved:"+m,eq(v.source_reviews.slice(0,prior.source_reviews.length),prior.source_reviews));
  for(const r of prior.source_reviews){const f=load("c25OriginalFrozenControlManifest").files[r.control_path];ck("exact-inherited-review-control:"+m+":"+r.blob,!!f&&f.blob===r.blob&&f.sha256===r.sha256&&f.bytes===r.bytes);}
  for(const dep of v.imports.filter(x=>x.startsWith("P196."))){const order=cut.target_orders[v.group],kind=mods[dep]?"ACCEPTED372":"EARLIER_SAME_GROUP";ck("closed-target-import:"+m+":"+dep,!!mods[dep]||(order.indexOf(dep)>=0&&order.indexOf(dep)<order.indexOf(m)));derivedEdges.push({from:m,to:dep,group:v.group,kind});}
 }
 ck("exact9-24-126653-source-totals",sourceBytes===126653&&sourceBytes===cut.source_bytes&&endpoints.length===24&&new Set(endpoints).size===24&&cut.source_count===9&&cut.printed_endpoint_count===24);
 ck("exact16-target-edges",eq(derivedEdges,cut.project_import_edges)&&derivedEdges.length===16&&derivedEdges.filter(x=>x.kind==="ACCEPTED372").length===11&&derivedEdges.filter(x=>x.kind==="EARLIER_SAME_GROUP").length===5);
 for(const [i,m]of repair.entries()){
  const r=load(i===0?"c27TwelveRepairRootReview":"c27Phase21RepairRootReview"),rp=load(i===0?"c27TwelveRepairRootReviewPins":"c27Phase21RepairRootReviewPins"),s=r.current_source||r.source;
  ck("independent-narrow-repair-exact-current:"+m,eq(pin(s),srcpin(cut.sources[m]))&&cut.sources[m].source_reviews.some(x=>eq(pin(x),rp))&&r.checks.every(x=>x.pass===true));
  ck("repair-original-version-remains-exact-failed:"+m,eq(pin(r.original_source),srcpin(old.sources[m])));
 }
 const closureResults={};
 for(const [g,order]of Object.entries(cut.target_orders)){
  const seen=new Set(),edges=[],accepted=new Set(),targets=new Set();
  function walk(m){if(seen.has(m))return;seen.add(m);const v=cut.sources[m]||mods[m];if(!v)throw Error("Missing closure "+m);if(cut.sources[m]){if(!order.includes(m))throw Error("Cross-group target "+m);targets.add(m);}else accepted.add(m);for(const dep of v.imports.filter(x=>x.startsWith("P196."))){edges.push({from:m,to:dep});walk(dep);}}
  for(const m of order)walk(m);
  const x=cut.dependency_closures[g],sorted=a=>[...a].sort(),edgeSort=a=>a.map(e=>e.from+"->"+e.to).sort();
  ck("full-transitive-closure:"+g,eq(sorted(accepted),x.accepted_modules)&&eq(sorted(targets),x.targets)&&eq(edgeSort(edges),edgeSort(x.project_import_edges))&&x.accepted_count===accepted.size&&x.target_count===targets.size&&x.project_import_edge_count===edges.length&&eq(x.target_order,order));
  closureResults[g]={accepted:accepted.size,targets:targets.size,edges:edges.length};
 }
 ck("restoration-append3-exact-metadata",cut.restoration_requirement.reviewed_base===369&&cut.restoration_requirement.added_original_pairs===3&&cut.restoration_requirement.added_original_members===6&&cut.restoration_requirement.added_raw_bytes===4427681&&cut.restoration_requirement.new_append_is_stage19===true);
 ck("no-execution-or-new-acceptance",Object.values(cut.execution).every(x=>x===0)&&cut.acceptance_delta===0&&cut.runnable===false&&cut.source_or_proof_acceptance_inferred_from_review===false);
 const out={schema:"P196_ROOT_C27_FROZEN372_SOURCE_SELECTION_AUDIT_V1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,check_count:checks.length,cut:load("c27SourceCutPins"),parent:cut.parent,accepted_registry:load("acceptedCap372RegistryPins"),accepted_module_metadata:load("accepted372ModuleMetadataPins"),source_count:9,printed_endpoint_count:24,source_bytes:sourceBytes,base_edges:baseEdges,target_edges:derivedEdges,closures:closureResults,source_record_forward_reverse_exact:true,parent_metadata_forward_reverse_exact:true,accepted_raw_objects_redecoded:0,proof_invocations:0,accepted_delta:0,C26_frozen369_unchanged:true,global373_unchanged:true,actual196_resolved:false};
 store("c27SourceRootAudit",out);if(out.status!=="PASS")throw Error(JSON.stringify(checks.filter(x=>!x.pass)));return {checks:checks.length,closures:closureResults,status:out.status};
}
