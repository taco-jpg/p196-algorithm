function checkThirdRepair(H,input){
 const {oldApi,api,inverse,oldDecls,newDecls,closure,adoption,stdout,receipt,consumed,qualified,parentQualified}=input;
 const checks=[],add=(id,pass)=>checks.push({id,pass:!!pass});
 const old=oldApi.subject,current=api.subject;
 add("source.old_hash",H.equal(H.textPin(old.source_text),old.source));
 add("source.current_hash",H.equal(H.textPin(current.source_text),current.source));
 add("source.inverse_old",H.equal(inverse.before.source,old.source)&&inverse.before.source_text===old.source_text);
 add("source.inverse_current",H.equal(inverse.after.source,current.source)&&inverse.after.source_text===current.source_text);
 add("delta.one_site",inverse.changes.length===1);
 let f=old.source_text;
 for(const [i,c]of inverse.changes.entries()){add("delta."+i+".forward_unique",f.split(c.before).length===2);f=f.replace(c.before,c.after);}
 add("delta.forward_complete",f===current.source_text);
 let r=current.source_text;
 for(const [i,c]of [...inverse.changes].reverse().entries()){add("delta."+i+".reverse_unique",r.split(c.after).length===2);r=r.replace(c.after,c.before);}
 add("delta.reverse_complete",r===old.source_text);
 const inserted="  change columns (afterNearFullWord a b h n) 0 =\n    columns (sourceWord a' h' k') 0 at hc\n";
 add("delta.only_beta_normalization",inverse.changes[0].after.replace(inserted,"")===inverse.changes[0].before);
 add("decls.count",oldDecls.length===21&&newDecls.length===21);
 for(const [i,a]of oldDecls.entries()){
  const b=newDecls[i];add("decl."+i+".name",a.qualified_name===b.qualified_name);
  add("decl."+i+".header",a.full_header===b.full_header);
  add("decl."+i+".modifier",a.modifier===b.modifier);
  add("decl."+i+".current_slice",current.source_text.slice(b.source_start_utf16,b.source_end_utf16)===b.full_declaration);
  add("decl."+i+".body_hash",H.equal(H.textPin(b.full_declaration),b.declaration_identity));
  if(a.name!=="afterNearFull_ne_source")add("decl."+i+".unchanged_body",a.full_declaration===b.full_declaration);
 }
 add("public.count11",api.public_contracts.length===11);
 add("audits.exact9",api.audits.length===9&&H.equal(api.audits,oldApi.audits)&&H.equal(current.source_text.match(/^#print axioms .+$/gm),old.source_text.match(/^#print axioms .+$/gm)));
 add("imports.exact",H.equal(old.source_text.match(/^import .+$/gm),current.source_text.match(/^import .+$/gm)));
 add("options.exact",H.equal(old.source_text.match(/^set_option .+$/gm),current.source_text.match(/^set_option .+$/gm)));
 add("driver.whole_literal",H.equal(api.imported_type_driver,oldApi.imported_type_driver));
 add("driver.hash",H.equal(H.textPin(api.imported_type_driver.source_text),inverse.public_type_driver_unchanged));
 add("driver.types11",(api.imported_type_driver.source_text.match(/^example /gm)||[]).length===11);
 add("driver.child_namespace",api.imported_type_driver.source_text.includes("namespace "+current.module+"\n"));
 add("diagnostic.hash",H.equal(H.textPin(stdout),inverse.original_stdout));
 add("diagnostic.beta_goal",stdout.includes("hc : (fun w => columns w 0) (afterNearFullWord a b h n) = (fun w => columns w 0) (sourceWord a' h' k')"));
 add("diagnostic.original_sorryAx",stdout.includes("afterNearFull_ne_source' depends on axioms: [sorryAx]"));
 add("receipt.rejected",receipt.status==="REJECTED"&&receipt.exit_code===1&&receipt.adoptable_object===false);
 add("receipt.original_source",H.equal(receipt.source,old.source));
 add("receipt.stdout",receipt.stdout.sha256===H.textPin(stdout).sha256&&receipt.stdout.bytes===H.textPin(stdout).bytes);
 add("consumption.original_source",H.equal(consumed.target.source,old.source)&&consumed.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed.reentry_allowed===false);
 add("qualified.rejected",qualified.status==="REJECTED"&&qualified.usable_fresh_object===false);
 add("source.no_admission",!/\b(?:sorry|admit|native_decide)\b/.test(current.source_text));
 add("closure.count14",closure.modules.length===14&&new Set(closure.modules.map(x=>x.module)).size===14);
 const map=Object.fromEntries(closure.modules.map(x=>[x.module,x]));
 for(const [i,u]of closure.modules.entries()){
  add("closure."+i+".source_hash",H.equal(H.textPin(u.source_text),u.source));
  add("closure."+i+".imports",H.equal((u.source_text.match(/^import .+$/gm)||[]).map(l=>l.slice(7).trim()),u.imports));
 }
 add("closure.current_subject",H.equal(map[current.module].source,current.source));
 add("closure.no_failed_family",!closure.modules.some(u=>u.source.git_blob==="3f2fef2234e46e6b420927788ae1cdfc865aeee2"));
 add("closure.no_failed_third",!closure.modules.some(u=>u.source.git_blob===old.source.git_blob));
 for(const [i,d]of api.accepted_defining_contracts.entries()){
  const u=map[d.module];add("contract."+i+".source",!!u&&H.equal(u.source,d.source));
  add("contract."+i+".literal",!!u&&u.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 }
 add("contracts.retained41",api.accepted_defining_contracts.length===41&&H.equal(api.accepted_defining_contracts,oldApi.accepted_defining_contracts));
 for(const [i,p]of api.parents.entries()){
  const row=adoption.accepted.find(x=>x.module===p.unit.module),q=parentQualified[p.unit.module];
  add("parent."+i+".source",!!row&&H.equal(row.source,p.unit.source));
  add("parent."+i+".object",!!row&&H.equal(row.object,p.actual_provider.object));
  add("parent."+i+".whole_source",H.equal(H.textPin(p.unit.source_text),p.unit.source));
  add("parent."+i+".actual_source_PASS",q.status==="PASS"&&q.original.status==="PASS"&&q.original.exit_code===0&&q.usable_fresh_object===true);
  add("parent."+i+".actual_type_PASS",q.imported_type_audit.status==="PASS"&&q.imported_type_audit.exit_code===0);
  add("parent."+i+".actual_object",H.equal(q.original.candidate_object,p.actual_provider.object)&&H.equal(q.source,p.unit.source));
  for(const [j,d]of p.public_contracts.entries()){
   add("parent."+i+".contract."+j+".source",H.equal(d.source,p.unit.source));
   add("parent."+i+".contract."+j+".literal",p.unit.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  }
 }
 add("graph.counts",api.graph.accepted_external_providers===13&&api.graph.nodes.length===14&&api.graph.project_edge_count===16&&api.graph.SDK_edge_count===1);
 const edges=closure.modules.flatMap(u=>u.imports.map(dep=>({from:u.module,to:dep,kind:dep.startsWith("P196.")?"PROJECT":"OFFICIAL_SDK"})));
 add("graph.exact_edges",H.equal(edges,api.graph.edges));
 for(const [i,e]of api.graph.edges.entries())add("graph."+i+".closed",!!map[e.from]&&(e.kind==="OFFICIAL_SDK"?e.to==="Std":!!map[e.to]));
 add("scope.fresh_uncompiled",api.status==="SOURCE_ONLY_UNCOMPILED_MEASURED_REPAIR");
 add("scope.no_execution",api.source_execution===0&&api.provider_replay===0&&api.ref_actions===0);
 return {schema:"P196_THIRD_GUARD9_FULL_DELTA_METADATA_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.pass),source_execution:0,provider_replay:0};
}