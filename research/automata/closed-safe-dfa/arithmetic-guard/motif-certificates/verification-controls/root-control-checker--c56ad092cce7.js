
function reviewNative15Control(load,H){
 const checks=[],findings=[];function ck(label,value){checks.push({label,pass:!!value});if(!value)findings.push(label);}
 const M=load("native15_manifest"),P=load("native14_manifest"),I=load("native15_control_interface"),S=load("native15_fixed_selection");
 const eq=H.equal,at=(v,path)=>path.reduce((a,k)=>a[k],v);
 for(const kind of ["controller","manifest","workflow","publisher"]){
  const inv=load("native15_"+kind+"_inverse"),before=load("native14_"+kind+"_raw"),after=load("native15_"+kind+"_raw");
  ck(kind+" complete before identity",eq(H.textPin(before),inv.before)&&before===inv.before_utf8);
  ck(kind+" complete after identity",eq(H.textPin(after),inv.after)&&after===inv.after_utf8&&eq(inv.after,I.subject[kind]));
  let f=before;
  inv.ordered_edits.forEach((e,n)=>{ck(kind+" forward region "+n,f.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);});
  ck(kind+" full forward reconstruction",f===after);
  let b=after;
  [...inv.ordered_edits].reverse().forEach((e,n)=>{ck(kind+" inverse region "+n,b.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after);b=b.slice(0,e.at_utf16)+e.before+b.slice(e.at_utf16+e.after.length);});
  ck(kind+" full inverse reconstruction",b===before);
 }
 function funcs(s){const a=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(a.map((x,i)=>[x[1],s.slice(x.index,i+1<a.length?a[i+1].index:s.length)]));}
 const oldF=funcs(load("native14_controller_raw")),newF=funcs(load("native15_controller_raw")),literal=[],changed=[];
 for(const n of Object.keys(oldF)){if(oldF[n]===newF[n])literal.push(n);else changed.push(n);}
 ck("all29 inherited controller functions present",Object.keys(oldF).length===29&&eq(Object.keys(oldF),Object.keys(newF)));
 ck("23 literal gates",literal.length===23);
 ck("six known identity or authority functions",eq(changed.slice().sort(),["write_api","activation_guard","validate_inputs","restore_qualified","main","preserve_current_evidence"].sort()));
 for(const n of ["invoke_original_guard","import_type_audit","install_fresh_object","install_runtime","audits","get_blob","content_at","request","download","check"])ck("literal gate "+n,literal.includes(n));
 for(const k of ["runtime","official_sdk_modules","sdk_provenance","limits","preservation"])ck("unchanged "+k,eq(M[k],P[k]));
 for(const k of Object.keys(P.baseline))ck("retained historical authority "+k,eq(M.baseline[k],P.baseline[k]));
 ck("current actual138 pin",eq(M.baseline.actual138,load("actual138_providers_pin")));
 ck("current1044 pin",eq(M.baseline.current1044,load("native14_current_pin")));
 ck("actual Native14 admission pin",eq(M.baseline.native14_adoption,load("native14_adoption_pin")));
 ck("actual Native14 ratification pin",eq(M.baseline.native14_ratification,load("native14_ratification_pin")));
 ck("CP687 actual adoption publication",M.baseline.native14_adoption_checkpoint==="cef042de1d6ab86065772c53027d151980441208");
 const providers=load("actual138_providers").providers,prior=load("actual135_providers")?.providers,cur=load("native14_current"),ad=load("native14_adoption");
 ck("literal first135 and original three admissions",prior&&eq(providers.slice(0,135),prior)&&eq(providers.slice(135),ad.source_and_type_admissions));
 ck("qualified counts",providers.length===138&&providers.reduce((n,p)=>n+p.object.bytes,0)===76907488);
 ck("exact1044 exclusion authority",eq(M.current_consumption.authority,load("native14_current_pin"))&&eq(M.current_consumption.excluded_source_ids,cur.excluded_source_ids)&&cur.count===1044&&new Set(cur.excluded_source_ids).size===1044);
 ck("fixed4 selection",M.build_order.length===4&&eq(M.counts,S.counts)&&eq(M.counts,I.counts));
 let sourceB=0,driverB=0,typeN=0,auditN=0;
 for(const t of M.build_order){
  const f=S.targets[t.index],api=load("native15_target_"+t.index+"_api"),peer=load("native15_target_"+t.index+"_peer");
  const src=load("native15_target_"+t.index+"_source_raw"),drv=load("native15_target_"+t.index+"_driver_raw");
  ck(t.module+" frozen pins",t.module===f.module&&eq(t.source,f.source)&&eq(t.api,f.API)&&eq(t.peer,f.peer)&&eq(t.public_type_audit.source,f.driver));
  ck(t.module+" full source/driver API consumer",at(api,t.api_source_text_path)===src&&at(api,t.api_driver_text_path)===drv);
  ck(t.module+" peer identity layout",["TOP_LEVEL","SUBJECT"].includes(t.peer_identity_layout));
  const pi=t.peer_identity_layout==="TOP_LEVEL"?peer:peer.subject;
  ck(t.module+" exact closed peer",peer.status===t.peer_status&&eq(at(peer,t.peer_findings_check.path),[])&&eq(pi.source,t.source)&&eq(pi.driver,t.public_type_audit.source)&&eq(pi.API,t.api));
  ck(t.module+" complete type count",api.public_types.length===f.public_types&&f.public_types===t.public_type_audit.public_type_count);
  const sa=[...src.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1].includes(".")?x[1]:t.namespace+"."+x[1]);
  const da=[...drv.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]);
  ck(t.module+" exact ordered source and type audits",eq(sa,t.audits)&&eq(da,t.audits)&&eq(at(api,t.api_ordered_audits_path),t.audits)&&eq(t.audits,t.public_type_audit.audits));
  ck(t.module+" fresh source identity",!cur.excluded_source_ids.includes(t.source.git_blob)&&!providers.some(p=>p.module===t.module));
  ck(t.module+" no proof placeholders",!/\b(sorry|admit|native_decide|sorryAx)\b/.test(src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  const imports=[...src.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
  ck(t.module+" literal imports",eq(imports,t.imports));
  sourceB+=t.source.bytes;driverB+=t.public_type_audit.source.bytes;typeN+=t.public_type_audit.public_type_count;auditN+=t.audits.length;
 }
 ck("measured fixed4 totals",sourceB===39414&&driverB===8988&&typeN===18&&auditN===13);
 const join=load("native15_owner_join"), byModule=new Map(providers.map(p=>[p.module,p]));
 for(const node of join.nodes){
  if(node.status==="EXACT_CURRENT138_QUALIFIED_PROVIDER"){
   const p=byModule.get(node.module);ck("qualified owner "+node.module,p&&eq(p.source,node.source)&&eq(p.object,node.object)&&eq(p.imports,node.imports));
  }else{
   const t=M.build_order.find(t=>t.module===node.module);ck("fresh owner "+node.module,t&&eq(t.source,node.source)&&eq(t.imports,node.imports));
  }
 }
 ck("owner join count",join.nodes.length===24&&join.counts.qualified===20&&join.counts.selected_fresh===4);
 const controller=load("native15_controller_raw"),workflow=load("native15_workflow_raw"),pub=load("native15_publisher_raw");
 ck("manifest pinned in controller",controller.includes("MANIFEST_PIN="+JSON.stringify(I.subject.manifest)));
 ck("workflow exact controller pin",workflow.includes("pin="+JSON.stringify(I.subject.controller)));
 ck("single activation workflow path",workflow.includes("paths:\n      - "+I.activation_path)&&workflow.includes("github.run_attempt == 1 && github.run_number == 1"));
 ck("full evidence preservation",workflow.includes("if: always()")&&workflow.includes("actions/upload-artifact@v4"));
 ck("no workflow_dispatch",!workflow.includes("workflow_dispatch"));
 ck("flat release identity consumer retained",pub.includes('release.status!=="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"')&&pub.includes("Object.prototype.hasOwnProperty.call(release,k)")&&pub.includes("H.equal(release[k],bindings[k])"));
 ck("actual-parent and absent-activation guard",pub.includes("actual-parent mismatch")&&pub.includes('d.some(x=>x.name==="ACTIVATE.json")'));
 ck("nonforced exact-parent publication",pub.includes("expected_sha:head")&&pub.includes("force:false")&&pub.includes("parent_sha:head"));
 ck("publisher syntax only",!!new Function("tools","store","load",pub+";return activateFinite196Native15;"));
 return{schema:"P196_NATIVE15_ROOT_CONTROL_CHECKS_V1",comparisons:checks.length,checks,literal_functions:literal,changed_functions:changed,findings};
}
