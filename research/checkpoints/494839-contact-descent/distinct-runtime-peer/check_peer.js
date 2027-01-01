function checkContactDescent(x,H){
 const checks=[],findings=[],ck=(name,p)=>{checks.push({name,pass:!!p});if(!p)findings.push(name);},eq=H.equal;
 const a=x.api.data,r=x.rank_api.data,f=x.forward_api.data,c=x.contracts.data,cl=x.closure.data;
 for(const k of ["source","driver","api","contracts","closure","rank_api","forward_api","rank_peer","forward_peer","rank_closure","forward_closure","forward_contracts","map","append","actual31_adoption","lineage_readiness"])ck(k+" complete identity",eq(H.textPin(x[k].raw),x[k].pin));
 ck("source whole API",a.whole_source_utf8===x.source.raw);
 ck("driver whole API",a.complete_public_type_driver.text===x.driver.raw);
 ck("own source binding",eq(a.subject.source,x.source.pin));
 ck("own driver binding",eq(a.subject.driver,x.driver.pin));
 ck("one declaration/type/audit",a.own_declarations.length===1&&a.public_types.length===1&&a.ordered_audits.length===1);
 const d=a.own_declarations[0],t=a.public_types[0],headEnd=d.source_start_utf16+d.full_header.length;
 ck("whole declaration extent",x.source.raw.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 ck("whole header extent",x.source.raw.slice(d.source_start_utf16,headEnd)===d.full_header);
 ck("declaration hash",eq(H.textPin(d.full_declaration),d.declaration_identity));
 ck("header hash",eq(H.textPin(d.full_header),d.header_identity));
 ck("full type identical",d.full_header===t.complete_source_header&&d.full_type===t.complete_source_type);
 ck("complete example extent",x.driver.raw.slice(t.driver_example_start_utf16,t.driver_example_end_utf16)===t.complete_imported_example);
 ck("example hash",eq(H.textPin(t.complete_imported_example),t.imported_example_identity));
 ck("complete expected type",t.complete_imported_example.slice(0,t.complete_imported_example.indexOf(" := by"))===d.full_header.replace("theorem "+d.name,"example"));
 ck("driver explicit original application",t.complete_imported_example.endsWith("exact "+d.qualified_name+" "+d.explicit_arguments.join(" ")));
 const aud=s=>[...s.matchAll(/^#print axioms (\S+)\s*$/gm)].map(m=>m[1]);
 ck("exact source ordered audit",eq(aud(x.source.raw),a.ordered_audits));
 ck("exact driver ordered audit",eq(aud(x.driver.raw),a.ordered_audits));
 ck("all opens/options retained",x.source.raw.slice(x.source.raw.indexOf("\nopen ")+1,x.source.raw.indexOf("\ntheorem ")).trim()===x.driver.raw.slice(x.driver.raw.indexOf("\nopen ")+1,x.driver.raw.indexOf("\nexample")).trim());
 ck("Rank whole source in closed-peer API",eq(H.textPin(r.whole_source_utf8),r.subject.source));
 ck("Forward whole source in closed-peer API",eq(H.textPin(f.whole_source_utf8),f.subject.source));
 ck("Rank parent review exact",eq(x.rank_peer.data.subject,r.subject)&&eq(x.rank_peer.data.API,x.rank_api.pin)&&x.rank_peer.data.findings===0);
 ck("Forward parent review exact",eq(x.forward_peer.data.subject,f.subject)&&eq(x.forward_peer.data.api,x.forward_api.pin)&&x.forward_peer.data.findings.length===0);
 const rd=r.own_declarations.find(z=>z.name==="original_contact_candidate_rank_bounds"),fd=f.own_declarations.find(z=>z.name==="contact_candidate_forward_witnesses"),norm=s=>s.replace(/\s+/g,"");
 const rankSuffix=rd.full_header.slice(rd.full_header.indexOf("      ∀ H T Q K : Nat"));
 const jointStart=fd.full_header.indexOf("(hJoint : ")+10,jointEnd=fd.full_header.indexOf(") :\n    ∀ H T Q S K : Nat");
 ck("Rank joint exactly Forward input",norm(rankSuffix)===norm(fd.full_header.slice(jointStart,jointEnd)));
 const expectedHead=rd.full_header.slice(0,rd.full_header.indexOf("      ∀ H T Q K : Nat")).replace(rd.name,d.name)+fd.full_header.slice(fd.full_header.indexOf("    ∀ H T Q S K : Nat"));
 ck("whole theorem exact joint specialization",norm(expectedHead)===norm(d.full_header));
 const body=d.full_declaration.slice(d.full_header.length);
 ck("one rank selection",body.split("original_contact_candidate_rank_bounds").length===2);
 ck("one forward application",body.split("contact_candidate_forward_witnesses").length===2);
 ck("same profile/joint passed",body.trimEnd().endsWith("c p i0 g r i v profile hJoint"));
 ck("all original assumptions supplied",body.includes("original_contact_candidate_rank_bounds q L B threshold ha hLow\n      c hc p hp hReturn i0 hNegative"));
 ck("rank clauses passed with same existential",body.includes("hNewPositive,hRankLoss,?_⟩"));
 ck("25 complete contracts",c.contracts.length===25);
 const fc=x.forward_contracts.data.contracts;
 for(let i=0;i<22;i++)ck(c.contracts[i].qualified_name+" inherited contract literal",eq(c.contracts[i],fc[i]));
 for(const z of c.contracts.slice(22)){
  const owner=z.module===r.subject.module?r:f,own=owner.own_declarations.find(y=>y.qualified_name===z.qualified_name);
  ck(z.qualified_name+" exact header",z.full_header===own.full_header);
  ck(z.qualified_name+" exact definition",z.full_declaration===own.full_declaration);
  ck(z.qualified_name+" source pin",eq(z.source,owner.subject.source));
  ck(z.qualified_name+" whole source extent",owner.whole_source_utf8.slice(z.source_start_utf16,z.source_end_utf16)===z.full_declaration);
  ck(z.qualified_name+" header hash",eq(H.textPin(z.full_header),z.header_identity));
  ck(z.qualified_name+" declaration hash",eq(H.textPin(z.full_declaration),z.declaration_identity));
 }
 const rc=x.rank_closure.data,fc2=x.forward_closure.data,union=[...new Set([...rc.modules,...fc2.modules].map(m=>m.module)),a.subject.module];
 ck("exact66 union",union.length===66&&cl.modules.length===66&&eq([...union].sort(),cl.modules.map(m=>m.module).sort()));
 ck("topological names exact",eq(cl.topological_order,cl.modules.map(m=>m.module)));
 const by=new Map(cl.modules.map(m=>[m.module,m]));
 for(const m of cl.modules){
  const old=fc2.modules.find(q=>q.module===m.module)||rc.modules.find(q=>q.module===m.module);
  if(old){ck(m.module+" exact source",eq(old.source,m.source));ck(m.module+" imports literal",eq(old.imports,m.imports));if(m.object)ck(m.module+" artifact authority literal",eq(old,m));}
  else ck(m.module+" own source-only",m.module===a.subject.module&&eq(m.source,a.subject.source)&&m.object===null);
  ck(m.module+" all imports earlier",m.imports.every(n=>!by.has(n)||cl.topological_order.indexOf(n)<cl.topological_order.indexOf(m.module)));
 }
 ck("historical49 artifacts",cl.modules.filter(m=>m.object).length===49&&cl.counts.artifact_available_rows===49);
 ck("historical16 pending parents",cl.modules.filter(m=>!m.object&&m.module!==a.subject.module).length===16);
 ck("own imports exact",eq(by.get(a.subject.module).imports,[r.subject.module,f.subject.module]));
 const ad=x.actual31_adoption.data,lr=x.lineage_readiness.data,g=ad.source_and_type_admissions[0];
 ck("actual31 exactly one admitted",ad.source_and_type_admissions.length===1&&g.module==="P196.CarrySwitchOriginalProfileGrowth");
 ck("actual31 exactly one rejected",ad.rejected_sources.length===1&&ad.rejected_sources[0].module==="P196.CarrySwitchStockLineage");
 ck("actual31 twelve uninvoked",ad.uninvoked.length===12);
 ck("actual31 authoritative50",ad.provider_count_after_admission===50&&ad.findings.length===0&&ad.comparisons===1658);
 ck("Growth old source now admitted",eq(g.source,by.get(g.module).source));
 ck("old Lineage rejection exact",eq(ad.rejected_sources[0].source,by.get("P196.CarrySwitchStockLineage").source));
 ck("fresh Lineage qualification exact",eq(lr.original_adoption,x.actual31_adoption.pin)&&lr.current_available_pool.objects===50&&lr.current_native_credit===0&&lr.source.git_blob==="b3544bca6184978da2c6a02272ce8b56fe9feb73");
 ck("fresh Lineage local imports only44",lr.exact_subject_cone.qualified_providers===44&&lr.findings.length===0&&lr.comparisons===20);
 const payloads={};
 for(const k of ["source","driver","api","contracts","closure","map"])payloads[x[k].pin.git_blob]=x[k];
 for(const m of [...x.map.data.files,...x.append.data.files]){
  ck(m.path+" complete saved bytes",!!payloads[m.pin.git_blob]&&eq(payloads[m.pin.git_blob].pin,m.pin));
 }
 ck("five author payloads",x.map.data.files.length===5);
 ck("append binds exact base map",eq(x.append.data.base_map,x.map.pin));
 ck("no source bypass tokens",!/(^|\W)(sorry|admit|native_decide|axiom|unsafe)(\W|$)/m.test(x.source.raw));
 ck("no native admission claim",a.current_authority.outside_Guard31===true&&a.limits.includes("This is uncompiled source; no native theorem or P196 conclusion is claimed."));
 ck("current Lineage peer source",eq(x.lineage_current_peer.data.subject.source,lr.source));
 ck("current Lineage peer driver",eq(x.lineage_current_peer.data.subject.driver,lr.driver));
 ck("current Lineage peer API",x.lineage_current_peer.data.API.git_blob==="239c5e9e73dd84e66cbb5137fce6fa0f7d11b162");
 ck("current Lineage peer closed pending native",x.lineage_current_peer.data.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING");
 ck("current Lineage peer no open findings",x.lineage_current_peer.data.open_findings.length===0);
 return {schema:"P196_CONTACT_DESCENT_DISTINCT_PEER_CHECKS_V1",comparisons:checks.length,findings,checks,execution:{static_javascript_only:true,source:0,driver:0,provider:0,native:0,original_endpoint:0,archives:0,refs:0}};
}