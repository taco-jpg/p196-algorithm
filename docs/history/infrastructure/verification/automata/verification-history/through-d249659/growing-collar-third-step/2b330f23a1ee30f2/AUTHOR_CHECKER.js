function checkGrowingThird(I,H){
 const C=[];function ck(t,n,p){C.push({topic:t,label:n,pass:!!p});}
 const b=I.build,s=b.unit.source_text;
 ck("identity","source",H.equal(H.textPin(s),b.unit.source));
 for(const [n,x,y]of [["own declarations",b.own.length,21],["public types",b.publics.length,11],["audits",b.audits.length,9],["accepted contracts",b.contracts.length,41],["accepted providers",b.providers.length,11],["pending parents",b.parents.length,2],["source nodes",b.graph.nodes.length,14],["project edges",b.graph.project_edge_count,16],["SDK edges",b.graph.SDK_edge_count,1]])ck("counts",n,x===y);
 for(const d of b.own){
  ck("own",d.name+" exact extent",s.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck("own",d.name+" header prefix",d.full_declaration.startsWith(d.full_header));
  ck("own",d.name+" declaration hash",H.equal(H.textPin(d.full_declaration),d.declaration_identity));
  ck("own",d.name+" header hash",H.equal(H.textPin(d.full_header),d.header_identity));
 }
 const ps=new Map(b.providers.map(p=>[p.module,p]));
 for(const p of b.providers){ck("accepted",p.module+" exact source",H.equal(H.textPin(p.source_text),p.source));ck("accepted",p.module+" qualified original object",p.status.startsWith("ACTUAL_PASS")&&p.object.bytes>0&&/^[0-9a-f]{40}$/.test(p.object.git_blob));}
 for(const d of b.contracts){
  const p=ps.get(d.module);ck("contract",d.qualified_name+" exact extent",p.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);ck("contract",d.qualified_name+" source",H.equal(d.source,p.source));ck("contract",d.qualified_name+" object",H.equal(d.provider_object,p.object));
 }
 for(const p of b.parents){
  ck("parent",p.unit.module+" exact whole source",H.equal(H.textPin(p.unit.source_text),p.unit.source));
  ck("parent",p.unit.module+" Root peer source",H.equal(p.peer.subject,p.unit.source));
  ck("parent",p.unit.module+" Root peer API",H.equal(p.peer.api,p.api));
  ck("parent",p.unit.module+" uncompiled peer boundary",p.peer.status==="STATIC_PEER_CLOSED_SOURCE_UNCOMPILED");
  for(const d of p.public_contracts){ck("parent-contract",d.name+" exact extent",p.unit.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);ck("parent-contract",d.name+" full source binding",H.equal(d.source,p.unit.source));}
 }
 const ns=new Map(b.graph.nodes.map(n=>[n.module,n]));
 for(const e of b.graph.edges){ck("graph",e.from+"->"+e.to+" import",ns.get(e.from).imports.includes(e.to));ck("graph",e.from+"->"+e.to+" closure",e.kind==="PROJECT"?ns.has(e.to):e.to==="Std");}
 ck("graph","unique14 nodes",ns.size===14);
 for(const a of b.audits){ck("audit",a.declared_name+" public theorem",b.own.some(d=>d.name===a.declared_name&&d.modifier==="public"&&d.kind==="theorem"));ck("audit",a.declared_name+" exact command",s.includes("\n"+a.command+"\n"));ck("audit",a.declared_name+" exact qualified label",a.expected_output===b.unit.module+"."+a.declared_name);}
 for(const d of b.publics){ck("driver",d.name+" explicit full type",b.driver.includes("example : "+d.explicit_type+" := @"+d.qualified_name));ck("driver",d.name+" unique example",b.driver.split(":= @"+d.qualified_name+"\n").length-1===1);}
 ck("driver","noncomputable",b.driver.includes("\nnoncomputable section\n"));
 ck("driver","11 examples",(b.driver.match(/^example : /gm)||[]).length===11);
 ck("driver","9 ordered reports",H.equal(b.driver.match(/^#print axioms .*$/gm)||[],b.audits.map(a=>"#print axioms "+a.expected_output)));
 ck("driver","identity",H.equal(H.textPin(b.driver),b.driver_pin));
 for(const p of I.inverse.subjects)ck("history",p.role+" identity",H.equal(H.textPin(p.source_text),p.source));
 for(const r of I.inverse.revisions){
  let f=I.inverse.subjects.find(x=>x.source.git_blob===r.from.git_blob).source_text;
  const target=I.inverse.subjects.find(x=>x.source.git_blob===r.to.git_blob).source_text;
  const original=f;
  for(const o of r.forward){ck("inverse",r.from.git_blob+" before "+o.offset_utf16,f.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);f=f.slice(0,o.offset_utf16)+o.after+f.slice(o.offset_utf16+o.before.length);}
  ck("inverse",r.from.git_blob+" whole forward",f===target);
  let v=target;for(const o of r.reverse){ck("inverse",r.to.git_blob+" after "+o.offset_utf16,v.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);v=v.slice(0,o.offset_utf16)+o.after+v.slice(o.offset_utf16+o.before.length);}
  ck("inverse",r.to.git_blob+" whole reverse",v===original);
 }
 ck("inverse","exact new-file removal",H.equal(I.inverse.new_file_inverse.remove_exact_source,b.unit.source));
 ck("scope","only exact two-step import",H.equal(s.match(/^import .*$/gm),["import P196.OriginalArithmeticGuard.GrowingCollarTwoStep"]));
 ck("scope","no source admission",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(s.replace(/^#print axioms.*$/gm,"")));
 ck("scope","no external private-name dependency",!s.includes("_private."));
 ck("scope","accepted growth theorem used",s.includes("OverflowNormalizationNine.outer_large_overflow"));
 ck("scope","accepted admissibility successor used",s.includes("NormalizationBridge.admissible_next"));
 ck("scope","same original triple step",s.includes("stepWord (stepWord (stepWord (sourceWord a h k)))"));
 ck("scope","literal no-bad statement",s.includes("¬ FiniteBad (afterNearFullWord a b h n)"));
 ck("scope","literal odd-collar non-return",s.includes("afterNearFullWord a b h n ≠ collarWord a' b' c' n'"));

 const E=I.foundation,R=E.raw_receipt,Q=E.qualified_receipt_full,P=ps.get(E.module);
 ck("foundation-evidence","raw receipt identity",H.equal(H.textPin(I.foundation_raw_receipt),E.original_receipt));
 ck("foundation-evidence","qualified receipt identity",H.equal(H.textPin(I.foundation_raw_qualified),E.qualified_receipt));
 ck("foundation-evidence","stdout identity",H.equal(H.textPin(I.foundation_stdout),E.stdout));
 ck("foundation-evidence","raw receipt parsed",H.equal(JSON.parse(I.foundation_raw_receipt),R));
 ck("foundation-evidence","qualified receipt parsed",H.equal(JSON.parse(I.foundation_raw_qualified),Q));
 ck("foundation-evidence","same original receipt",H.equal(Q.original,R));
 ck("foundation-evidence","raw actual PASS",R.status==="PASS"&&R.exit_code===0&&R.adoptable_object===true);
 ck("foundation-evidence","qualified usable PASS",Q.status==="PASS"&&Q.usable_fresh_object===true);
 ck("foundation-evidence","exact provider source",H.equal(P.source,R.source)&&H.equal(E.source,R.source)&&H.equal(Q.source,R.source));
 ck("foundation-evidence","exact original object",H.equal(P.object,R.candidate_object)&&H.equal(E.object,R.candidate_object));
 ck("foundation-evidence","single original dependency compile",R.dependency_cache_compiler_invocations===1&&R.historical_object_reused===false);
 ck("foundation-evidence","exact original run",E.original_run.run_id===52932851288&&E.original_run.job_id===163879659750&&E.original_run.attempt===1);
 ck("foundation-evidence","full defining source extent",P.source_text.slice(E.source_extent.start,E.source_extent.end)===E.full_declaration);
 ck("foundation-evidence","public theorem",E.full_declaration.startsWith("theorem outer_large_overflow"));
 ck("foundation-evidence","defining declaration identity",H.equal(H.textPin(E.full_declaration),E.declaration_identity));
 ck("foundation-evidence","126 whole-module audit rows",R.printed_axioms.length===126);
 ck("foundation-evidence","no sorry axiom in original rows",R.printed_axioms.every(x=>x.axioms.every(a=>["propext","Quot.sound","Classical.choice"].includes(a))));
 ck("foundation-evidence","separate printed audit not claimed",E.direct_declaration_printed_audit===false&&!R.printed_axioms.some(x=>x.declaration===E.declaration));

 return {schema:"P196_GROWING_COLLAR_THIRD_STEP_AUTHOR_CHECKS_V1",source:b.unit.source,comparisons:C.length,findings:C.filter(x=>!x.pass),checks:C,method:"Exact static source/type/provider/parent-peer/graph/inverse comparisons",source_or_certificate_execution:false};
}