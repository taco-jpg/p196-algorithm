function checkGrowingTwoStep(I,H){
 const C=[];function ck(t,n,p){C.push({topic:t,label:n,pass:!!p});}
 const b=I.build,s=b.unit.source_text;
 ck("source","exact identity",H.equal(H.textPin(s),b.unit.source));
 ck("source","stable parent identity",b.parent.source.git_blob==="3f2fef2234e46e6b420927788ae1cdfc865aeee2"&&H.equal(H.textPin(b.parent.source_text),b.parent.source));
 for(const [n,a,z]of [["declarations",b.own.length,15],["public types",b.publics.length,8],["audits",b.audits.length,7],["accepted contracts",b.contracts.length,37],["parent contracts",b.retained_parent_contracts.length,10],["accepted providers",b.providers.length,11],["graph nodes",b.graph.nodes.length,13],["project edges",b.graph.project_edge_count,15],["SDK edges",b.graph.SDK_edge_count,1]])ck("counts",n,a===z);
 for(const d of b.own){
  ck("own",d.name+" exact interval",s.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck("own",d.name+" header",d.full_declaration.startsWith(d.full_header));
  ck("own",d.name+" header hash",H.equal(H.textPin(d.full_header),d.header_identity));
  ck("own",d.name+" complete hash",H.equal(H.textPin(d.full_declaration),d.declaration_identity));
 }
 const ps=new Map(b.providers.map(p=>[p.module,p]));
 for(const p of b.providers){
  ck("provider",p.module+" source pin",H.equal(H.textPin(p.source_text),p.source));
  ck("provider",p.module+" actual accepted object",p.status.startsWith("ACTUAL_PASS")&&p.object.bytes>0&&/^[0-9a-f]{40}$/.test(p.object.git_blob));
 }
 for(const d of b.contracts){
  const p=ps.get(d.module);
  ck("contract",d.qualified_name+" source",H.equal(d.source,p.source));
  ck("contract",d.qualified_name+" exact full declaration",p.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck("contract",d.qualified_name+" accepted object",H.equal(d.provider_object,p.object));
 }
 for(const d of b.retained_parent_contracts){
  ck("parent",d.name+" literal source interval",b.parent.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck("parent",d.name+" exact source binding",H.equal(d.source,b.parent.source));
  ck("parent",d.name+" explicit full type",typeof d.explicit_type==="string"&&d.explicit_type.length>0);
 }
 const nodes=new Map(b.graph.nodes.map(n=>[n.module,n]));
 for(const e of b.graph.edges){
  ck("graph",e.from+" -> "+e.to+" exact import",nodes.get(e.from).imports.includes(e.to));
  ck("graph",e.from+" -> "+e.to+" closure",e.kind==="PROJECT"?nodes.has(e.to):e.to==="Std");
 }
 ck("graph","single pending parent",b.graph.nodes.filter(n=>n.status==="FRESH_UNCOMPILED_OUTSIDE_GUARD7").length===2);
 ck("graph","unique nodes",nodes.size===13);
 for(const a of b.audits){
  ck("audit",a.declared_name+" public theorem",b.own.some(d=>d.name===a.declared_name&&d.kind==="theorem"&&d.modifier==="public"));
  ck("audit",a.declared_name+" exact command",s.includes("\n"+a.command+"\n"));
  ck("audit",a.declared_name+" printed label",a.expected_output===b.unit.module+"."+a.declared_name);
 }
 for(const d of b.publics){
  ck("driver",d.name+" complete explicit type",b.driver.includes("example : "+d.explicit_type+" := @"+d.qualified_name));
  ck("driver",d.name+" once",b.driver.split(":= @"+d.qualified_name+"\n").length-1===1);
 }
 ck("driver","noncomputable scope",b.driver.includes("\nnoncomputable section\n"));
 ck("driver","eight examples",(b.driver.match(/^example : /gm)||[]).length===8);
 ck("driver","seven ordered labels",H.equal(b.driver.match(/^#print axioms .*$/gm)||[],b.audits.map(a=>"#print axioms "+a.expected_output)));
 ck("driver","exact identity",H.equal(H.textPin(b.driver),b.driver_pin));
 ck("inverse","whole new-file insertion",I.inverse.forward.content===s&&I.inverse.prior_file==="ABSENT");
 ck("inverse","whole new-file removal",H.equal(I.inverse.inverse.remove_exact_source,b.unit.source));
 ck("inverse","unchanged parent",H.equal(I.inverse.unchanged_parent.source,b.parent.source));
 ck("scope","only parent import",H.equal(s.match(/^import .*$/gm),["import "+b.parent.module]));
 ck("scope","no external private aliases",!s.includes("_private."));
 ck("scope","no admission or native decision",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(s.replace(/^#print axioms.*$/gm,"")));
 ck("scope","flat terminal retains optional center",s.includes("Terminal atCenter (some (2 * h))"));
 ck("scope","exact flat zero carry is original physical carry",s.includes("carry (columns (collarWord a b (2 * h) n))\n      (width (collarWord a b (2 * h) n)) = 0"));
 ck("scope","same initial double step",s.includes("stepWord (stepWord (sourceWord a h k)) ="));
 ck("scope","all-k source remains unchanged",H.equal(H.textPin(b.parent.source_text),I.inverse.unchanged_parent.source));
 return {schema:"P196_GROWING_COLLAR_TWO_STEP_AUTHOR_CHECKS_V1",source:b.unit.source,comparisons:C.length,findings:C.filter(x=>!x.pass),checks:C,method:"Static exact source/type/provider/graph/inverse comparisons only",source_or_certificate_execution:false};
}
