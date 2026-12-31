function checkGrowingFamily(I,H){
 const out=[];function ck(topic,label,ok){out.push({topic,label,pass:!!ok});}
 const src=I.build.unit.source_text, b=I.build;
 ck("source","identity",H.equal(H.textPin(src),b.unit.source));
 ck("counts","18 declarations",b.own.length===18);
 ck("counts","10 public declarations",I.publics.length===10);
 ck("counts","8 private declarations",b.own.filter(d=>d.modifier==="private").length===8);
 ck("counts","8 audits",b.audits.length===8);
 ck("counts","34 defining contracts",b.contracts.length===34);
 ck("counts","11 accepted external providers",b.providers.length===11);
 ck("counts","12 source nodes",b.graph.nodes.length===12);
 ck("counts","14 project edges and 1 SDK edge",b.graph.project_edge_count===14&&b.graph.SDK_edge_count===1);
 for(const d of b.own){
  ck("own",d.name+" extent",src.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck("own",d.name+" header",d.full_declaration.startsWith(d.full_header));
  ck("own",d.name+" body identity",H.equal(H.textPin(d.full_declaration),d.declaration_identity));
  ck("own",d.name+" header identity",H.equal(H.textPin(d.full_header),d.header_identity));
 }
 const providerMap=new Map(b.providers.map(p=>[p.module,p]));
 for(const p of b.providers){
  ck("provider",p.module+" source identity",H.equal(H.textPin(p.source_text),p.source));
  ck("provider",p.module+" imports",H.equal((p.source_text.match(/^import .*$/gm)||[]).map(x=>x.slice(7)),p.imports));
  ck("provider",p.module+" accepted object binding",!!p.object&&/^[0-9a-f]{40}$/.test(p.object.git_blob)&&p.object.bytes>0&&/^[0-9a-f]{64}$/.test(p.object.sha256)&&p.status.startsWith("ACTUAL_PASS"));
 }
 for(const d of b.contracts){
  const p=providerMap.get(d.module);
  ck("contract",d.qualified_name+" source binding",H.equal(d.source,p.source));
  ck("contract",d.qualified_name+" object binding",H.equal(d.provider_object,p.object));
  ck("contract",d.qualified_name+" full extent",p.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck("contract",d.qualified_name+" header identity",H.equal(H.textPin(d.full_header),d.header_identity));
 }
 const nodeMap=new Map(b.graph.nodes.map(n=>[n.module,n]));
 for(const e of b.graph.edges){
  ck("graph",e.from+" -> "+e.to+" import",nodeMap.get(e.from).imports.includes(e.to));
  ck("graph",e.from+" -> "+e.to+" closure",e.kind==="PROJECT"?nodeMap.has(e.to):e.to==="Std");
 }
 ck("graph","unique nodes",nodeMap.size===12);
 ck("graph","unique ordered edges",new Set(b.graph.edges.map(e=>e.from+"\n"+e.to)).size===b.graph.edges.length);
 for(const a of b.audits){
  ck("audit",a.declared_name+" public theorem",b.own.some(d=>d.name===a.declared_name&&d.modifier==="public"&&d.kind==="theorem"));
  ck("audit",a.declared_name+" exact command",src.includes("\n"+a.command+"\n"));
  ck("audit",a.declared_name+" exact printed label",a.expected_output===b.unit.module+"."+a.declared_name);
 }
 ck("source-boundary","no external private aliases",!src.includes("_private."));
 ck("source-boundary","no admission keywords",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(src.replace(/^#print axioms.*$/gm,"")));
 ck("source-boundary","no W20 import",(src.match(/^import .*$/gm)||[]).every(x=>!x.includes("W20")));
 ck("source-boundary","three definitional high bound slots",src.split("refine ⟨by omega, ?_, Nat.zero_le 1, ?_, ?_⟩").length-1===3);
 ck("source-boundary","no free-state decide slot",!src.includes("refine ⟨by omega, ?_, by decide, ?_, ?_⟩"));
 ck("source-boundary","closed overflow decision preserved",src.includes("pairPath_semantics 1 (by decide)"));
 ck("source-boundary","actual positive-width projection",src.includes("have hpos := ha.1"));
 ck("source-boundary","actual same-source final carry",src.includes("carry (columns (sourceWord a h k)) (width (sourceWord a h k)) = 1"));
 for(const s of I.inverse.subjects)ck("history",s.role+" identity",H.equal(H.textPin(s.source_text),s.source));
 for(const r of I.inverse.revisions){
  const from=I.inverse.subjects.find(s=>s.source.git_blob===r.from.git_blob).source_text;
  const to=I.inverse.subjects.find(s=>s.source.git_blob===r.to.git_blob).source_text;
  let f=from;for(const op of r.forward){ck("inverse",r.from.git_blob+" exact before",f.slice(op.offset_utf16,op.offset_utf16+op.before.length)===op.before);f=f.slice(0,op.offset_utf16)+op.after+f.slice(op.offset_utf16+op.before.length);}
  let v=to;for(const op of r.reverse){ck("inverse",r.to.git_blob+" exact reverse before",v.slice(op.offset_utf16,op.offset_utf16+op.before.length)===op.before);v=v.slice(0,op.offset_utf16)+op.after+v.slice(op.offset_utf16+op.before.length);}
  ck("inverse",r.from.git_blob+" whole forward",f===to);
  ck("inverse",r.to.git_blob+" whole reverse",v===from);
 }
 ck("inverse","new-file content",I.inverse.new_file_addition.forward.content===src);
 ck("inverse","new-file inverse identity",H.equal(I.inverse.new_file_addition.inverse.remove_exact_source,b.unit.source));
 for(const d of I.publics){
  ck("driver",d.name+" exact explicit type",I.driver.includes("example : "+d.explicit_type+" := @"+d.qualified_name));
  ck("driver",d.name+" unique use",I.driver.split(":= @"+d.qualified_name+"\n").length-1===1);
 }
 ck("driver","ten type examples",(I.driver.match(/^example : /gm)||[]).length===10);
 ck("driver","noncomputable scope",I.driver.includes("\nnoncomputable section\n"));
 ck("driver","ordered audit labels",H.equal((I.driver.match(/^#print axioms .*$/gm)||[]),b.audits.map(a=>"#print axioms "+a.expected_output)));
 ck("driver","source identity separate",H.equal(H.textPin(I.driver),I.driver_pin));
 const old=I.projection_before_decls;
 for(const d of b.own){
  const p=old.find(x=>x.name===d.name);
  ck("projection-correction",d.name+" unchanged header",p.full_header===d.full_header);
  if(!["head_edge","first_low_edge","steady_edge"].includes(d.name))ck("projection-correction",d.name+" unchanged body",p.full_declaration===d.full_declaration);
 }
 return {schema:"P196_GROWING_COLLAR_FAMILY_AUTHOR_STATIC_CHECKS_V1",method:"Exact text, pin, public-contract, original acceptance binding, import closure and inverse comparisons only",source:b.unit.source,comparisons:out.length,findings:out.filter(x=>!x.pass),checks:out,source_or_certificate_execution:false};
}
