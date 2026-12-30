function amend(I){
 const {U,H}=new Function(I.support_code+"return {U,H};")();
 const checks=[];const ck=(id,p,e)=>{checks.push({id,pass:!!p,evidence:e});if(!p)throw Error(id);};
 const O=I.old,M=JSON.parse(O.metadata),BI=JSON.parse(O.buildInput);
 const before='e.qualified_name+" "+e.arguments.map(a=>a.name).join(" ")+"\\n").join("\\n");';
 const after='e.qualified_name+" "+e.arguments.map(a=>a.name).join(" ")+"\\n").join("\\n")+'+
   '"\\n"+endpoints.map(e=>"#print axioms "+e.qualified_name).join("\\n")+"\\n";';
 ck("one builder replacement",O.builder.split(before).length===2,before);
 const builder=O.builder.replace(before,after);
 ck("whole builder inverse",builder.replace(after,before)===O.builder,U.pin(O.builder));
 const out=new Function(builder+"return build;")()(BI);
 const suffix="\n"+M.endpoints.map(e=>"#print axioms "+e.qualified_name).join("\n")+"\n";
 ck("source byte identical",out.source===O.source,U.pin(out.source));
 ck("complete old audit prefix",out.audit===O.audit+suffix,{old:U.pin(O.audit),suffix});
 ck("audit inverse",out.audit.slice(0,-suffix.length)===O.audit,U.pin(out.audit));
 ck("original imported queries absent",(O.audit.match(/^#print axioms /gm)||[]).length===0);
 const queries=[...out.audit.matchAll(/^#print axioms ([^\n]+)$/gm)].map(x=>x[1]);
 ck("three exact qualified public queries",JSON.stringify(queries)===JSON.stringify(M.endpoints.map(e=>e.qualified_name)),queries);
 const NM=JSON.parse(out.metadata),expected=JSON.parse(O.metadata);expected.audit=U.pin(out.audit);
 ck("metadata only audit pin",JSON.stringify(NM)===JSON.stringify(expected));
 ck("metadata inverse",JSON.stringify({...NM,audit:M.audit})===JSON.stringify(M));
 ck("public arities unchanged",JSON.stringify(M.endpoints.map(e=>e.arity))==="[4,29,46]");
 ck("full explicit arguments",M.explicit_arguments===79);
 ck("source queries retained",(out.source.match(/^#print axioms /gm)||[]).length===3);
 ck("all old applied examples retained",(out.audit.match(/^example/gm)||[]).length===3);
 for(const e of M.endpoints){
  const sig=H.signature(out.source,e.name),args=H.binders(sig.header,e.name);
  ck("public header "+e.name,sig.header===e.header);
  ck("public result "+e.name,sig.result===e.result);
  ck("public binder list "+e.name,JSON.stringify(args)===JSON.stringify(e.arguments));
  const application="exact "+e.qualified_name+" "+args.map(x=>x.name).join(" ");
  ck("complete applied audit "+e.name,out.audit.includes(application+"\n"),application);
  ck("one imported query "+e.name,out.audit.split("#print axioms "+e.qualified_name+"\n").length===2);
 }
 ck("status source only",NM.status==="SOURCE_ONLY_UNCOMPILED");
 ck("no old mathematical replay",I.prior_author.replay===false);
 const delta={schema:"p196-d12-audit-only-amendment-v1",status:"SOURCE_ONLY_UNCOMPILED",
  source:U.pin(out.source),old_audit:U.pin(O.audit),new_audit:U.pin(out.audit),
  old_metadata:U.pin(O.metadata),new_metadata:U.pin(out.metadata),
  old_builder:U.pin(O.builder),new_builder:U.pin(builder),builder_replacement:{before,after},
  appended_audit_suffix:suffix,public_statements_unchanged:true,source_unchanged:true,
  history_reproduction:U.pin(O.reproduction),root36_later_peer:I.root36_later_peer,
  old_math_replayed:false,native_calls:0};
 const findings=[
  "All three imported examples remain literal and apply every explicit argument.",
  "The imported audit now includes exactly the three fully qualified public axiom queries.",
  "The Lean source and all full4/29/46 statements remain byte-identical.",
  "The builder has one exact replacement and metadata changes only its audit pin.",
  "The original audit, builder, metadata and author reproduction remain immutable history.",
  "The original 210/16 mathematical/source evidence is reused without replay.",
  "This amendment is source-only; no compiler or native failure/success is asserted."
 ];
 return{outputs:{source:out.source,audit:out.audit,metadata:out.metadata,builder,delta:JSON.stringify(delta,null,2)+"\n"},
  report:{schema:"p196-d12-audit-amendment-report-v1",status:"PASS_SOURCE_ONLY",checks,check_count:checks.length,
   findings,finding_count:findings.length,scope:"Imported axiom-query completion only",source:U.pin(out.source),audit:U.pin(out.audit),native_calls:0,old_math_replayed:false}};
}