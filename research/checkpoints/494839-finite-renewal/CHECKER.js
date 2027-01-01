function checkFiniteRenewal(H,d){
const checks=[], ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
ck("source identity",eq(H.textPin(d.source),d.sourcePin));ck("driver identity",eq(H.textPin(d.driver),d.driverPin));
ck("two declarations",JSON.stringify([...d.source.matchAll(/^(?:private )?theorem (\w+)/gm)].map(m=>m[1]))===JSON.stringify(d.declarations.map(r=>r.name))&&d.declarations.length===2);
ck("one public type",d.types.length===1&&d.declarations.filter(r=>r.visibility==="public").length===1);
for(const r of d.declarations){ck(r.name+" declaration",d.source.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck(r.name+" header",d.source.slice(r.source_header_start_utf16,r.source_header_end_utf16)===r.full_header);ck(r.name+" whole hash",eq(H.textPin(r.full_declaration),r.declaration_identity));ck(r.name+" header hash",eq(H.textPin(r.full_header),r.header_identity));}
const t=d.types[0],p=d.declarations[1],args=p.full_header.replace(/^theorem\s+\S+\s*/,"");
ck("source type owner",eq(t.source,d.sourcePin));ck("driver type owner",eq(t.driver,d.driverPin));ck("type header",t.full_header===p.full_header);
ck("complete example",d.driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example);
ck("full expected type",t.full_imported_example.startsWith("example "+args+" :="));
ck("all arguments",t.full_imported_example.endsWith("@"+t.qualified_name+" "+t.explicit_arguments.join(" ")));
ck("example hash",eq(H.textPin(t.full_imported_example),t.example_identity));ck("type hash",eq(H.textPin(t.full_type),t.type_identity));
ck("source audit",eq([...d.source.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]),[t.name]));
ck("driver audit",eq([...d.driver.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]),[t.qualified_name]));
ck("one exact source import",eq([...d.source.matchAll(/^import (\S+)/gm)].map(m=>m[1]),["P196.CarrySwitchOriginalPhysicalPeriodicity"]));
ck("driver imports own",eq([...d.driver.matchAll(/^import (\S+)/gm)].map(m=>m[1]),[t.module]));
for(const [k,s]of [["source",d.source],["driver",d.driver]])ck(k+" code tokens",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(s.replace(/\/-[\s\S]*?-\//g," ").replace(/--[^\n]*/g," ")));
const seen=new Set();let bytes=0;
for(const r of d.closure.modules){
ck(r.module+" order",r.imports.filter(m=>m.startsWith("P196.")).every(m=>seen.has(m)));seen.add(r.module);
if(r.module===t.module){ck("only own pending",r.object===null&&r.status==="SOURCE_ONLY_UNCOMPILED_NEW_CANDIDATE");continue;}
const q=d.providers.providers[r.qualification.path[1]];
ck(r.module+" module",r.module===q.module);ck(r.module+" source",eq(r.source,q.source));ck(r.module+" object",eq(r.object,q.object));ck(r.module+" imports",eq(r.imports,q.imports));ck(r.module+" scope",q.original_qualification_scope_unchanged===true&&q.new_full_public_type_credit===0);bytes+=r.object.bytes;
}
ck("45 module closure",seen.size===45&&d.closure.modules.length===45);ck("44 qualified priors",d.closure.modules.filter(r=>r.object).length===44);ck("32709648 object bytes",bytes===32709648&&bytes===d.closure.counts.prior_object_bytes);ck("dependency-first order",eq([...seen],d.closure.topological_order));
for(const c of d.contracts){
const s=d.supplierText[c.source.git_blob];ck(c.qualified_name+" owner",typeof s==="string"&&eq(H.textPin(s),c.source));ck(c.qualified_name+" declaration",s.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);ck(c.qualified_name+" header",s.slice(c.source_header_start_utf16,c.source_header_end_utf16)===c.full_header);ck(c.qualified_name+" declaration hash",eq(H.textPin(c.full_declaration),c.declaration_identity));ck(c.qualified_name+" header hash",eq(H.textPin(c.full_header),c.header_identity));
}
ck("20 exact contracts",d.contracts.length===20);
for(const name of ["exact_maximal_profile_catalogue controls","Agent104.DFASafety.FinitePrefixCertificate.fin_injective_le","extend_to_maximal_profile","extends_reverse_of_rank_le"])ck("reuses "+name,d.source.includes(name));
ck("finite controls explicit",args.includes("(hControls :"));ck("stable rank explicit",args.includes("(hStable :"));
ck("full Candidate periodicity",args.includes("iterate profileSuccessor (a+p+j) d =\n        iterate profileSuccessor (a+j) d"));
ck("strict maximal extension",args.includes("MaximalProfile")&&args.includes("¬ Extends u")&&args.includes("infiniteRank d.1.1.length d.2 <"));
for(const f of d.addition.files){ck(f.role+" addition",f.before_utf8===""&&eq(H.textPin(""),f.before)&&eq(H.textPin(f.after_utf8),f.after));ck(f.role+" exact bytes",f.after_utf8===(f.role==="source"?d.source:d.driver));}
return {schema:"P196_FINITE_RENEWAL_STATIC_CHECKS_V1",status:"STATIC_ONLY_NATIVE_PENDING",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks};
}
