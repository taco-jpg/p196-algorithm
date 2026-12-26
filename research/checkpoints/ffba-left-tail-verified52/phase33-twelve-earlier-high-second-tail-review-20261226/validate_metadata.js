return function validate(docs,core,privateSource,actual,H) {
 const checks=[];const ck=(n,b)=>{checks.push({name:n,pass:!!b});if(!b)throw Error(n);};
 const m=JSON.parse(docs["manifest.json"]),deps=JSON.parse(docs["accepted_dependency_bindings.json"]),api=JSON.parse(docs["api_contracts.json"]);
 const src=docs["RootEightPhaseThirtyThreeTwelveEarlierHighSecond.lean"],si=H.inspectLeanSource(src),all=Object.values(docs).join("\n");
 ck("exact source pin",H.sha256(src)==="b06aa316ce56cb4aeb7ed49b7d5ecf53901747c88f2c47ebf78a8a84f4a931dc");
 ck("source bytes",H.utf8(src).length===13221);ck("three audits",si.audits.length===3);
 ck("eight declarations",Object.keys(si.declarations).length===8);
 ck("direct imports",JSON.stringify(si.imports)===JSON.stringify(deps.direct_imports));
 ck("15 exact current added files",actual.files.length===15&&actual.files.every(r=>r.status==="added"));
 for(const r of m.files) {
   const t=docs[r.path];ck("SHA "+r.path,H.sha256(t)===r.sha256);
   ck("bytes "+r.path,H.utf8(t).length===r.bytes);
   ck("Git "+r.path,H.gitBlobOfText(t,H.utf8)===r.git_blob);
   ck("actual current path "+r.path,actual.files.some(f=>f.filename.endsWith("/"+r.path)&&f.sha===r.git_blob));
 }
 ck("current manifest Git",actual.files.some(f=>f.filename.endsWith("/manifest.json")&&f.sha===H.gitBlobOfText(docs["manifest.json"],H.utf8)));
 for(const a of Object.values(api))ck("exact supplier contract "+a.slice(0,60),all.includes(a));
 const headers=JSON.parse(docs["complete_headers.json"]);
 for(const r of headers.headers)ck("complete subject header "+r.name,si.declarations["UniformCapLeftTailDynamics.PhaseThirtyThreeTwelveEarlierHighSecond."+r.name]?.header.trim().replace(/\s*:=\s*$/,"")===r.header);
 const registry=JSON.parse(docs["registry.json"]).modules[0];
 for(const name of registry.endpoints)ck("registered complete endpoint "+name,!!si.declarations[name]);
 ck("registry audit equality",JSON.stringify(registry.endpoints)===JSON.stringify(si.audits));
 ck("exact accepted572 core",core.core_sha256===deps.core.sha256&&core.bytes===deps.core.bytes&&core.accepted_count===572);
 ck("exact source-independent assessment",H.sha256(core.report)===deps.root_report.sha256&&JSON.parse(core.report).status==="PASS_ORIGINAL_EVIDENCE_ONLY");
 for(const d of deps.support_sources) {
   const c=core.rows.find(x=>x.module===d.module);ck("accepted tuple "+d.module,!!c&&c.source_sha256===d.source_sha256&&c.object_sha256===d.object_sha256&&JSON.stringify(c.imports)===JSON.stringify(d.imports));
   ck("accepted source imports "+d.module,JSON.stringify(H.inspectLeanSource(docs[d.path]).imports)===JSON.stringify(d.imports));
 }
 const privatePair=core.rows.find(x=>x.module.endsWith(".RootEightPhaseFifteenTwelveOneSecond"));
 ck("private reverse target accepted",H.sha256(privateSource)===privatePair.source_sha256);
 ck("private reverse import identity",JSON.stringify(H.inspectLeanSource(privateSource).imports)===JSON.stringify(privatePair.imports));
 ck("private digit-preimage target module",src.includes("`P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic"));
 ck("private digit-preimage target name",src.includes("`UniformCapLeftTailDynamics.RootEightBackwardArithmetic.digit_preimage_pair"));
 ck("phase12 terminal2 retained",src.includes("(hrow12 : Q 12=P++[2])"));
 ck("phase32 terminal16 retained",src.includes("phase32AfterSecond M w (exitCarry (w::M).reverse 0)=K++[16]"));
 ck("same whole-word identity",src.includes("hRmap.symm.trans hR"));
 ck("original preimage retained",src.includes("refine ⟨h27,h31,hpre,s,hs,hhead,hr,hwords,?_⟩"));
 ck("no source sorry",!/\bsorry\b/.test(src));
 return {schema:"p196-independent-data-api-checks/v1",status:"PASS",execution_context:"CLOUD_V8_TEXT_DATA_ONLY",checks:checks.length,results:checks,compiler_calls:0,checker_calls:0,object_reads:0,proof_replays:0};
};