function validateB12Packet(files,core,sha256,utf8,adoptedReviewText) {
 const checks=[],at=n=>files.find(f=>f.path===n);
 function check(name,value){checks.push({name,passed:!!value});if(!value)throw new Error(name);}
 check("15 unique exact paths",files.length===15&&new Set(files.map(f=>f.path)).size===15);
 for(const f of files){check(f.path+" bytes",utf8(f.text).length===f.bytes&&f.bytes===f.tree_size);check(f.path+" hash",sha256(f.text)===f.sha256);}
 const m=JSON.parse(at("manifest.json").text),d=JSON.parse(at("dependency_bindings.json").text),registry=JSON.parse(at("registry.json").text),reg=registry.PhaseNineB12Source,eps=JSON.parse(at("endpoint_statements.json").text);
 check("source-only2/2",m.module_count===2&&m.endpoint_count===2&&m.outside_completion30===true&&m.status==="SOURCE_ONLY_INDEPENDENT_REVIEW_AND_PROOF_GATES_PENDING");
 check("accepted439 exact context",m.accepted_count===439&&m.accepted_core_sha256==="dbc7ac56a96907f0a969587a44878f1ac414e6096897f9b826981d3cfc6ce1d7"&&d.accepted_core_sha256===m.accepted_core_sha256);
 const accepted=new Map(core.pairs.map(p=>[p.module,p])),support=d.accepted_direct_support,p=accepted.get(support.module);
 check("accepted NeutralRunInverse exact tuple",p.source_sha256===support.source_sha256&&p.object_sha256===support.object_sha256&&JSON.stringify(p.imports)===JSON.stringify(support.imports));
 check("exact adopted full review",at("adopted_reviews/phase8_nine_env_review.json").text===adoptedReviewText&&at("adopted_reviews/phase8_nine_env_review.json").sha256===d.adopted_independent_review.sha256);
 check("exact namespaced registry group",Object.keys(registry).length===1&&Object.keys(registry)[0]==="PhaseNineB12Source");
 check("registry module order",JSON.stringify(reg.modules)===JSON.stringify(m.modules.map(x=>x.module)));
 const all=[];
 for(const mod of m.modules){
  const f=at(mod.path),im=[...f.text.matchAll(/^import\s+(\S+)$/gm)].map(x=>x[1]);
  check(mod.module+" pins",f.sha256===mod.source_sha256&&f.bytes===mod.source_utf8_bytes);
  check(mod.module+" imports",JSON.stringify(im)===JSON.stringify(mod.imports));
  check(mod.module+" pending",!accepted.has(mod.module));
  check(mod.module+" options",f.text.includes("set_option autoImplicit false")&&f.text.includes("set_option Elab.async false"));
  check(mod.module+" no forbidden shortcut",!/\b(sorry|admit|native_decide|unsafe)\b/.test(f.text)&&!/^axiom\s|#eval|run_tac/m.test(f.text));
  for(const name of mod.endpoints){
   const short=name.split(".").at(-1),start=f.text.indexOf("theorem "+short+"\n"),end=f.text.indexOf(" := by",start),header=f.text.slice(start,end),decl=eps.find(e=>e.endpoint===name);
   check(name+" exact endpoint header",start>=0&&end>start&&decl&&header===decl.statement&&decl.source_sha256===f.sha256&&decl.module===mod.module);
   check(name+" exact print",f.text.includes("#print axioms "+short+"\n"));
   all.push(name);
  }
 }
 check("registry two endpoints",JSON.stringify(reg.endpoints)===JSON.stringify(all));
 for(const f of d.support_files){check("support snapshot "+f.path,at(f.path).sha256===f.sha256&&at(f.path).bytes===f.utf8_bytes);}
 check("Accounting namespace present",at(m.modules[1].path).text.includes("N76UniformCapAccounting"));
 check("raw actual residual identity",at(m.modules[0].path).text.includes("K=N152CarrySeparation.NeutralRunInverse.aligned D ((b+1)/10) 1"));
 check("physical original D identity",at(m.modules[1].path).text.includes("D=(Q 9).tail.tail"));
 check("physical full residual retains terminals",at(m.modules[1].path).text.includes("PhaseNineThreeSourceFronts (Q 9) (A++[z,14]) D r s"));
 check("three advertised correlated rows",JSON.stringify(m.source_fronts.map(x=>[x.r,x.s,x.Q9_first,x.Q9_second,x.D_forward_inlet,x.D_forward_outlet,x.D_reverse_inlet,x.D_reverse_outlet]))===JSON.stringify([[3,8,11,3,0,1,1,1],[3,17,11,8,0,1,1,0],[12,8,15,13,1,1,1,1]]));
 return {schema:"p196-phase9-b12-independent-data-review/v1",status:"PASS_CLOUD_SOURCE_BINDINGS_AND_API_SHAPES",check_count:checks.length,checks,compiler_calls:0,checker_calls:0,numeric_queries:0,intake_calls:0,object_reads:0,native_calls:0};
}
