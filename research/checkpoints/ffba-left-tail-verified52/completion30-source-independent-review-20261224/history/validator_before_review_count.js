function(I,H){
 const C=[];const check=(name,p)=>{C.push({name,passed:!!p});if(!p)throw new Error(name);};
 const stable=x=>JSON.stringify(x&&typeof x==="object"?Array.isArray(x)?x.map(y=>JSON.parse(stable(y))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(stable(x[k]))])):x),eq=(a,b)=>stable(a)===stable(b);
 const p=I.prefix+"/",F=I.files,get=x=>F[p+x],J=x=>JSON.parse(get(x).content),m=J("manifest.json"),a=J("aggregate_review.json"),r=J("registry.json").Completion30,core=J("accepted439_core.json").pairs;
 const T=new Map(I.tree.tree.filter(x=>x.type==="blob").map(x=>[p+x.path,x])),A=new Map(core.map(x=>[x.module,x])),M=new Map(m.targets.map((x,i)=>[x.module,{...x,i}]));
 const header=(s,n)=>{const z=new RegExp("^theorem\\s+"+n+"\\b","m").exec(s);if(!z)throw new Error("declaration "+n);const tail=s.slice(z.index),d=/:=\s*by\b/.exec(tail);if(!d)throw new Error("proof delimiter "+n);return tail.slice(0,d.index).trim();};
 check("current commit",I.commit.sha==="b8564636841ec2179f752f78686f480c374dacac"&&I.commit.tree.sha==="d76bd8d6369564f19ab4dfa437d20a1a5debfe7e");
 check("sole original freeze parent",I.commit.parents.length===1&&I.commit.parents[0].sha==="3118bbc53f4dea2bf8b5d8bbe714d3bfb73e3512");
 check("current source tree",I.tree.sha==="5aba88c7d56d4100ff57fb3a3ee9037224d30b85"&&!I.tree.truncated);
 check("117 complete files",Object.keys(F).length===117&&T.size===117&&eq(Object.keys(F).sort(),[...T.keys()].sort()));
 check("1309626 exact bytes",Object.values(F).reduce((s,x)=>s+x.utf8_bytes,0)===1309626);
 for(const [path,f]of Object.entries(F)){const e=T.get(path);check("digest "+path,H(f.content)===f.sha256);check("tree "+path,e.sha===f.git_blob_sha);check("size "+path,e.size===f.utf8_bytes&&e.size===unescape(encodeURIComponent(f.content)).length);check("regular path "+path,e.mode==="100644"&&!path.split("/").includes(".."));}
 const inv=J("inventory.json");check("inventory116+self",inv.self_excluded===true&&inv.files.length===116);
 check("inventory complete",eq(inv.files.map(x=>x.path).sort(),[...T.keys()].map(x=>x.slice(p.length)).filter(x=>x!=="inventory.json").sort()));
 for(const x of inv.files)check("inventory "+x.path,get(x.path).sha256===x.sha256&&get(x.path).utf8_bytes===x.utf8_bytes);
 check("only seven metadata delta paths",eq(I.delta.map(x=>x.path).sort(),["README.md","aggregate_review.json","data_validation.json","endpoint_statements.json","history/endpoint_statements_original_partial.json","inventory.json","manifest.json"].sort()));
 check("110 original bytes reused",Object.keys(F).filter(k=>I.old[k]&&I.old[k].content===F[k].content).length===110);
 check("all36 Lean sources unchanged",m.targets.every(t=>get(t.source_path).content===I.old[p+t.source_path].content));
 check("registry unchanged",get("registry.json").content===I.old[p+"registry.json"].content);
 check("old partial headers retained exactly",get("history/endpoint_statements_original_partial.json").content===I.old[p+"endpoint_statements.json"].content);
 check("complete header supplement exact",get("endpoint_statements.json").content===I.fullHeadersText);
 check("revision2",m.source_revision===2&&a.source_revision===2);
 check("manifest pin",get("manifest.json").sha256==="5450bc568e07bd0d284c6d645ac79eefcb16f7b903539fa41a2f42f4db8e68e0");
 check("registry pin",get("registry.json").sha256==="49f14ef45602e8801ee0e7cec52b46e9e368641e88201c964b3d1cb739b0c025");
 check("aggregate pin",get("aggregate_review.json").sha256==="2f54ca59f6619e9b894e2e68e9d35cc682aba06a6a953e9c7b0a6cc882fd46d2");
 check("439 core pin",get("accepted439_core.json").sha256==="dbc7ac56a96907f0a969587a44878f1ac414e6096897f9b826981d3cfc6ce1d7"&&m.accepted439_core_sha256===get("accepted439_core.json").sha256);
 check("all439 original pairs exact",core.length===439&&A.size===439&&new Set(I.originalPairs.map(x=>x.module)).size===439&&eq([...core].sort((x,y)=>x.module.localeCompare(y.module)),[...I.originalPairs].sort((x,y)=>x.module.localeCompare(y.module))));
 check("36 disjoint selected modules",m.targets.length===36&&M.size===36&&m.targets.every(t=>!A.has(t.module)));
 check("36+439=475",m.accepted_count===439&&m.new_module_count===36&&m.total_module_count===475);
 check("source file closure",eq(m.targets.map(t=>t.source_path).sort(),Object.keys(F).filter(x=>x.startsWith(p+"source_text/")).map(x=>x.slice(p.length)).sort()));
 const endpoints=m.targets.flatMap(t=>t.endpoints),statements=J("endpoint_statements.json"),direct=new Set(),ext=new Set(),used=new Set(),scopes={};
 check("68 unique registered endpoints",endpoints.length===68&&new Set(endpoints).size===68&&m.endpoint_audit_count===68);
 check("exact registry modules",eq(r.modules,m.targets.map(t=>t.module)));
 check("exact registry endpoints",eq(r.endpoints,endpoints)&&eq(Object.keys(r.endpoint_modules).sort(),[...endpoints].sort()));
 check("68 complete statements",statements.length===68);
 for(const t of m.targets){
  const f=get(t.source_path),s=f.content,n=t.module.split(".").at(-1);scopes[t.provenance.scope]=(scopes[t.provenance.scope]||0)+1;
  check("source pin "+t.module,f.sha256===t.source_sha256&&f.utf8_bytes===t.source_utf8_bytes);
  check("source destination "+t.module,t.source_path==="source_text/"+t.module.replaceAll(".","/")+".lean.txt"&&t.target_source_path===t.module.replaceAll(".","/")+".lean");
  check("exact imports "+t.module,eq([...s.matchAll(/^import\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/)),t.imports));
  check("no placeholder "+t.module,!/\b(?:sorry|admit|axiom|unsafe)\b/.test(s));
  check("own proof status pending "+t.module,t.provenance.status==="SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING");
  const b=a.source_bindings.find(x=>x.module===t.module),cov=a.module_review_coverage.find(x=>x.module===t.module);
  check("aggregate exact source row "+t.module,eq(b,{module:t.module,source_sha256:t.source_sha256,source_utf8_bytes:t.source_utf8_bytes,imports:t.imports,endpoints:t.endpoints,scope:t.provenance.scope}));
  check("current review coverage "+t.module,cov&&cov.source_sha256===t.source_sha256&&cov.reviews.length>0);
  for(const v of cov.reviews){const z=get(v.path);check("review bytes "+t.module+" "+v.path,z&&z.sha256===v.sha256&&z.utf8_bytes===v.utf8_bytes);check("review current SHA "+t.module+" "+v.path,z.content.includes(t.source_sha256));}
  for(const imp of t.imports){if(M.has(imp)){check("DAG "+t.module+"<-"+imp,M.get(imp).i<M.get(t.module).i);used.add(imp);}else if(A.has(imp))direct.add(imp);else ext.add(imp);}
  const prints=[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1].split(".").at(-1));
  check("printed audits "+t.module,eq(prints,t.endpoints.map(x=>x.split(".").at(-1))));
  for(const e of t.endpoints){const row=statements.find(x=>x.endpoint===e);check("endpoint owner "+e,r.endpoint_modules[e]===t.module);check("full declaration "+e,row&&row.module===t.module&&row.source_sha256===t.source_sha256&&row.statement===header(s,e.split(".").at(-1)));}
  if(t.provenance.scope==="unchanged_blocked_source"||t.provenance.scope==="repaired_actual_failure"){
   const q="lineage/original29/"+n+"/",old=get(q+"original_source.lean.txt"),record=J(q+"gate_record.json");
   check("original source "+t.module,old.sha256===t.provenance.original_source_sha256&&record.source_sha256===old.sha256&&record.module===t.module);
   check("original endpoints "+t.module,eq(record.endpoints,t.endpoints));
   if(t.provenance.scope==="unchanged_blocked_source")check("unchanged blocked bytes "+t.module,s===old.content&&record.status==="BLOCKED_MISSING_ACCEPTED_IMPORTS");
   else{
    const rf=get(q+"original_builder_receipt.json"),rec=JSON.parse(rf.content),log=get(q+"original_compile.log");
    check("failed original receipt "+t.module,record.status==="FAILED_NOT_ACCEPTED"&&rec.passed===false&&rf.sha256===record.builder_receipt_sha256&&rf.sha256===t.provenance.original_builder_receipt_sha256);
    check("exact original compiler log "+t.module,rec.steps.length===1&&rec.steps[0].name==="compile"&&rec.steps[0].log_sha256===log.sha256&&rec.source_sha256===old.sha256);
    for(const e of t.endpoints)check("repair exact public contract "+e,header(s,e.split(".").at(-1))===header(old.content,e.split(".").at(-1)));
   }
  }
 }
 check("5 repair9 blocked22 new",eq(scopes,{repaired_actual_failure:5,unchanged_blocked_source:9,new_reviewed_same_Q_or_word_source:22}));
 check("290063 selected source bytes",m.targets.reduce((s,t)=>s+t.source_utf8_bytes,0)===290063);
 const d=core.filter(x=>direct.has(x.module)),roots=m.targets.filter(t=>!used.has(t.module)).map(t=>t.module);
 check("24 exact direct accepted tuples",direct.size===24&&eq(m.accepted_direct_dependencies,d)&&eq(a.accepted_direct_dependencies,d));
 check("external Lean.PrivateName only",eq([...ext].sort(),["Lean.PrivateName"])&&eq(m.external_toolchain_imports,["Lean.PrivateName"]));
 check("three exact derived roots",roots.length===3&&eq(roots,a.source_packet.roots));
 check("aggregate scope/context unchanged",eq(a.scope,m.scope)&&eq(a.accepted_context,m.accepted_context));
 check("pending selected proof checks",m.accepted_context.all_selected_proof_checks==="PENDING");
 for(const k of ["compiler_calls","checker_calls","numeric_queries","native_prepare_calls","native_read_intake_calls"])check("zero "+k,m.accepted_context[k]===0);
 for(const v of a.adopted_review_bindings)check("adopted review "+v.path,get(v.path).sha256===v.sha256&&get(v.path).utf8_bytes===v.utf8_bytes);
 check("review closure",m.review_files.length===33&&eq([...m.review_files].sort(),Object.keys(F).filter(x=>x.startsWith(p+"reviews/")).map(x=>x.slice(p.length)).sort()));
 check("lineage closure",eq([...m.lineage_files].sort(),Object.keys(F).filter(x=>x.startsWith(p+"lineage/")).map(x=>x.slice(p.length)).sort()));
 check("aggregate manifest/registry/validation",a.manifest_sha256===get("manifest.json").sha256&&a.registry_sha256===get("registry.json").sha256&&a.validation_sha256===get("data_validation.json").sha256);
 const o=J("original_completion29_bindings.json");
 check("original29 single artifact",o.artifact_id===17834065800&&o.artifact_bytes===339026645&&o.artifact_sha256==="9152040f8583876775740dffea72b4efeddf49765eb44f34ee34023b1df8231d");
 check("original13 excluded",o.accepted_new_modules.length===13&&o.accepted_new_modules.every(x=>A.has(x)&&!M.has(x)));
 check("original5 failed selected",o.failed_modules.length===5&&o.failed_modules.every(x=>M.get(x)?.provenance.scope==="repaired_actual_failure"));
 check("original9 blocked selected",o.blocked_modules.length===9&&o.blocked_modules.every(x=>M.get(x)?.provenance.scope==="unchanged_blocked_source"));
 check("original426 zero proof rerun",o.accepted_prior_pairs_unchanged===426&&o.old_source_compilations===0&&o.old_object_replays===0);
 check("unreviewed phase34 excluded",!M.has("P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourInterior")&&!M.has("P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveTerminal"));
 return {status:"PASS_SOURCE_TRANSPORT_INTERFACE_AND_CURRENT_TREE",execution_context:"FUNCTIONS_V8_TEXT_JSON_ONLY",checks_passed:C.length,checks:C,counts:{files:117,bytes:1309626,selected_modules:36,source_bytes:290063,endpoints:68,accepted:439,accepted_direct_imports:24,roots:3},roots,native_execution:false,compiler_calls:0,checker_calls:0,intake_calls:0,numeric_queries:0,accepted_proof_replays:0};
}
