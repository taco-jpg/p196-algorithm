function checkEightPreparation(input,H) {
  const rows=[]; const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,ok,detail)=>{rows.push({name,passed:!!ok,...(detail===undefined?{}:{detail})}); if(!ok) throw Error(name);};
  const pin=v=>({bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob});
  const textPin=r=>check("complete UTF-8 pin "+r.commit+":"+r.path,eq(H(r.text),pin(r)));
  const pathPin=r=>{
    const m=r.metadata, c=r.binding.chain, parts=r.path.split("/");let tree=m.tree.sha;
    check("exact original commit "+r.path,m.sha===r.commit&&/^[0-9a-f]{40}$/.test(m.sha));
    check("complete original path "+r.path,c.length===parts.length);
    c.forEach((e,i)=>{check("original path segment "+r.commit+":"+r.path+":"+i,e.tree===tree&&e.path===parts[i]&&(i+1===c.length?e.type==="blob"&&e.mode==="100644"&&e.sha===r.git_blob&&e.size===r.bytes:e.type==="tree"&&e.mode==="040000"));tree=e.sha;});
    check("leaf identity "+r.path,r.binding.entry.sha===r.git_blob&&r.binding.entry.size===r.bytes);
  };
  const imports=t=>t.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
  const printed=t=>[...t.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const types=(t,module)=>Object.fromEntries([...t.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(m=>[module+"."+m[1],t.slice(m.index+m[0].length,t.indexOf(":=",m.index+m[0].length)).trim()]));
  const auditTypes=(t,names)=>{const ms=[...t.matchAll(/^example\b/gm)];check("audit example count "+names[0],ms.length===names.length);return Object.fromEntries(ms.map((m,i)=>[names[i],t.slice(m.index+m[0].length,t.indexOf(":=",m.index+m[0].length)).trim()]));};
  const schemas=["p196-independent-source-api-review-v1","p196-genuine-source-api-review-v1"];
  const union=JSON.parse(input.union91.text), by=new Map(union.providers.map(x=>[x.module,x]));
  const published=JSON.parse(input.staged_inputs["TARGETS.json"].text);
  const full=JSON.parse(input.staged_inputs["FULL_PUBLIC_TYPES.json"].text);
  check("fixed selection exactly eight",input.targets.length===8&&published.targets.length===8);
  check("base union ninety-one",union.provider_count===91&&union.providers.length===91&&by.size===91&&union.order.length===91);
  check("old6 and graft111 preserved",union.legacy_module_count===6&&union.legacy_graft_count===111);
  textPin(input.union91);
  for(const key of ["accepted_nine_result","retirement_commit","activation_base","current_root_control","current_independent_control"])check("future authority remains null "+key,input.baseline_future[key]===null);
  check("actual linear publication parent",input.actual_publication_parent.sha==="56e3ba76d0f0dea53defb3a3ea73faa8c9ed125e");
  const seen=new Set(union.order), sourceRows=[];
  for(let i=0;i<input.targets.length;i++){
    const t=input.targets[i],name=t.module.split(".").pop(),s=input.target_origins[name+":source"],a=input.target_origins[name+":audit"],v=input.target_origins[name+":review"],r=JSON.parse(v.text);
    for(const role of ["source","audit","review"]){const x=input.target_origins[name+":"+role];textPin(x);pathPin(x);}
    for(const role of ["source","audit"]){const x=role==="source"?s:a;check(name+" exact original "+role,t[role+"_origin_commit"]===x.commit&&t[role+"_origin_path"]===x.path&&t[role+"_bytes"]===x.bytes&&t[role+"_sha256"]===x.sha256&&t[role+"_git_blob"]===x.git_blob);check(name+" immutable staged "+role,["origin_commit","origin_path","bytes","sha256","git_blob"].every(k=>t[role+"_"+k]===published.targets[i][role+"_"+k]));}
    check(name+" exact review schema",schemas.includes(t.source_review_schema)&&r.schema===t.source_review_schema);
    check(name+" genuine source-only status",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===s.commit&&r.module===t.module&&eq(r.endpoints,t.endpoints)&&r.checks_failed===0&&eq(r.blockers,[])&&r.native_acceptance===false);
    for(const role of ["source","audit"]){const x=role==="source"?s:a;check(name+" genuine full "+role,["commit","path","bytes","sha256"].every(k=>r[role][k]===x[k])&&r[role].git_blob_sha1===x.git_blob);}
    check(name+" source imports",eq(imports(s.text),t.imports));
    check(name+" audit imports",eq(imports(a.text),[t.module]));
    check(name+" source axioms",eq(printed(s.text),t.source_axiom_commands)&&eq(t.source_axiom_resolved_endpoints,t.endpoints));
    check(name+" audit axioms",eq(printed(a.text),t.endpoints));
    check(name+" strict source autoImplicit",s.text.includes("set_option autoImplicit false"));
    check(name+" literal full public and audit types",eq(types(s.text,t.module),r.full_public_types)&&eq(auditTypes(a.text,t.endpoints),r.full_expanded_types)&&eq(r.full_public_types,r.full_expanded_types)&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
    check(name+" staged full public type retained",t.endpoints.every(e=>full[e]===r.full_public_types[e]));
    check(name+" one exact full endpoint",t.endpoints.length===t.explicit_imported_types&&t.explicit_imported_types===1&&r.explicit_imported_types===1);
    check(name+" no accepted selected source",!by.has(t.module));
    sourceRows.push({module:t.module,imports:t.imports,endpoints:t.endpoints,full_public_types:r.full_public_types,explicit_argument_counts:r.explicit_argument_counts});
  }
  const additional=[];
  for(const [label,p]of Object.entries(input.extra_providers)){
    const rec=p.accepted_record,ctx=JSON.parse(p.dependency_context.text),id=JSON.parse(p.run_identity.text),artifact=JSON.parse(p.artifact_bindings.text);
    for(const r of Object.values(p.all_read_members)){pathPin(r);if(typeof r.text==="string")textPin(r);else check(label+" object unread",r.body_read===false&&r.path.endsWith(".olean"));}
    check(label+" exactly original accepted record",eq(JSON.parse(p.record.text),rec)&&rec.status==="STANDALONE_ACCEPTED_MODULE"&&rec.module===p.module);
    check(label+" source and object accepted pins",rec.source_bytes===p.source.bytes&&rec.source_sha256===p.source.sha256&&eq(rec.object,{bytes:p.object.bytes,sha256:p.object.sha256}));
    check(label+" two complete original endpoints",rec.explicit_imported_types===2&&rec.endpoints.length===2&&Object.keys(rec.observed_axioms).length===2&&rec.endpoints.every(e=>Object.hasOwn(rec.observed_axioms,e)&&rec.observed_axioms[e].every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
    check(label+" original full source/audit",eq(types(p.source.text,p.module),auditTypes(p.audit.text,rec.endpoints))&&eq(printed(p.audit.text),rec.endpoints));
    check(label+" imports exact",eq(imports(p.source.text),p.imports));
    check(label+" source-only restore no canonical credit",rec.trace===null&&rec.canonical_replay_key===null&&rec.canonical_verifier_invoked===false&&rec.ledger_written===false&&rec.old_module_builds===0&&rec.old_module_replays===0&&rec.old_mathematical_credit===0);
    check(label+" original run",id.source_commit===rec.source_commit&&id.github_run_attempt==="1"&&id.github_job==="standalone"&&id.mode==="standalone"&&id.canonical_ledger_written===false&&id.canonical_verifier_invoked===false&&artifact.head===rec.source_commit&&artifact.mode==="standalone");
    check(label+" original dependency context",ctx.status==="RESTORED_ORIGINAL_ACCEPTED_CONTEXT"&&ctx.head===rec.source_commit&&ctx.mode==="standalone"&&H(p.dependency_context.text).sha256===rec.dependency_context_sha256);
    check(label+" original standard runtime",ctx.toolchain.checker.sha256===rec.checker.sha256&&rec.checker.sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&ctx.toolchain.lean.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
    check(label+" no original proof rebuild",ctx.old_builds===0&&ctx.old_replays===0&&ctx.new_tool_builds===0&&ctx.lake_trace_synthesized===false&&ctx.ledger_written===false);
    for(const dependency of p.imports){const old=by.get(dependency),dep=ctx.dependencies[dependency];check(label+" exact dependency source/object "+dependency,!!old&&!!dep&&["source","object"].every(role=>dep[role].bytes===old[role].bytes&&dep[role].sha256===old[role].sha256));}
    for(const r of [p.source,p.audit,p.object,p.record,p.dependency_context,p.run_identity,...p.stages]){
      const member=r.path.split("/members/")[1];check(label+" original artifact member "+member,!!artifact.files[member]&&eq(artifact.files[member],{bytes:r.bytes,sha256:r.sha256}));
    }
    check(label+" three original stages",p.stages.length===3&&rec.stage_receipts.length===3);
    for(let j=0;j<p.stages.length;j++){
      const f=p.stages[j],st=JSON.parse(f.text),receipt=rec.stage_receipts[j],kind=receipt.name.split("-")[1];
      check(label+" stage identity "+kind,f.path.endsWith("/stages/"+receipt.name+".json")&&receipt.sha256===f.sha256&&receipt.status==="PASS"&&st.status==="PASS"&&st.module===p.module&&st.kind===kind&&st.returncode===0);
      check(label+" stage failure guards "+kind,st.failure===null&&st.timed_out===false&&st.interrupted===false&&st.warning_seen===false);
      check(label+" stage immutable source "+kind,eq(st.source_hashes_before,st.source_hashes_after)&&st.source_hashes_after[p.module]===rec.source_sha256);
      check(label+" stage original object "+kind,eq(st.object_hashes_after[p.module],rec.object)&&(kind==="compile"?st.object_hashes_before[p.module]===null:eq(st.object_hashes_before,st.object_hashes_after)));
      check(label+" stage context "+kind,st.dependency_context_sha256===rec.dependency_context_sha256);
      for(const dep of p.imports)check(label+" stage exact direct dependency "+kind+":"+dep,eq(st.direct_dependency_bindings[dep],ctx.dependencies[dep].object));
    }
    check(label+" immutable object route within cap",p.object.bytes<=2097152&&p.object_payload_read===false&&p.production_intake_performed===false);
    check(label+" provider is new to91",!by.has(p.module));
    additional.push(p.module);seen.add(p.module);
  }
  for(const t of input.targets){check("closed ordered new imports "+t.module,t.imports.every(d=>d==="Std"||seen.has(d)));seen.add(t.module);}
  check("93 providers and101 ordered modules",union.providers.length+additional.length===93&&seen.size===101);
  check("explicit review schema distribution",input.targets.filter(t=>t.source_review_schema===schemas[1]).length===2&&input.targets.filter(t=>t.source_review_schema===schemas[0]).length===6);
  check("zero custody/runtime mutation",Object.values(input.operations).every(x=>x===0));
  return {schema:"p196-eight-exterior-source-preparation-checks-v1",status:"SOURCE_PREPARATION_PASS_ACTUAL_NATIVE_BASE_PENDING",checks_passed:rows.length,checks_failed:0,checks:rows,source_modules:8,full_endpoints:8,native_stages_planned:24,providers_planned:93,mathematical_proofs_executed:0,originals_requested:0,payloads_read:0,sourceRows};
}
