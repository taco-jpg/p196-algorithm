function verifyCaseScalarProof(I,H) {
  const checks=[]; const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
  const same=(a,b)=>H.canon(a)===H.canon(b);
  const pin=(text,expected,id)=>{ const p=H.fingerprint(text); for(const k of ["bytes","sha256","git_blob_sha1","mode"]) ck(id+"."+k,p[k]===expected[k]); return p; };
  const old=I.old_source,cur=I.source,audit=I.audit;
  const D=JSON.parse(I.delta),T=JSON.parse(I.types),B=JSON.parse(I.scalar_bindings),P=JSON.parse(I.prior_review);
  const endpoint=T.endpoint.split(".").at(-1);
  pin(old,D.baseline.source,"baseline.source"); pin(cur,D.current.source,"current.source");
  pin(audit,D.current.audit,"current.audit"); pin(audit,D.baseline.audit,"baseline.audit");
  ck("source.pinned_sha",D.current.source.sha256==="a59c938254c9f406b380db7c078a6b546ca7432f45ed928caf62da219b721ea7");
  ck("failed_source.pinned_sha",D.baseline.source.sha256==="250b3248ac27a5f1b9e9fad7ba653c626c6dd9f96ce4c537ad139cc1a2268a10");
  ck("audit.pinned_sha",D.current.audit.sha256==="9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9");
  ck("delta.groups27",D.groups.length===27&&D.exact_groups===27);
  function change(s,g,rev) {
    const before=rev?g.after:g.before,after=rev?g.before:g.after;
    const at=g.operation==="replace_unique_within_public_proof"?s.indexOf(" := by",s.indexOf("theorem "+endpoint)):0;
    ck((rev?"inverse":"forward")+"."+g.id+".scope",at>=0);
    const prefix=s.slice(0,at),rest=s.slice(at),n=rest.split(before).length-1;
    ck((rev?"inverse":"forward")+"."+g.id+".unique",n===1);
    return n===1?prefix+rest.replace(before,after):s;
  }
  let tmp=old;
  for(const g of D.groups){ pin(g.before,g.before_identity,"delta."+g.id+".before");pin(g.after,g.after_identity,"delta."+g.id+".after");tmp=change(tmp,g,false); }
  ck("delta.forward_exact_current",tmp===cur);
  for(const g of D.groups.slice().reverse())tmp=change(tmp,g,true);
  ck("delta.inverse_exact_failed_source",tmp===old);
  function declarations(s) {
    const m=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)];
    return m.map((x,i)=>{
      const whole=s.slice(x.index,m[i+1]?.index??s.indexOf("\n#print axioms",x.index));
      const hits=[...whole.matchAll(/:=/g)].filter(z=>!(/^\s*let\b/.test(whole.slice(whole.lastIndexOf("\n",z.index)+1,z.index))));
      const k=hits[0]?.index;
      if(k===undefined)throw Error("No declaration assignment: "+x[3]);
      return {name:x[3],private:!!x[1],kind:x[2],header:whole.slice(0,k),body:whole.slice(k),whole};
    });
  }
  const A=declarations(old),C=declarations(cur),map=Object.fromEntries(C.map(x=>[x.name,x])),priorMap=Object.fromEntries(A.map(x=>[x.name,x]));
  ck("declarations.old44",A.length===44);ck("declarations.current49",C.length===49);
  ck("declarations.old_private42",A.filter(x=>x.private).length===42);
  ck("declarations.other43",A.filter(x=>x.name!==endpoint).length===43);
  for(const x of A){
    ck("existing_header."+x.name,map[x.name]?.header===x.header);
    if(x.name!==endpoint)ck("existing_whole_body."+x.name,map[x.name]?.whole===x.whole);
  }
  const added=C.filter(x=>!priorMap[x.name]);
  ck("new_private5",added.length===5&&added.every(x=>x.private&&x.kind==="theorem"));
  ck("new_names_exact",same(added.map(x=>x.name),D.groups[0].new_names));
  ck("scalar_bindings5",B.lemmas.length===5);
  for(const x of B.lemmas){
    const a=map[x.name];ck("scalar."+x.name+".header",a?.header===x.header);
    ck("scalar."+x.name+".body",a?.body===x.body);
    if(a){pin(a.header,x.header_identity,"scalar."+x.name+".header_pin");pin(a.whole,x.whole_identity,"scalar."+x.name+".whole_pin");}
    ck("scalar."+x.name+".private",x.private===true&&x.admitted===false);
    const n=(map[endpoint].body.match(new RegExp("\\b"+x.name+"\\b","g"))||[]).length;
    ck("scalar."+x.name+".call_count",n===x.public_uses);
  }
  const omega=s=>(s.match(/\bomega\b/g)||[]).length;
  ck("public.omega_old48",omega(priorMap[endpoint].body)===48);
  ck("public.omega_current0",omega(map[endpoint].body)===0);
  ck("scalar.omega9",added.reduce((n,x)=>n+omega(x.body),0)===9);
  ck("public.proof_changed",map[endpoint].body!==priorMap[endpoint].body);
  ck("imports_exact",same(old.match(/^import .+$/gm),cur.match(/^import .+$/gm)));
  ck("options_exact",same(old.match(/^set_option .+$/gm),cur.match(/^set_option .+$/gm)));
  ck("no_proof_escape",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(cur.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  const sourceStart=cur.indexOf("theorem "+endpoint)+("theorem "+endpoint).length, sourceEnd=cur.indexOf(" := by",sourceStart);
  const auditStart=audit.indexOf("example")+7,auditEnd=audit.indexOf(" := by",auditStart);
  ck("full_source_type_literal",cur.slice(sourceStart,sourceEnd)===T.complete_source_type);
  ck("full_audit_type_literal",audit.slice(auditStart,auditEnd)===T.complete_literal_audit_type);
  ck("prior_full_source_type_exact",P.complete_source_type===T.complete_source_type);
  ck("prior_full_audit_type_exact",P.complete_literal_audit_type===T.complete_literal_audit_type);
  ck("prior_review_source_exact",P.source.sha256===D.baseline.source.sha256);
  ck("prior_review_audit_exact",P.audit.sha256===D.current.audit.sha256);
  ck("prior_review_pass_uncompiled",P.schema===1&&P.status==="PASS_UNCOMPILED"&&P.compiled===false);
  ck("source_telescope_exact",T.complete_source_type.startsWith(P.public_telescope));
  ck("audit_telescope_exact",T.complete_literal_audit_type.startsWith(P.public_telescope));
  ck("original17",T.original_binders===17&&P.original_binders===17);
  ck("original14",T.original_premises===14&&P.original_premises===14);
  ck("original5",T.conclusion_implications===5&&P.conclusion_implications===5);
  ck("no_new_public_premise",D.new_public_hypotheses.length===0&&P.additional_public_premises.length===0);
  ck("audit_applies_full_endpoint",audit.includes("exact "+T.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  ck("delta_no_native",D.native_execution===false&&D.resource_change===false);
  ck("delta_statement_flags",D.existing_public_statement_unchanged===true&&D.existing_public_proof_changed===true&&D.entire_public_suffix_unchanged===false);
  return {schema:1,status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,check_count:checks.length,failed:checks.filter(x=>!x.pass)};
}

function verifyCaseScalarReview(files,G,H,authorText,authorReadbackFiles) {
 const J=p=>JSON.parse(files[p]),same=(a,b)=>H.canon(a)===H.canon(b),checks=[];
 const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const D=J("SOURCE_DELTA.json"),T=J("PUBLIC_TYPES.json");
 const core=verifyCaseScalarProof({old_source:files["prior/Case282f/draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt"],source:files[D.current.source.file],audit:files[D.current.audit.file],delta:files["SOURCE_DELTA.json"],types:files["PUBLIC_TYPES.json"],scalar_bindings:files["SCALAR_CALL_BINDINGS.json"],prior_review:files["reference/Case416eReview.json"]},H);
 checks.push(...core.checks);
 const rows=G.packet.tree.filter(x=>x.type==="blob"),map=Object.fromEntries(rows.map(x=>[x.path,x]));
 ck("git.current_commit",G.commit.sha===G.candidate.commit&&G.commit.tree.sha===G.candidate.whole_tree);
 ck("git.sole_early_parent",same(G.commit.parents.map(x=>x.sha),[G.candidate.sole_parent]));
 ck("git.packet247",G.packet.sha===G.candidate.packet_tree&&G.packet.truncated===false&&rows.length===247&&G.packet.tree.length===298);
 const rebuilt=H.buildGitTree(rows.map(x=>({path:x.path,bytes:x.size,mode:x.mode,git_blob_sha1:x.sha})),H);
 ck("git.reconstructed_packet",rebuilt.sha===G.candidate.packet_tree);
 for(const tree of rebuilt.trees.filter(x=>x.path))ck("git.subtree."+tree.path,G.packet.tree.some(x=>x.path===tree.path&&x.type==="tree"&&x.sha===tree.sha));
 const parts=G.candidate.root.split("/");
 ck("git.spine_root",G.ancestors[0].sha===G.candidate.whole_tree);
 for(let i=0;i<3;i++){
   const child=G.ancestors[i].tree.find(x=>x.path===parts[i]);
   ck("git.spine."+i,!!child&&child.type==="tree"&&child.sha===(i===2?G.candidate.packet_tree:G.ancestors[i+1].sha));
 }
 const changes=G.normal_projection.files,expected=rows.filter(x=>!["draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt","draft/FullTypeAudit.lean.txt","PUBLIC_TYPES.json","SOURCE_DELTA.json","SCALAR_CALL_BINDINGS.json"].includes(x.path));
 ck("git.exact242_changes",changes.length===242&&expected.length===242);
 ck("git.exact241_additions",changes.filter(x=>x.status==="added").length===241);
 ck("git.one_metadata_modification",same(changes.filter(x=>x.status==="modified").map(x=>x.filename),[G.candidate.root+"/EARLY_SCOPE.json"]));
 ck("git.no_outside_changes",changes.every(x=>x.filename.startsWith(G.candidate.root+"/")));
 for(const row of expected)ck("git.delta."+row.path,changes.some(x=>x.filename===G.candidate.root+"/"+row.path&&x.sha===row.sha));
 const M=J("SOURCE_MANIFEST.json"),B=J("BODY_BINDINGS.json");
 ck("manifest246_self_excluded",M.total_files===247&&M.rows.length===246&&!M.rows.some(x=>x.path==="SOURCE_MANIFEST.json"));
 ck("body245_exclusions",B.rows.length===245&&same(B.excludes,["BODY_BINDINGS.json","SOURCE_MANIFEST.json"]));
 for(const r of M.rows){const a=map[r.path];ck("manifest.git."+r.path,!!a&&a.sha===r.git_blob_sha1&&a.size===r.bytes&&a.mode===r.mode);}
 for(const r of B.rows)ck("body.manifest."+r.path,M.rows.some(a=>same(a,r)));
 for(const g of M.grafts){
   const t=G.packet.tree.find(x=>x.path===g.path&&x.type==="tree");
   ck("graft."+g.path,!!t&&t.sha===g.tree&&rows.filter(x=>x.path.startsWith(g.path+"/")).length===g.files);
 }
 const R=J("DATA_INPUT_RECIPE.json");
 ck("author.recipe43",R.inputs.length===43&&R.entrypoint==="verifyCaseScalarProjectionRepair"&&R.expected_checks===549&&R.expected_failed===0);
 for(const r of R.inputs){const p=H.fingerprint(files[r.file]),a=map[r.file];ck("input."+r.file,["bytes","sha256","git_blob_sha1","mode"].every(k=>p[k]===r[k])&&a.sha===p.git_blob_sha1&&a.size===p.bytes&&a.mode===p.mode);}
 for(const [path,body] of Object.entries(files)){const a=map[path],p=H.fingerprint(body);ck("held_whole."+path,!!a&&a.sha===p.git_blob_sha1&&a.size===p.bytes&&a.mode===p.mode);}
 const AR=JSON.parse(authorText);
 ck("author.exact549_report",AR.check_count===549&&AR.failed===0&&AR.checks.every(x=>x.pass)&&authorText===files["AUTHOR_DATA_CHECKS.json"]);
 ck("author.no_historical_suite_rerun",AR.historical_suites_reexecuted===false);
 const A=J("CORE_API_BINDINGS.json");
 ck("api.version_and_count",A.toolchain==="leanprover/lean4:v4.19.0"&&A.api_count===11&&A.apis.length===11);
 for(const a of A.apis){
   const body=files[a.provider_file],p=H.fingerprint(body);
   ck("api.primary."+a.name,a.provider_repository==="leanprover/lean4"&&a.provider_ref==="v4.19.0"&&same(p,a.source_binding)&&p.git_blob_sha1===a.provider_git_blob_sha1);
   ck("api.full_header."+a.name,body.includes(a.header)&&same(H.fingerprint(a.header),a.header_identity));
 }
 const S=J("SOURCE_SCOPE.json"),graph=J("EXACT_SOURCE_CLOSURE.json"),priorGraph=J("prior/Case282f/accepted_context/EXACT_SOURCE_CLOSURE.json");
 const nodes=Object.keys(graph.graph),nodeSet=new Set(nodes),edges=Object.entries(graph.graph).flatMap(([a,bs])=>bs.map(b=>({from:a,to:b})));
 ck("closure.exact_topology",same(graph.accepted_graph,priorGraph.accepted_graph)&&same(graph.target_graph,priorGraph.target_graph)&&same(graph.graph,priorGraph.graph));
 ck("closure.60_97_5",nodes.length===60&&edges.filter(e=>nodeSet.has(e.to)).length===97&&edges.filter(e=>!nodeSet.has(e.to)).length===5&&edges.filter(e=>!nodeSet.has(e.to)).every(e=>e.to==="Std"));
 ck("closure.accepted59_target1",Object.keys(graph.accepted_graph).length===59&&Object.keys(graph.target_graph).length===1&&same(S.scope,{accepted_inputs:59,pending_dependencies:0,new_modules:1,endpoints:1,nodes:60,project_edges:97,standard_edges:5}));
 const seen=new Set();function visit(n){if(seen.has(n)||!nodeSet.has(n))return;seen.add(n);for(const x of graph.graph[n])visit(x);}visit(T.module);
 ck("closure.all60_reachable",seen.size===60);
 ck("scope.no_author_admission",S.compiled===false&&S.activated===false&&S.current_source_review===null&&S.current_native_acceptance===null&&S.originals_reacquired===false);
 const P=J("reference/Case416eReview.json"),rootAuth=J("reference/Case285558RootAuth.json");
 ck("prior.genuine_source",P.candidate.commit==="282f9f6f4d76dcd70af709928f0813f8f0c4558e"&&P.status==="PASS_UNCOMPILED");
 ck("prior.root_auth",rootAuth.genuine.commit==="416e7f4be5e81ee4423839af5317faf8a5c1c96a"&&["bytes","sha256","git_blob_sha1","mode"].every(k=>H.fingerprint(files["reference/Case416eReview.json"])[k]===rootAuth.genuine.main[k]));
 const run=J("actual_failure/run.json"),failure=J("actual_failure/INDEPENDENT_FAILURE_REVIEW.json"),rootFailure=J("actual_failure/ROOT_FAILURE_ASSESSMENT.json"),ledger=J("actual_failure/ORIGINAL_LEDGER.json");
 ck("failure.actual_identity",run.source_commit==="86e15a7ed775a4e9324c935e6a8ca48d071bf9ac"&&failure.actual.run_id===52083101003&&failure.actual.job_id===161044227106);
 ck("failure.only_timeout",run.stages.length===1&&run.stages[0].stage==="compile"&&run.stages[0].returncode===124&&run.stages[0].timeout===true&&run.stages[0].seconds===1200.021442211);
 ck("failure.empty_log",files["actual_failure/compile.log"]===""&&rootFailure.known_failure.compile_log_bytes===0);
 ck("failure.no_objects_replay_audit",run.targets.length===0&&same(run.stages[0].postcheck.new_object_hashes,{})&&failure.outcome.new_object===null);
 ck("failure.59_restored",run.accepted_import_count===59&&run.stages[0].postcheck.restored_objects.count===59&&run.stages[0].postcheck.restored_objects.status==="passed"&&run.stages[0].postcheck.runtime.status==="passed");
 ck("failure.no_admission",failure.native_acceptance===false&&failure.outcome.new_native_admissions===0&&rootFailure.native_acceptance===false);
 ck("failure.review237_bound_not_rerun",failure.verification.check_count===237&&failure.verification.failed===0&&J("ACTUAL_FAILURE_BINDING.json").current_failure_237_suite_reexecuted===false);
 ck("failure.ledger",ledger.LOG.requests===1&&ledger.LOG.status==="CLOSED_COMPLETE_RESPONSE"&&ledger.ART.requests===0);
 ck("failure.hotspot_unknown",failure.outcome.identified_hotspot===null&&J("ACTUAL_FAILURE_BINDING.json").observed_hotspot===null&&J("ACTUAL_FAILURE_BINDING.json").measured_runtime_improvement===null);
 const early=J("history/early_proof_freeze/EARLY_SCOPE.json"),now=J("EARLY_SCOPE.json"),mc=J("METADATA_COUNT_CORRECTION.json");
 ck("metadata.old43_private_preserved",early.old_private_bodies_unchanged===43&&mc.before_file==="history/early_proof_freeze/EARLY_SCOPE.json");
 ck("metadata.correct42_plus1",now.old_private_bodies_unchanged===42&&now.unchanged_public_support_definitions===1&&now.total_unchanged_non_target_declaration_bodies===43);
 const rb=JSON.parse(authorReadbackFiles["SOURCE_READBACK.json"]);
 ck("readback.current_parent",same(G.author_readback.raw.parents.map(x=>x.sha),[G.candidate.commit]));
 ck("readback.source_uncompiled",rb.source_uncompiled===true&&rb.performance_measured===false&&rb.observed_timeout_hotspot===null);
 ck("readback247_counts",rb.counts.actual_leaf_files===247&&rb.counts.fresh_whole_reads===27&&rb.counts.explicit_reuses===220&&rb.counts.exact_additions===241&&rb.counts.exact_modifications===1);
 for(const [p,t] of Object.entries(authorReadbackFiles)){const row=G.author_readback.normal_projection.files.find(x=>x.filename===G.author_readback.root+"/"+p);ck("readback.whole."+p,!!row&&row.sha===H.fingerprint(t).git_blob_sha1&&row.status==="added");}
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_INDEPENDENT_CASE_SCALAR_PROJECTION_SOURCE_DATA":"FAIL",candidate:G.candidate.commit,source_sha256:D.current.source.sha256,check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,author_checks_reproduced:549,author_whole_report_equal:authorText===files["AUTHOR_DATA_CHECKS.json"],core_check_count:core.check_count,historical_suites_reexecuted:false,compiled:false,native_acceptance:null,checks};
}