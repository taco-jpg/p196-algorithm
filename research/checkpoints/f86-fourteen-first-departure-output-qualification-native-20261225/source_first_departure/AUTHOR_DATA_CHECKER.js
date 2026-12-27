(() => {
function verifyFirstDeparturePacket(files,H) {
  const checks=[];
  const check=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail});
  const eq=(id,a,b)=>check(id,H.canon(a)===H.canon(b),{expected:b,actual:a});
  const j=p=>JSON.parse(files[p]);
  const fp=s=>H.fingerprint(s);
  const imports=s=>s.split("\n").filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).trim().split(/\s+/));
  function header(s,n) {
    const m=new RegExp("^(?:private |protected )?(?:theorem|lemma|def) "+n+"\\b","m").exec(s);
    if(!m) return null;
    return s.slice(m.index,s.indexOf(":=",m.index)).trimEnd();
  }
  const input=j("AUTHOR_DATA_INPUTS.json");
  for(const row of input.rows) {
    check("body.present:"+row.path,typeof files[row.path]==="string");
    if(typeof files[row.path]!=="string") continue;
    const h=fp(files[row.path]);
    for(const k of ["bytes","sha256","git_blob_sha1","mode"])eq("body."+k+":"+row.path,h[k],row[k]);
  }
  const scope=j("CURRENT_SOURCE_SCOPE.json"),pub=j("PUBLIC_TYPES.json"),delta=j("PUBLIC_TYPE_DELTA.json");
  const source=files[pub.source.file],audit=files[pub.audit.file];
  for(const k of ["bytes","sha256","git_blob_sha1"]) {
    eq("source."+k,fp(source)[k],pub.source[k]);
    eq("audit."+k,fp(audit)[k],pub.audit[k]);
  }
  eq("scope.status",scope.status,"COMPLETE_SOURCE_ONLY_UNCOMPILED");
  eq("scope.source_count",scope.scope.new_modules,1);
  eq("scope.endpoint_count",scope.scope.endpoints,1);
  eq("scope.original_binders",pub.original_binders,17);
  eq("scope.original_premises",pub.original_premises,14);
  eq("scope.five_implications",pub.conclusion_implications,5);
  eq("scope.new_premises",pub.new_universal_premises,0);
  const short=pub.endpoint.split(".").at(-1),start=source.indexOf("theorem "+short)+("theorem "+short).length;
  const st=source.slice(start,source.indexOf(" := by",start));
  const at=audit.slice(audit.indexOf("\nexample")+8,audit.indexOf(" :=\n",audit.indexOf("\nexample")));
  eq("type.source.exact",st,pub.complete_source_type);
  eq("type.audit.exact",at,pub.complete_literal_audit_type);
  eq("type.source.hash",fp(st).sha256,pub.source_type_sha256);
  eq("type.audit.hash",fp(at).sha256,pub.literal_audit_type_sha256);
  check("type.source.original_prefix",st.startsWith(pub.public_telescope+pub.original_five_implications));
  check("type.audit.original_prefix",at.startsWith(pub.public_telescope+pub.original_five_implications));
  eq("type.telescope.names",Array.from(pub.public_telescope.matchAll(/\(([\w ]+)\s*:/g)).flatMap(x=>x[1].trim().split(/\s+/)),["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]);
  eq("type.five.arrows",(pub.original_five_implications.match(/→/g)||[]).length,5);
  eq("type.delta.telescope",delta.old_telescope,delta.new_telescope);
  eq("type.delta.implications",delta.old_five_implications,delta.new_five_implications);
  eq("type.delta.newtype",delta.new_source_type,st);
  const priorSource=files["pending/Pruning/Source.lean.txt"];
  const priorReview=j("pending/Pruning/INDEPENDENT_SOURCE_REVIEW.json");
  const priorName=priorReview.endpoint.split(".").at(-1);
  const priorStart=priorSource.indexOf("theorem "+priorName)+("theorem "+priorName).length;
  eq("type.prior.exact",priorSource.slice(priorStart,priorSource.indexOf(" := by",priorStart)),delta.old_source_type);
  check("type.retains.original_conclusion",st.includes(delta.old_conclusion));
  check("type.retains.original_literal",at.includes(delta.old_literal_conclusion));
  check("type.literal.new_expansion",at.includes(pub.new_expanded_literal_conclusion));
  for(const name of ["NineFirstDeparture","NineFrame","DepartureRows"])check("audit.expanded:"+name,!new RegExp("\\b"+name+"\\b").test(at));
  check("audit.direct_endpoint",audit.includes(":=\n  "+pub.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  eq("audit.examples",(audit.match(/\nexample\n/g)||[]).length,1);
  eq("audit.print_axioms",(audit.match(/#print axioms/g)||[]).length,1);
  check("audit.no_check",!audit.includes("#check"));
  for(const s of ["sorry","admit","axiom","native_decide","by_contra","run_tac","unsafe","implemented_by"])
    check("source.forbidden:"+s,!new RegExp("\\b"+s+"\\b").test(source));
  for(const opt of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"])
    check("source.option:"+opt,source.includes(opt));
  eq("source.sole_import",imports(source),["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning"]);
  const heads=j("PROOF_TYPES.json");
  eq("headers.total",heads.declarations.length,30);
  eq("headers.unique",new Set(heads.declarations.map(x=>x.name)).size,30);
  eq("headers.definitions",heads.definition_count,3);
  eq("headers.theorems",heads.theorem_count,27);
  for(const d of heads.declarations)eq("header:"+d.name,header(source,d.name),d.header);
  const copies=j("EXACT_COPIES.json");
  eq("copies.count",copies.copies.length,15);
  const providerFile={Fourth:"pending/Fourth/Source.lean.txt",AcceptedNineCorridor:"reference/AcceptedNineCorridor.lean.txt"};
  for(const c of copies.copies) {
    const provider=files[providerFile[c.provider]];
    eq("copy.current_occurrences:"+c.name,source.split(c.text).length-1,1);
    eq("copy.provider_occurrences:"+c.name,provider.split(c.text).length-1,1);
    for(const k of ["bytes","sha256","git_blob_sha1"])eq("copy."+k+":"+c.name,fp(c.text)[k],c[k]);
  }
  const composition=j("SOURCE_COMPOSITION.json");
  eq("adaptations.count",composition.adaptations.length,2);
  for(const a of composition.adaptations) {
    check("adapt.original:"+a.provider_name,files[a.provider_file].includes(a.original_text));
    check("adapt.current:"+a.current_name,source.includes(a.current_text));
    eq("adapt.original_hash:"+a.provider_name,fp(a.original_text),a.original_fingerprint);
    eq("adapt.current_hash:"+a.current_name,fp(a.current_text),a.current_fingerprint);
  }
  const api=j("API_BINDINGS.json");
  eq("api.count",api.bindings.length,15);
  for(const a of api.bindings) {
    eq("api.header:"+a.name,header(files[a.file],a.name),a.header);
    eq("api.body:"+a.name,fp(files[a.file]).git_blob_sha1,a.git_blob_sha1);
  }
  const accepted=j("authority/accepted_source_inputs51.json"),bindings=j("ACCEPTED_SOURCE_BINDINGS.json");
  eq("accepted.count",accepted.accepted_count,51);eq("accepted.rows",accepted.imports.length,51);
  eq("accepted.bound_sources",bindings.bindings.length,51);
  const graph={};
  for(const r of accepted.imports) {
    const binding=bindings.bindings.find(x=>x.module===r.module);
    check("accepted.binding:"+r.module,!!binding);
    if(!binding)continue;
    const text=files[binding.path],h=fp(text);
    eq("accepted.source_bytes:"+r.module,h.bytes,r.source.bytes);
    eq("accepted.source_sha:"+r.module,h.sha256,r.source.sha256);
    eq("accepted.source_git:"+r.module,h.git_blob_sha1,binding.git_blob_sha1);
    eq("accepted.imports:"+r.module,imports(text),r.imports);
    eq("accepted.original_mode:"+r.module,binding.original_mode,r.source.original_mode??null);
    graph[r.module]=imports(text);
  }
  const pending=j("PENDING_DEPENDENCIES.json");
  eq("pending.count",pending.entries.length,2);
  for(const p of pending.entries) {
    const review=j(p.review.file),s=files[p.source.file],a=files[p.audit.file];
    eq("pending.review_status:"+p.name,review.status,"PASS_UNCOMPILED");
    eq("pending.review_candidate:"+p.name,review.candidate.commit,p.candidate.commit);
    eq("pending.review_source:"+p.name,review.source.sha256,fp(s).sha256);
    eq("pending.review_audit:"+p.name,review.audit.sha256,fp(a).sha256);
    eq("pending.source_identity:"+p.name,fp(s).git_blob_sha1,p.source.git_blob_sha1);
    eq("pending.audit_identity:"+p.name,fp(a).git_blob_sha1,p.audit.git_blob_sha1);
    eq("pending.original_binders:"+p.name,review.original_binders,17);
    eq("pending.original_premises:"+p.name,review.original_premises,14);
    eq("pending.no_native:"+p.name,p.native_acceptance,null);
    graph[p.module]=imports(s);
  }
  graph[pub.module]=imports(source);
  const closure=j("EXACT_SOURCE_CLOSURE.json");
  eq("graph.complete",graph,closure.graph);
  const seen=new Set(),edges=[],standard=new Set(),order=[],visiting=new Set();
  function walk(m) {
    if(seen.has(m))return;
    if(!graph[m]){standard.add(m);return;}
    check("graph.acyclic:"+m,!visiting.has(m));
    if(visiting.has(m))return;
    visiting.add(m);
    for(const n of graph[m]){edges.push([m,n]);walk(n);}
    visiting.delete(m);seen.add(m);order.push(m);
  }
  walk(pub.module);
  eq("graph.reachable",seen.size,54);
  eq("graph.nodes",Object.keys(graph).length,54);
  eq("graph.project_edges",edges.filter(x=>Object.hasOwn(graph,x[1])).length,90);
  eq("graph.standard_edges",edges.filter(x=>!Object.hasOwn(graph,x[1])).length,5);
  eq("graph.topological",order,closure.topological_order);
  check("graph.no_corridor_import",!Object.keys(graph).includes("P196.Direct196Nongrowth.OneLowTwoBackNineCorridor")&&!edges.some(x=>x[1].endsWith(".OneLowTwoBackNineCorridor")));
  const admission=j("authority/AcceptedNineCorridor_NATIVE_ADMISSION.json");
  eq("copy_provider.accepted",admission.status,"ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL3_TYPE_AXIOM");
  eq("copy_provider.source_owner",admission.source_owner,"eb858255619becdea31314ffc2a64b1bebcdc62b");
  eq("copy_provider.full_source_sha",fp(files["reference/AcceptedNineCorridor.lean.txt"]).sha256,admission.source.sha256);
  eq("copy_provider.full_source_git",fp(files["reference/AcceptedNineCorridor.lean.txt"]).git_blob_sha1,admission.source.git_blob);
  eq("copy_provider.admission_git",fp(files["authority/AcceptedNineCorridor_NATIVE_ADMISSION.json"]).git_blob_sha1,"843341ce19440a8b31a97a131303cd599ebe20ca");
  const resolution=j("NATIVE_ADMISSION_RESOLUTION.json");
  for(const k of ["third","fourteen"]) {
    const r=resolution[k],body=files[r.file],q=JSON.parse(body);
    eq("admission.sha:"+k,fp(body).sha256,r.sha256);
    eq("admission.status:"+k,q.status,k==="third"?"GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION":"ACCEPTED_REPAIRED_FOURTEEN_ORIGINAL_THREE_STAGE_NATIVE");
  }
  const required=[
    "have hindex : L - 1 - i = L - (i + 1)",
    "have hSelected : columnSum d L (W - 1) = 7",
    "exact hs.symm.trans hUone",
    "first_departure (columnSum p W) (columnSum d L) W L 15 (W - 1)",
    "(V W j base delta : Nat)",
    "(columnSum p W j = 0 ∨ columnSum p W j = 9)",
    "NineFrame P U W L (i + 1) (9 - base) d",
    "base ≤ U i + 1",
    "induction gap with",
    "matched_exit_scalar",
    "hUR.symm hEmitU hTR.symm hEmitT hRR hEmitR"
  ];
  for(const t of required)check("source.structural_join:"+t,source.includes(t));
  for(const [key,value]of Object.entries(scope.operations))eq("operations.zero:"+key,value,0);
  eq("scope.independent_review_pending",scope.independent_source_review,null);
  eq("scope.native_pending",scope.native_acceptance,null);
  eq("scope.object_absent",scope.new_object,null);
  const failed=checks.filter(x=>!x.pass);
  return {schema:1,status:failed.length?"FAIL_AUTHOR_DATA":"PASS_AUTHOR_DATA_SOURCE_ONLY",check_count:checks.length,failed,checks,qualification:"Pure byte/type/import/API/provenance DATA checks only. This is not a Lean proof run or independent source review."};
}
return {verifyFirstDeparturePacket};
})()