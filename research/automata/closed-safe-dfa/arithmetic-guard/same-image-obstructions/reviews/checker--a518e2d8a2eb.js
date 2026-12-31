function checkSharedImagePacket(c,H){
 const checks=[],test=(name,pass)=>checks.push({name,pass:pass===true}),eq=H.equal;
 const imports=s=>s.split("\n").filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).trim().split(/\s+/));
 const mods=new Map(c.closure.modules.map(x=>[x.module,x])),positions=new Map(c.closure.graph.topological_order.map((x,i)=>[x,i]));
 const targets=new Map(c.guard11.build_order.map(x=>[x.module,x])),cache=new Map(c.cache.restored_rows.map(x=>[x.module,x]));
 test("32 exact modules",mods.size===32&&c.closure.counts.whole_modules===32);
 test("27 accepted and three pending parents",c.closure.current_accepted_provider_rows.length===27&&c.closure.pending_guard11_prerequisites.length===3);
 for(const row of c.closure.modules){
  test("whole source "+row.module,eq(H.textPin(row.source_text),row.source));
  test("literal imports "+row.module,eq(imports(row.source_text),row.imports));
  test("dependency order "+row.module,row.imports.every(n=>n==="Std"||n==="Lean"||positions.get(n)<positions.get(row.module)));
 }
 for(const row of c.closure.current_accepted_provider_rows){
  const old=cache.get(row.module);
  test("actual accepted identity "+row.module,old&&eq(old.source,row.source)&&eq(old.object,row.object));
  test("retained actual receipt record "+row.module,eq(old,row.actual_cache_record));
 }
 for(const row of c.closure.pending_guard11_prerequisites){
  const target=targets.get(row.module);
  test("exact selected pending identity "+row.module,target&&eq(target.source,row.source)&&eq(target.author_api,row.author_api)&&eq(target.independent_peer,row.source_peer));
  test("pending status unpromoted "+row.module,row.status==="SELECTED_GUARD11_NATIVE_OUTCOME_UNOBSERVED");
 }
 test("accepted source evidence authority",c.poolReview.open_findings===0&&c.poolReview.checks.every(x=>x.pass===true)&&c.poolReview.qualified_pool.objects===34);
 test("own source totals",c.subjects.length===2&&c.subjects.reduce((s,x)=>s+x.source.bytes,0)===6276);
 for(const s of c.subjects){
  test("own exact source "+s.module,eq(H.textPin(s.source_text),s.source));
  test("own whole source in closure "+s.module,mods.get(s.module).source_text===s.source_text);
  test("no forbidden proof shortcut "+s.module,!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(s.source_text));
  test("only reviewed own theorem declarations "+s.module,(s.source_text.match(/^theorem /gm)||[]).length===s.declarations.length);
  test("public audit order "+s.module,eq(s.source_text.split("\n").filter(x=>x.startsWith("#print axioms ")),s.ordered_audits.map(x=>x.command)));
  const d=s.public_type_audit;
  test("whole driver "+s.module,eq(H.textPin(d.source_text),d.source)&&imports(d.source_text).length===1&&imports(d.source_text)[0]===s.module);
  test("five complete driver scopes "+s.module,d.source_text.includes("noncomputable section")&&d.source_text.includes("namespace "+d.module)&&(d.source_text.match(/^example\b/gm)||[]).length===s.declarations.length);
  test("exact driver audits "+s.module,eq(d.source_text.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14).trim()),s.declarations.map(x=>x.qualified_name)));
  for(const row of s.declarations){
   test("complete own body "+row.qualified_name,s.source_text.slice(row.source_start_utf16,row.source_end_utf16)===row.full_declaration&&eq(H.textPin(row.full_header),row.header_identity)&&eq(H.textPin(row.full_declaration),row.declaration_identity));
   const example=d.examples.find(x=>x.declaration===row.qualified_name);
   test("complete public type "+row.qualified_name,example&&example.complete_type===row.full_header&&d.source_text.includes(example.example)&&example.example.startsWith(row.full_header.replace(/^theorem \w+/,"example")));
  }
 }
 for(const row of c.contracts.contracts){
  const mod=mods.get(row.module);
  test("exact imported declaration "+row.qualified_name,mod&&eq(mod.source,row.source)&&mod.source_text.slice(row.source_start_utf16,row.source_end_utf16)===row.full_declaration);
  test("complete imported type "+row.qualified_name,row.full_declaration.startsWith(row.full_header)&&eq(H.textPin(row.full_header),row.header_identity)&&eq(H.textPin(row.full_declaration),row.declaration_identity));
 }
 test("22 exact direct contracts",c.contracts.contracts.length===22);
 const core=c.contracts.contracts.find(x=>x.name==="ready_step_accepted"),bad=c.contracts.contracts.find(x=>x.name==="badChain_rejected");
 test("reused actual Core theorem types",core.module==="P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"&&bad.module===core.module&&core.source.git_blob==="e2f8778a589af0f6ff302d2490cbb5a00c8d3ade");
 const generic=c.subjects[0].source_text,canonical=c.subjects[1].source_text;
 test("generic accepted first image only",generic.includes("exact ready_step_accepted M hc hr ha")&&generic.includes("(badChain_rejected M hc hs (stepWord z) ws hbad)"));
 test("same predecessor Ready and accepted projections",canonical.includes("old.source_ready himage old.source_accepted")&&canonical.includes("provenance_canonical_middle M v m w old hG"));
 test("same parent witnesses retained",canonical.includes("⟨K, P, hcP, hsP, hseedP, hP, hgood, hentry⟩")&&canonical.includes("⟨w, old, hparity, ?_⟩"));
 test("accepted comparison predecessor not asserted",!canonical.includes("M.accepts (canonicalPredecessor")&&!generic.includes("(hz : Ready z)"));
 test("original addition exact",c.sourceInverse.operations.length===2&&c.sourceInverse.operations.every(op=>{const s=c.subjects.find(x=>x.module===op.module);return op.before_text===""&&eq(H.textPin(op.before_text),op.before)&&eq(H.textPin(op.after_text),op.after)&&op.after_text===s.source_text&&eq(op.after,s.source);}));
 test("driver additions exact",c.driverInverse.operations.length===2&&c.driverInverse.operations.every(op=>{const s=c.subjects.find(x=>x.public_type_audit.module===op.module);return op.before===null&&op.before_text===""&&op.after_text===s.public_type_audit.source_text&&eq(H.textPin(op.after_text),op.after);}));
 test("existing graph preserved without unrelated source",c.closure.graph.missing.length===0&&c.closure.graph.cycles.length===0&&c.closure.counts.project_edges===43&&c.closure.counts.sdk_edges===1);
 test("generic dependency scope",c.closure.per_subject_closure[0].count===8&&c.closure.per_subject_closure[1].count===32);
 return{schema:"P196_SHARED_FIRST_IMAGE_AUTHOR_CHECKS_V1",checks_count:checks.length,open_findings:checks.filter(x=>!x.pass).length,checks,Lean_source_execution:0,driver_execution:0,provider_execution:0,finite_search:0,endpoint_requests:0};
}