function checkRemaining97Artifacts(bundle, H) {
  "use strict";
  const checks = [];
  const yes = (id, ok, detail = null) => { checks.push({id, pass:!!ok, detail}); if (!ok) throw Object.assign(new Error(id), {checks}); };
  const eq = (x,y) => JSON.stringify(x) === JSON.stringify(y);
  const pinEq = (x,y) => x.git_blob===y.git_blob && x.bytes===y.bytes && x.sha256===y.sha256;
  const files = new Map(bundle.files.map(f=>[f.path,f]));
  const lean = bundle.files.filter(f=>f.kind==="lean_source");
  const byModule = new Map(lean.map(f=>[f.module,f]));
  const api = bundle.api;
  const records = new Map(api.records.map(r=>[r.name,r]));
  const allDefs = new Map(api.records.filter(r=>r.kind==="def").map(r=>[r.name,r]));
  const original = JSON.parse(bundle.originalResultText);
  const bindings = bundle.bindings;
  yes("fixed_source_count",lean.length===36);
  yes("fixed_record_count",api.records.length===636);
  yes("unique_generated_paths",files.size===bundle.files.length);
  yes("unique_generated_modules",byModule.size===lean.length);
  yes("original_whole_identity",pinEq(H.pin(bundle.originalResultText),bundle.originalResultPin));
  yes("complete_adopted_original",original.status==="COMPLETE" && bundle.emissionReceipt.post_retention_checked===true);
  const known = new Set(bundle.nativeCone.rows.map(r=>r.module));
  for (const f of lean) known.add(f.module);
  known.add("Std");
  const imports = new Map();
  let prints = 0, declarationCount = 0, finiteParts = 0, windowParts = 0;
  for (const f of bundle.files) yes("file_pin:"+f.path,pinEq(H.pin(f.text),f.pin));
  for (const f of lean) {
    yes("file_size:"+f.module,f.pin.bytes<=262144);
    yes("no_admissions:"+f.module,!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|opaque|constant)\s/m.test(f.text));
    const im = [...f.text.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
    imports.set(f.module,im);
    for(const m of im) yes("import_available:"+f.module+":"+m,known.has(m));
    const declarations=[...f.text.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
    const own=api.records.filter(r=>r.source_file===f.path);
    yes("complete_declarations:"+f.module,eq(declarations,own.map(r=>r.name)));
    declarationCount+=declarations.length;
    const ps=[...f.text.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
    prints+=ps.length;
    for(const p of ps) yes("print_own:"+f.module+":"+p,own.some(r=>r.name===p && r.kind==="theorem"));
    yes("settings:"+f.module,f.text.includes("set_option autoImplicit false")&&f.text.includes("set_option maxHeartbeats 8000000"));
    if (/Step\d+Parts/.test(f.module)) {
      yes("step_part_unfold:"+f.module,own.every(r=>r.kind==="theorem"&&r.body.includes("unfold forestStepClaim")&&r.body.includes("decide +kernel")));
      yes("step_module_bound:"+f.module,own.length<=32);
      finiteParts+=own.length;
    }
    if (/Window(?:Dead|Live)Parts/.test(f.module)) {
      yes("window_part_unfold:"+f.module,own.every(r=>r.kind==="theorem"&&r.body.includes("unfold windowClaim")&&r.body.includes("decide +kernel")));
      yes("window_module_bound:"+f.module,own.length<=32);
      windowParts+=own.length;
    }
  }
  yes("complete_declaration_total",declarationCount===636);
  const seen=new Set(),active=new Set();
  function visit(m){if(seen.has(m)||!byModule.has(m))return;yes("import_acyclic:"+m,!active.has(m));active.add(m);for(const d of imports.get(m)||[])visit(d);active.delete(m);seen.add(m);}
  for(const m of byModule.keys())visit(m);
  for(const r of api.records) {
    const f=files.get(r.source_file);
    yes("api_source:"+r.name,!!f && pinEq(f.pin,r.source));
    yes("api_reconstruction:"+r.name,r.type+r.separator+r.body===r.full);
    yes("api_full_pin:"+r.name,pinEq(H.pin(r.full),r.full_pin));
    yes("api_type_pin:"+r.name,pinEq(H.pin(r.type),r.type_pin));
    yes("api_body_pin:"+r.name,pinEq(H.pin(r.body),r.body_pin));
    const raw=H.utf8(f.text), frag=H.utf8(r.full);
    const got=raw.slice(r.span.start_byte,r.span.end_byte);
    yes("api_exact_span:"+r.name,got.length===frag.length&&got.every((n,i)=>n===frag[i]));
  }
  const memo=new Map(), resolving=new Set();
  function tokens(text) {
    const out=[];let at=0;
    const re=/\s+|\.node|\.empty|\.leaf|\.join|\+\+|[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[()[\],]/y;
    while(at<text.length){re.lastIndex=at;const m=re.exec(text);if(!m)throw new Error("literal token at "+at+" "+text.slice(at,at+30));at=re.lastIndex;if(!/^\s+$/.test(m[0]))out.push(m[0]);}
    return out;
  }
  function literal(name) {
    if(memo.has(name))return memo.get(name);
    if(resolving.has(name))throw new Error("literal cycle "+name);
    const d=allDefs.get(name);if(!d)throw new Error("missing literal "+name);
    resolving.add(name);const ts=tokens(d.body), state={i:0};
    function expect(t){if(ts[state.i++]!==t)throw new Error("literal delimiter "+name+" "+t);}
    function atom(){
      const t=ts[state.i++];
      if(t==="("){const v=expr();expect(")");return v;}
      if(t==="["){const xs=[];if(ts[state.i]!=="]"){for(;;){xs.push(expr());if(ts[state.i]!==",")break;state.i++;}}expect("]");return xs;}
      if(t===".empty")return [];
      if(t===".node"){const l=atom(),q=atom(),r=atom();return l.concat([q],r);}
      if(t===".leaf")return atom();
      if(t===".join"){const l=atom(),r=atom();return l.concat(r);}
      if(t==="forestMembers")return atom();
      if(/^[0-9]+$/.test(t||""))return Number(t);
      if(/^[A-Za-z_][A-Za-z_0-9]*$/.test(t||""))return literal(t);
      throw new Error("literal atom "+name+" "+t);
    }
    function expr(){let v=atom();while(ts[state.i]==="++"){state.i++;v=v.concat(atom());}return v;}
    const out=expr();if(state.i!==ts.length)throw new Error("unconsumed literal "+name);
    resolving.delete(name);memo.set(name,out);return out;
  }
  const rowKey=q=>JSON.stringify(q);
  const sorted=xs=>xs.slice().sort((a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++){if(a[i]!==b[i])return a[i]-b[i];}return a.length-b.length;});
  const unique=xs=>[...new Map(xs.map(q=>[rowKey(q),q])).values()];
  const deadIds=original.root_summaries.filter(r=>r.status==="DEAD_BY69").map(r=>r.root);
  const liveIds=original.root_summaries.filter(r=>r.status==="SURVIVES_THROUGH69").map(r=>r.root);
  yes("dead90",deadIds.length===90);
  yes("live7_exact",eq(liveIds,[74,75,79,80,93,94,95]));
  yes("source_order",eq(literal("srcs53"),original.root_context_groups.map(r=>r.prefix)));
  yes("dead_rows",eq(literal("dead53"),deadIds.map(i=>original.root_summaries[i].prefix)));
  yes("surviving_rows",eq(literal("surviving53"),liveIds.map(i=>original.root_summaries[i].prefix)));
  const dset=new Set(deadIds);
  yes("binding_dead_ids",eq(bindings.initial.dead_root_ids,deadIds));
  yes("binding_live_ids",eq(bindings.initial.surviving_root_ids,liveIds));
  yes("all_parent_contexts",eq(bindings.initial.context_table,original.context_table)&&original.context_table.length===1029);
  yes("exact_root_context_groups",eq(bindings.initial.root_context_groups,original.root_context_groups));
  yes("all_saved_witnesses",eq(bindings.complete_saved_witnesses,original.witnesses)&&original.witnesses.length===7);
  yes("witness_parent_count",original.witnesses.reduce((s,w)=>s+w.parent_incidence_ids.length,0)===72);
  const phaseSummary=[];
  for(let s=57;s<=69;s++){
    const nodes=original.nodes.filter(n=>n.phase===s);
    const expectedFull=sorted(unique(nodes.map(n=>n.prefix)));
    const expectedDead=sorted(unique(nodes.filter(n=>n.root_ids.some(r=>dset.has(r))).map(n=>n.prefix)));
    const ds=new Set(expectedDead.map(rowKey));
    const expectedExtra=expectedFull.filter(q=>!ds.has(rowKey(q)));
    const fd=literal("deadAt"+s),fe=literal("extraAt"+s),ff=literal("fullAt"+s);
    yes("dead_physical_rows:"+s,eq(fd,expectedDead));
    yes("extra_physical_rows:"+s,eq(fe,expectedExtra));
    yes("full_physical_rows:"+s,eq(sorted(ff),expectedFull));
    yes("phase_deduplication:"+s,unique(ff).length===ff.length);
    yes("phase_depth:"+s,ff.every(q=>q.length===13-Math.floor((s-21)/4)&&q.every(x=>Number.isInteger(x)&&x>=0&&x<=18)));
    const b=bindings.phases.find(x=>x.phase===s);
    yes("phase_count_binding:"+s,b.dead_rows===fd.length&&b.extra_rows===fe.length);
    phaseSummary.push({phase:s,dead:fd.length,extra:fe.length,full:ff.length});
  }
  yes("dead69_empty_literal",eq(literal("deadAt69"),[]));
  yes("full69_one_literal",eq(literal("fullAt69"),[[12]]));
  for(const [name,d] of allDefs) {
    if(/Tree(?:_|$)/.test(name)&&/: PrefixTree\s*$/.test(d.type)){
      const qs=literal(name);
      yes("tree_part_size:"+name,qs.length<=16);
      yes("tree_order:"+name,eq(qs,sorted(qs)));
    }
    if(d.visibility==="private"&&/: Forest\s*$/.test(d.type))yes("forest_local_constructor_bound:"+name,[...d.body.matchAll(/\.(?:join|leaf)\b/g)].length<=31);
  }
  for(const cls of ["dead","live"])for(const p of bindings.initial.parts[cls]){
    yes("window_source_part:"+p.name,eq(literal(p.name),p.root_ids.map(i=>original.root_summaries[i].prefix))&&p.root_ids.length<=2);
    const name=p.name.replace("SourcePart","WindowPart");
    const r=records.get(name);yes("window_part_exists:"+name,!!r);
    yes("window_part_target:"+name,r.type.includes("windowClaim "+p.name+" "+(cls==="dead"?"deadForest57":"fullForest57")));
  }
  for(const p of bindings.step_parts){
    const r=records.get(p.theorem);yes("step_binding:"+p.theorem,!!r&&r.type.includes("forestStepClaim "+p.phase+" "+p.source_part+" "+p.destination+" (LatePrefixTransport.headGuard "+(p.phase+1)+")"));
    yes("step_rows_bound:"+p.theorem,literal(p.source_part).length<=16);
    const rows=literal(p.source_part),nodes=p.node_ids.map(i=>original.nodes[i]);
    yes("step_exact_node_rows:"+p.theorem,eq(sorted(unique(nodes.map(n=>n.prefix))),sorted(rows))&&nodes.every(n=>n.phase===p.phase));
  }
  for(const b of bindings.physical_literal_bindings){
    const nodes=b.node_ids.map(i=>original.nodes[i]);
    yes("row_binding:"+b.phase+":"+rowKey(b.prefix),nodes.length>0&&nodes.every(n=>n.phase===b.phase&&eq(n.prefix,b.prefix)));
    yes("row_part:"+b.phase+":"+rowKey(b.prefix),literal(b.part).some(q=>eq(q,b.prefix)));
  }
  yes("early_context_nodes_exact",eq(bindings.early_window.nodes,original.nodes.filter(n=>n.phase<=56)));
  yes("early_context_guard_before_drop",bindings.early_window.history_forgotten_at===57);
  for(const b of bindings.early_window.edges){const e=original.edges[b.edge_id];yes("early_edge_binding:"+b.edge_id,e.source_id===b.source_id&&e.eta===b.eta&&e.physical_record_id===b.physical_record_id&&e.target_id===b.target_id&&eq(e.source_guard,b.source_guard));}
  const finite=lean.find(f=>/LateFinite\.lean\.txt$/.test(f.path)).text;
  yes("dead_certificate_explicit",finite.includes("def deadCertificate : Certificate dead53 where")&&finite.includes("firstWindow := windowDead")&&finite.includes("nextSteps := deadNextSteps"));
  yes("full_certificate_explicit",finite.includes("def fullCertificate : Certificate srcs53 where")&&finite.includes("firstWindow := windowFull")&&finite.includes("nextSteps := fullNextSteps"));
  for(let s=57;s<=68;s++){
    yes("dispatch_dead:"+s,records.get("deadNextSteps").body.includes("exact stepDead"+s));
    yes("dispatch_full:"+s,records.get("fullNextSteps").body.includes("exact stepFull"+s));
  }
  for(const name of ["caps_full_endpoint69","caps_dead53_excluded","caps_surviving53_cover","caps_retained_endpoint69","caps_retained_surviving53_cover"]){
    const r=records.get(name);yes("actual_premises:"+name,!!r&&r.type.includes("capsB width rows = true")&&r.type.includes("b = 0 ∨ b = 80 ∨ b = 160")&&r.type.includes("5 ≤ width")&&!/\bh27\b|\bh36\b|\bcode\b/.test(r.type));
  }
  yes("no_full97_exclusion",!records.has("caps_all97_excluded")&&!records.get("caps_full_endpoint69").type.includes(": False"));
  return {schema:"p196-remaining97-emitted-artifacts-comparison-v1",status:"SOURCE_LITERAL_API_CHECKS_PASS_NATIVE_PENDING",checks,
    counts:{checks:checks.length,failures:0,source_modules:lean.length,declarations:api.records.length,print_selectors:prints,window_parts:windowParts,step_parts:finiteParts,
      contextual_nodes:original.nodes.length,physical_literal_rows:bindings.physical_literal_bindings.length,dead_roots:90,surviving_roots:7,parent_incidences:1029,parent_witnesses:72},
    phases:phaseSummary,source_index:bundle.sourceIndexPin,generated_api:bundle.generatedApiPin,bindings:bundle.bindingPin,original_result:bundle.originalResultPin,
    interpretation:"Literal decoding and exact saved-data/source/API comparison only. No recurrence, physical/temporal guard evaluation, query, Lean proof evaluation or native invocation.",
    observer_only:true};
}
