function auditResidual87SourcePacket(data, rendered, sources, own, called, references, H) {
  "use strict";
  const components={}, failures=[];
  function check(category,id,ok,detail) {
    const c=components[category]||(components[category]={checks:[],passed:0,failed:0});
    c.checks.push([id,!!ok]);if(ok)c.passed++;else{c.failed++;failures.push({category,id,detail});}
    return !!ok;
  }
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const nodeMap=new Map(data.nodes.map(n=>[n.id,n])), edgeMap=new Map(data.edges.map(e=>[e.id,e]));
  const roots=new Map(data.root_summaries.map(r=>[r.root,r]));
  const deadIds=new Set(rendered.dead_root_ids), liveIds=new Set(rendered.live_root_ids);
  const sourceMap=new Map(sources.map(s=>[s.module,s]));
  const allSource=new Map([...sources,...references].map(s=>[s.pin.git_blob,s]));
  const ownMap=new Map(own.map(a=>[a.name,a]));
  const ns="W20ScalarT240.Terminal22Selected16CodeOneThirdResidualThrough53";
  check("scope","complete",data.schema==="p196-code1-residual87-phase45-through53-result-v1"&&data.status==="COMPLETE");
  check("scope","counts",data.nodes.length===2118&&data.edges.length===3912&&data.root_summaries.length===87&&data.witnesses.length===716);
  check("scope","partition",deadIds.size===49&&liveIds.size===38&&[...deadIds].every(i=>!liveIds.has(i)));
  check("scope","unique_ids",nodeMap.size===2118&&edgeMap.size===3912&&roots.size===87);
  const outgoing=new Map(), incoming=new Map();
  for(const e of data.edges) {
    const n=nodeMap.get(e.source_id),t=e.target_id===null?null:nodeMap.get(e.target_id);
    check("branches",e.id+"/source",!!n&&n.phase===e.phase&&e.phase>=45&&e.phase<53&&(e.eta===0||e.eta===1));
    check("branches",e.id+"/contexts",!!n&&eq(e.source_context_ids,n.context_ids));
    check("branches",e.id+"/acceptance",(e.target_id!==null)===(e.partial_edge.value&&e.target_guard.value));
    if(e.target_id!==null) {
      check("branches",e.id+"/target",!!t&&t.phase===e.phase+1&&eq(t.prefix,e.destination));
      check("branches",e.id+"/carried",!!t&&eq(e.carried_context_ids,n.context_ids)&&e.carried_context_ids.every(c=>t.context_ids.includes(c)));
      const set=incoming.get(e.target_id)||new Set();for(const c of e.carried_context_ids)set.add(c);incoming.set(e.target_id,set);
      check("branches",e.id+"/dead_closure",!n.context_ids.some(c=>deadIds.has(c))||t.context_ids.some(c=>deadIds.has(c)));
    } else check("branches",e.id+"/no_carried",e.carried_context_ids.length===0);
    const out=outgoing.get(e.source_id)||[];out.push(e);outgoing.set(e.source_id,out);
  }
  for(const n of data.nodes) {
    const es=outgoing.get(n.id)||[];
    check("nodes",n.id+"/depth",n.prefix.length===13-Math.floor((n.phase-21)/4));
    check("nodes",n.id+"/literal_domain",n.prefix.every(x=>Number.isSafeInteger(x)&&x>=0&&x<19));
    check("nodes",n.id+"/context_domain",new Set(n.context_ids).size===n.context_ids.length&&n.context_ids.every(i=>Number.isInteger(i)&&i>=0&&i<87));
    check("nodes",n.id+"/both_bits",n.phase===53?es.length===0:es.length===2&&new Set(es.map(e=>e.eta)).size===2);
    if(n.phase>45)check("nodes",n.id+"/incoming_union",eq([...(incoming.get(n.id)||[])].sort((a,b)=>a-b),n.context_ids));
  }
  for(let i=0;i<87;i++) {
    const r=roots.get(i),n=nodeMap.get(i),c=data.context_table[i];
    const ts=data.nodes.filter(n=>n.phase===53&&n.context_ids.includes(i)).map(n=>n.id);
    check("roots",i+"/identity",r&&n&&c&&r.root===i&&c.id===i&&c.root===i&&n.phase===45&&eq(r.prefix,n.prefix)&&eq(c.prefix,n.prefix)&&eq(n.context_ids,[i]));
    check("roots",i+"/source",c.code===1&&c.source_data==="c65b8ec893b2e787c1e57de5613f88edc64cd482"&&c.query_index===r.query_index);
    check("roots",i+"/terminal_join",eq(ts,r.terminal_ids));
    check("roots",i+"/saved_status",ts.length===0?(deadIds.has(i)&&r.status==="DEAD_BY53"):(liveIds.has(i)&&r.status==="SURVIVES_THROUGH53"));
  }
  const witnessKeys=new Set();
  for(let wi=0;wi<data.witnesses.length;wi++) {
    const w=data.witnesses[wi],r=roots.get(w.root);
    check("witnesses",wi+"/context",!!r&&w.context_id===w.root&&liveIds.has(w.root)&&w.code===1&&w.query_index===r.query_index&&w.source_data==="c65b8ec893b2e787c1e57de5613f88edc64cd482");
    check("witnesses",wi+"/length",w.edge_ids.length===8);let id=w.root;
    for(let j=0;j<w.edge_ids.length;j++){
      const e=edgeMap.get(w.edge_ids[j]);
      check("witnesses",wi+"/link"+j,!!e&&e.phase===45+j&&e.source_id===id&&e.target_id!==null&&e.carried_context_ids.includes(w.context_id));
      if(e)id=e.target_id;
    }
    check("witnesses",wi+"/endpoint",id===w.terminal_id&&nodeMap.has(id)&&eq(nodeMap.get(id).prefix,w.terminal_prefix));
    const k=w.root+"/"+id;check("witnesses",wi+"/unique",!witnessKeys.has(k));witnessKeys.add(k);
  }
  for(const r of roots.values())for(const id of r.terminal_ids)check("witnesses","all/"+r.root+"/"+id,witnessKeys.has(r.root+"/"+id));
  check("witnesses","exact_retention",eq(rendered.original_witnesses,data.witnesses));
  const cmp=(a,b)=>{for(let j=0;j<a.length&&j<b.length;j++)if(a[j]!==b[j])return a[j]-b[j];return a.length-b.length;};
  const literal=a=>JSON.parse(a.body.trim());
  function treeRows(body) {
    let p=0;const ws=()=>{while(p<body.length&&/\s/.test(body[p]))p++;};
    function read(){
      ws();if(body.startsWith(".empty",p)){p+=6;return [];}
      if(body[p]!=="(")throw Error("tree expected ( at "+p);p++;ws();
      if(!body.startsWith(".node",p))throw Error("tree expected node at "+p);p+=5;
      const left=read();ws();if(body[p]!=="[")throw Error("tree expected list at "+p);
      const start=p;while(p<body.length&&body[p]!=="]")p++;if(p>=body.length)throw Error("tree missing ]");
      p++;const q=JSON.parse(body.slice(start,p));const right=read();ws();
      if(body[p]!==")")throw Error("tree expected ) at "+p);p++;
      return [...left,q,...right];
    }
    const rows=read();ws();if(p!==body.length)throw Error("tree trailing "+p);return rows;
  }
  for(const l of rendered.layers) {
    const original=data.layers.find(v=>v.phase===l.phase);
    const full=original.node_ids.map(id=>nodeMap.get(id));
    const dr=full.filter(n=>n.context_ids.some(i=>deadIds.has(i)));
    check("layers",l.phase+"/ids",eq(l.full_node_ids,original.node_ids)&&eq(l.dead_node_ids,dr.map(n=>n.id)));
    check("layers",l.phase+"/full",eq(l.full_rows,full.map(n=>n.prefix).sort(cmp)));
    check("layers",l.phase+"/dead",eq(l.dead_rows,dr.map(n=>n.prefix).sort(cmp)));
    for(const f of ["full","dead"]) {
      const rows=l[f+"_rows"],at=ownMap.get(f+"At"+l.phase),tree=ownMap.get(f+"Tree"+l.phase),forest=ownMap.get(f+"Forest"+l.phase),mem=ownMap.get(f+"_members"+l.phase);
      check("literals",f+l.phase+"/rows",eq(literal(at),rows));
      check("literals",f+l.phase+"/tree",eq(treeRows(tree.body),rows));
      check("literals",f+l.phase+"/forest",forest.body.trim()===".leaf "+f+"Tree"+l.phase);
      check("literals",f+l.phase+"/rfl",mem.body.trim()==="by\n  rfl");
      let prior=null;for(let i=0;i<rows.length;i++){
        const key=rows[i].reduce((a,x)=>19n*a+BigInt(x),0n);
        check("literals",f+l.phase+"/ordered/"+i,prior===null||prior<key);prior=key;
      }
    }
  }
  check("literals","initial45",eq(literal(ownMap.get("initial45")),data.root_summaries.map(r=>r.prefix)));
  check("literals","live45",eq(literal(ownMap.get("live45")),data.root_summaries.filter(r=>liveIds.has(r.root)).map(r=>r.prefix)));
  check("literals","terminal53",rendered.layers[8].full_rows.length===162&&rendered.layers[8].dead_rows.length===0);
  function appendExpr(xs){return xs.length===1?xs[0]:"("+xs[0]+" ++ "+appendExpr(xs.slice(1))+")";}
  for(const p of rendered.partitions) {
    const d=ownMap.get(p.definition),t=ownMap.get(p.theorem);
    const id=p.family+"/"+p.phase+"/"+p.index;
    check("partitions",id+"/bounded",p.rows.length>0&&p.rows.length<=16&&p.maximum_rows===16);
    check("partitions",id+"/literal",eq(literal(d),p.rows));
    check("partitions",id+"/full_claim",t.type.trim()==="theorem "+p.theorem+" :\n    forestStepClaim "+p.phase+" "+p.definition+" "+p.family+"Forest"+(p.phase+1)+" (guard "+(p.phase+1)+")");
    check("partitions",id+"/kernel",t.body.trim()==="by\n  unfold forestStepClaim\n  decide +kernel");
    const layer=rendered.layers.find(l=>l.phase===p.phase);
    check("partitions",id+"/slice",eq(p.rows,layer[p.family+"_rows"].slice(p.start,p.start+16)));
  }
  for(let s=45;s<53;s++)for(const f of ["full","dead"]) {
    const ps=rendered.partitions.filter(p=>p.phase===s&&p.family===f);
    const a=ownMap.get(f+"Step"+s),rows=rendered.layers.find(l=>l.phase===s)[f+"_rows"];
    check("assembly",f+s+"/cover",eq(ps.flatMap(p=>p.rows),rows)&&ps.every((p,i)=>p.index===i&&p.start===16*i));
    check("assembly",f+s+"/claim",a.type.trim()==="theorem "+f+"Step"+s+" :\n    forestStepClaim "+s+" "+f+"At"+s+" "+f+"Forest"+(s+1)+" (guard "+(s+1)+")");
    if(ps.length>1) {
      check("assembly",f+s+"/association",a.body.includes("change forestStepClaim "+s+" "+appendExpr(ps.map(p=>p.definition))+" "+f+"Forest"+(s+1)+" (guard "+(s+1)+")"));
      const used=[...a.body.matchAll(/(?:full|dead)PartStep\d+_\d+/g)].map(m=>m[0]);
      check("assembly",f+s+"/all_part_proofs",eq(used,ps.map(p=>p.theorem)));
      check("assembly",f+s+"/append_sources",(a.body.match(/PrefixTreeForest\.append_sources/g)||[]).length===ps.length-1);
    } else check("assembly",f+s+"/single",ps.length===1&&a.body.trim()==="by\n  exact "+ps[0].theorem);
  }
  for(const a of [...own,...called]) {
    const d=allSource.get(a.source.git_blob),id=a.qualified_name;
    check("api",id+"/source",!!d&&eq(H.pin(d.text),a.source));
    check("api",id+"/split",a.type+a.separator+a.body===a.full);
    check("api",id+"/full_pin",eq(H.pin(a.full),a.full_pin));
    check("api",id+"/type_pin",eq(H.pin(a.type),a.type_pin));
    check("api",id+"/body_pin",eq(H.pin(a.body),a.body_pin));
    if(d) {
      const bytes=H.utf8(d.text).slice(a.start_byte,a.end_byte),full=H.utf8(a.full);
      check("api",id+"/byte_interval",bytes.length===full.length&&bytes.every((x,i)=>x===full[i]));
      check("api",id+"/physical_module",d.module===a.module);
      check("api",id+"/physical_path",d.path===a.source_file);
    }
  }
  let printCount=0;
  const ownByModule=new Map();for(const a of own){const list=ownByModule.get(a.module)||[];list.push(a);ownByModule.set(a.module,list);}
  const importMap=new Map([...sources,...references].map(d=>[d.module,d]));
  for(const d of sources) {
    const id=d.module,apis=ownByModule.get(id)||[];
    check("sources",id+"/pin",eq(H.pin(d.text),d.pin));
    check("sources",id+"/remote",d.remote_readback===true);
    const parsed=[...d.text.matchAll(/^(?:(?:private|protected|noncomputable)\s+)?(?:def|abbrev|theorem|lemma|inductive|structure)\s+([^\s(:]+)/gm)].map(m=>m[1]);
    check("sources",id+"/whole_declarations",eq(parsed,apis.map(a=>a.name)));
    const prints=[...d.text.matchAll(/^#print axioms ([^\s]+)/gm)].map(m=>m[1]);printCount+=prints.length;
    check("sources",id+"/print_ownership",prints.every(p=>apis.some(a=>p===a.name||p===a.qualified_name)));
    const imports=[...d.text.matchAll(/^import ([^\s]+)/gm)].map(m=>m[1]);
    check("sources",id+"/direct_import_sources",imports.every(m=>importMap.has(m)),imports.filter(m=>!importMap.has(m)));
    const body=d.text.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
    check("sources",id+"/no_new_axioms",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(body));
    check("sources",id+"/controlled_options",body.includes("set_option autoImplicit false")&&body.includes("set_option Elab.async false"));
  }
  check("scope","all_sources",sources.length===21&&own.length===504&&called.length===54&&printCount===250&&rendered.partitions.length===197);
  const findCall=(q)=>called.find(a=>a.qualified_name===q);
  const fc=findCall("W20ScalarT240.PrefixTreeForest.forestStepClaim");
  check("contracts","both_Fin2",fc.full.includes("∀ c : Fin 2"));
  check("contracts","full_partial_edge",fc.full.includes("partialEdgeB s q ((partialRaw s q c.val).drop (advance s)) c.val = true →"));
  check("contracts","full_guard",fc.full.includes("guard ((partialRaw s q c.val).drop (advance s)) = true →"));
  check("contracts","actual_bound52",findCall("W20ScalarT240.PrefixTreeForest.caps_forest_forward_mem").full.includes("(hs : s ≤ 52)"));
  check("contracts","phase53_guard",findCall("W20ScalarT240.Terminal22TenOneTwoSevenCut.targetGuard").full.includes("pairDomain")&&ownMap.get("caps_guards46_to53").type.includes("s≤53"));
  const act=sources.find(d=>d.module.endsWith("Through53Actual"));
  const context=sources.find(d=>d.module.endsWith("Through53Context"));
  const depths=[7,7,7,7,6,6,6,6,5];
  const common="(width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)";
  for(const name of ["caps_full_from45_to53","caps_dead45_excluded","caps_initial45_cover","caps_residual45_cover","caps_full45_cover"]) {
    const a=ownMap.get(name);
    check("actual",name+"/same_caps",a.type.includes(common)&&a.type.includes("(hb : b=0 ∨ b=80 ∨ b=160)")&&a.type.includes("(hw15 : 15≤width)"));
    check("actual",name+"/guards",a.type.includes("(h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])")&&a.type.includes("(h36 : (rows.getD (b+36) []).getD 4 0=13)"));
  }
  for(const f of ["full","dead"]) {
    const name=f==="full"?"caps_full_from45_to53":"caps_dead45_excluded",a=ownMap.get(name);
    const calls=[...a.body.matchAll(/caps_forest_forward_mem width rows hc b hb (\d+) \(by decide\)\s+(\d+) \(by decide\) \(by omega\) ([^\s]+) ([^\s]+) \(guard (\d+)\)/g)];
    check("actual",f+"/eight_calls",calls.length===8);
    calls.forEach((m,j)=>{
      const s=45+j;
      check("actual",f+"/call"+s,Number(m[1])===s&&Number(m[2])===depths[j]&&m[3]===f+"At"+s&&m[4]===f+"Forest"+(s+1)&&Number(m[5])===s+1);
      check("actual",f+"/target"+s,a.body.includes("(rows.getD (b+"+(s+1)+") []).take "+depths[j+1]+"∈"+f+"At"+(s+1)));
    });
  }
  check("actual","dead_empty53",ownMap.get("caps_dead45_excluded").body.includes("simpa only [dead_empty53,List.not_mem_nil] using h53"));
  check("actual","root_partition_consumed",ownMap.get("caps_initial45_cover").body.includes("List.all_eq_true.mp initial_partition _ hentry")&&ownMap.get("caps_initial45_cover").body.includes("caps_dead45_excluded width rows hc b hb hw15 h27 h36 hdead"));
  check("actual","same_guard53",act.text.includes("(hg 53 (by decide) (by decide)) fullStep52")&&act.text.includes("(hg 53 (by decide) (by decide)) deadStep52"));
  check("actual","residual_literal_eq",eq(literal(ownMap.get("initial45")),literal(findCall("W20ScalarT240.Terminal22Selected16CodeOneThirdPhase45Residual.residualAt45"))));
  check("actual","derived_h27",ownMap.get("caps_head27_cover").body.includes("congrArg (fun q : List Nat => q.take 7) hhead"));
  check("actual","derived_h36",ownMap.get("caps_head27_cover").body.includes("caps_head27_fifth36\n    width rows hc b hb (by omega) hhead"));
  const cc=ownMap.get("caps_gate_filtered_code_one_cover");
  check("actual","Fresh_retained",cc.type.includes("PrefixTreeMembership.members (Terminal22Selected16Fresh.forcedTree 22 1) ∨")&&cc.body.includes("exact Or.inl hFresh"));
  check("actual","same_packed_code",cc.type.includes("highCarry (b+22) (rows.getD (b+22) []) 12+")&&cc.type.includes("2*highCarry (b+23) (rows.getD (b+23) []) 12+")&&cc.type.includes("4*highCarry (b+24) (rows.getD (b+24) []) 12"));
  check("actual","physical_guard_import",sources[0].text.includes("import P196.W20ScalarT240.Terminal22Selected16ShorterGuardSupport\n")&&!sources[0].text.includes("import P196.W20ScalarT240.ShorterGuardSupport\n"));
  check("actual","no_global_false",!ownMap.get("caps_gate_filtered_code_one_cover").type.includes(": False"));
  const totals=Object.values(components).reduce((a,c)=>({checks:a.checks+c.checks.length,passed:a.passed+c.passed,failed:a.failed+c.failed}),{checks:0,passed:0,failed:0});
  return {schema:"p196-residual87-through53-source-data-static-comparison-v1",status:failures.length?"BLOCKED":"PASS_SOURCE_AND_SAVED_DATA_ONLY",totals,components,failures,counts:{sources:sources.length,own:own.length,called:called.length,prints:printCount,partitions:rendered.partitions.length,full_rows:2118,dead_rows:1055,witnesses:716},limitations:["Saved edge and guard flags are only joined; no primitive predicate was reevaluated.","Closed finite implications remain uncompiled Lean source.","No claim of exclusion for the 38 surviving entries or beyond phase53.","Prior native/payload qualifications are unchanged."],invocations:{query:0,renderer:0,transition:0,guard:0,compiler:0,host:0,original_artifact:0}};
}
