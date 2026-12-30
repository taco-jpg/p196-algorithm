function compareCodeOneNew36Through45(data, rendered, sources, refs, api, H) {
  const checks=[];
  function check(id,ok,detail){checks.push({id,pass:!!ok,detail:detail===undefined?null:detail});if(!ok)throw Error(id);}
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const key=q=>JSON.stringify(q);
  const cmp=(a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
  const docs=new Map([...sources,...refs].map(d=>[d.pin.git_blob,d]));
  check("original_complete",data.status==="COMPLETE");
  check("original_counts",data.nodes.length===1221&&data.edges.length===2256&&data.witnesses.length===288);
  check("source_count",sources.length===22);
  check("own_called_counts",api.own.length===360&&api.called.length===52);
  for(const d of docs.values()){
    check("whole_source_pin:"+d.pin.git_blob,eq(H.pin(d.text),d.pin));
    check("whole_source_readback:"+d.pin.git_blob,!!(d.remote_readback||d.remote_full_readback));
  }
  for(const r of [...api.own,...api.called]){
    const d=docs.get(r.source.git_blob),p=d.text.indexOf(r.full);
    check("api_full_source_interval:"+r.qualified_name,p>=0&&
      H.utf8(d.text.slice(0,p)).length===r.start_byte&&H.utf8(d.text.slice(0,p+r.full.length)).length===r.end_byte);
    check("api_reconstruction:"+r.qualified_name,r.type+r.separator+r.body===r.full);
    check("api_full_pin:"+r.qualified_name,eq(H.pin(r.full),r.full_pin));
    check("api_type_pin:"+r.qualified_name,eq(H.pin(r.type),r.type_pin));
    check("api_body_pin:"+r.qualified_name,eq(H.pin(r.body),r.body_pin));
  }
  const own=new Map(api.own.map(r=>[r.name,r]));
  const ownNames=new Set(api.own.map(r=>r.qualified_name));
  check("own_unique",ownNames.size===360);
  const printNames=[];
  for(const d of sources){
    check("no_prohibited_proof_token:"+d.path,!/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom\s/m.test(d.text));
    check("same_namespace:"+d.path,d.text.includes("namespace W20ScalarT240.Terminal22Selected16CodeOneThirdThrough45\n"));
    for(const m of d.text.matchAll(/^#print axioms (\S+)/gm))printNames.push("W20ScalarT240.Terminal22Selected16CodeOneThirdThrough45."+m[1]);
  }
  check("all_prints_own",printNames.length===174&&printNames.every(n=>ownNames.has(n)));
  function rows(name){const r=own.get(name);check("row_definition:"+name,!!r&&/^def /.test(r.full));return JSON.parse(r.body.trim());}
  function treeRows(name){
    const r=own.get(name),s=r.body;let p=0;
    function ws(){while(/\s/.test(s[p]||"")&&p<s.length)p++;}
    function term(){
      ws();if(s[p]==="("){p++;const a=term();ws();if(s[p]!==")")throw Error("tree close "+name);p++;return a;}
      if(s.slice(p,p+6)===".empty"){p+=6;return [];}
      if(s.slice(p,p+5)!==".node")throw Error("tree token "+name+" "+p);
      p+=5;const l=term();ws();if(s[p]!=="[")throw Error("tree row "+name);
      const end=s.indexOf("]",p);if(end<0)throw Error("tree row close "+name);
      const row=JSON.parse(s.slice(p,end+1));p=end+1;const right=term();return [...l,row,...right];
    }
    const value=term();ws();check("tree_end:"+name,p===s.length);return value;
  }
  const nodes=new Map(data.nodes.map(n=>[n.id,n]));
  const edges=new Map(data.edges.map(e=>[e.id,e]));
  const out=new Map();
  const dead=new Set(data.root_summaries.filter(r=>r.status==="DEAD_BY45").map(r=>r.root));
  const live=new Set(data.root_summaries.filter(r=>r.status==="SURVIVES_THROUGH45").map(r=>r.root));
  check("root_partition",dead.size===22&&live.size===14&&data.root_summaries.length===36);
  for(const e of data.edges){
    const source=nodes.get(e.source_id);
    check("saved_source_join:"+e.id,!!source&&source.phase===e.phase&&eq(source.context_ids,e.source_context_ids));
    const branch=out.get(e.source_id)||[];branch.push(e.eta);out.set(e.source_id,branch);
    const accepted=e.partial_edge.value&&e.target_guard.value;
    check("saved_acceptance_tag:"+e.id,accepted===(e.target_id!==null));
    if(accepted){
      const target=nodes.get(e.target_id);
      check("saved_target_join:"+e.id,!!target&&target.phase===e.phase+1&&eq(target.prefix,e.destination));
      check("saved_context_carry:"+e.id,e.carried_context_ids.every(i=>source.context_ids.includes(i)&&target.context_ids.includes(i)));
      if(source.context_ids.some(i=>dead.has(i)))
        check("dead_context_preserved:"+e.id,target.context_ids.some(i=>dead.has(i)));
    }
  }
  const depth=[10,9,9,9,9,8,8,8,8,7];
  let fullCount=0,deadCount=0;
  for(let phase=36;phase<=45;phase++){
    const layer=rendered.layers.find(l=>l.phase===phase);
    const fullNodes=data.nodes.filter(n=>n.phase===phase);
    const deadNodes=fullNodes.filter(n=>n.context_ids.some(i=>dead.has(i)));
    const full=fullNodes.map(n=>n.prefix).sort(cmp),negative=deadNodes.map(n=>n.prefix).sort(cmp);
    check("full_layer:"+phase,eq(layer.full_rows,full)&&eq(rows("fullAt"+phase),full));
    check("dead_layer:"+phase,eq(layer.dead_rows,negative)&&eq(rows("deadAt"+phase),negative));
    fullCount+=full.length;deadCount+=negative.length;
    for(const [family,rr] of [["full",full],["dead",negative]]){
      check("literal_shape:"+phase+":"+family,rr.every(q=>q.length===depth[phase-36]&&q.every(x=>Number.isInteger(x)&&0<=x&&x<19)));
      check("literal_uniqueness:"+phase+":"+family,new Set(rr.map(key)).size===rr.length);
      check("tree_literal_flatten:"+phase+":"+family,eq(treeRows(family+"Tree"+phase),rr));
      check("forest_leaf:"+phase+":"+family,own.get(family+"Forest"+phase).body.trim()===".leaf "+family+"Tree"+phase);
      check("members_rfl:"+phase+":"+family,/^by\s+rfl$/.test(own.get(family+"_members"+phase).body.trim()));
    }
    for(const n of fullNodes)check("saved_both_bits:"+n.id,phase===45?!out.has(n.id):eq((out.get(n.id)||[]).sort(),[0,1]));
  }
  check("row_totals",fullCount===1221&&deadCount===701);
  check("initial_order",eq(rows("initial36"),data.root_summaries.map(r=>r.prefix)));
  check("live_order",eq(rows("live36"),data.root_summaries.filter(r=>live.has(r.root)).map(r=>r.prefix)));
  check("dead_empty45",rows("deadAt45").length===0);
  check("terminal_count",rows("fullAt45").length===93);
  for(const p of rendered.partitions){
    const expected=rendered.layers.find(l=>l.phase===p.phase)[p.family+"_rows"].slice(p.start,p.start+16);
    check("partition_rows:"+p.definition,eq(rows(p.definition),expected)&&eq(p.rows,expected)&&p.rows.length<=16&&p.rows.length>0);
    const r=own.get(p.theorem);
    check("partition_complete_type:"+p.theorem,r.type=== "theorem "+p.theorem+" :\n    forestStepClaim "+p.phase+" "+p.definition+" "+p.family+"Forest"+(p.phase+1)+" (guard "+(p.phase+1)+") ");
    check("partition_proof:"+p.theorem,r.body.trim()==="by\n  unfold forestStepClaim\n  decide +kernel");
  }
  check("partition_count",rendered.partitions.length===123);
  for(let phase=36;phase<45;phase++){
    for(const family of ["full","dead"]){
      const pp=rendered.partitions.filter(p=>p.phase===phase&&p.family===family);
      const flat=pp.flatMap(p=>p.rows);
      check("partition_exhaustive:"+phase+":"+family,eq(flat,rows(family+"At"+phase)));
      const body=own.get(family+"Step"+phase).body;
      check("assembly_uses_all_parts:"+phase+":"+family,pp.every(p=>body.includes(p.theorem)));
      check("assembly_no_association_tactic:"+phase+":"+family,!/\bsimp\b|\brw\b/.test(body)&&body.includes("PrefixTreeForest.append_sources"));
    }
  }
  for(let i=0;i<data.witnesses.length;i++){
    const w=data.witnesses[i];let node=nodes.get(w.root);
    check("witness_initial:"+i,live.has(w.root)&&node.phase===36&&node.context_ids.includes(w.context_id)&&w.edge_ids.length===9);
    for(let j=0;j<w.edge_ids.length;j++){
      const e=edges.get(w.edge_ids[j]);check("witness_link:"+i+":"+j,!!e&&e.source_id===node.id&&e.phase===36+j&&e.carried_context_ids.includes(w.context_id)&&e.target_id!==null);
      node=nodes.get(e.target_id);
    }
    check("witness_terminal:"+i,node.id===w.terminal_id&&node.phase===45&&eq(node.prefix,w.terminal_prefix));
  }
  check("witnesses_retained_exact",eq(rendered.original_witnesses,data.witnesses));
  const actual=sources.find(d=>d.path.endsWith("Actual.lean.txt")).text;
  check("actual_transport_count",(actual.match(/\(caps_forest_forward_mem /g)||[]).length===18);
  for(const family of ["full","dead"])for(let phase=36;phase<45;phase++)
    check("actual_transport_arguments:"+family+phase,actual.includes(depth[phase-36]+" (by decide) (by omega) "+family+"At"+phase+" "+family+"Forest"+(phase+1)+" (guard "+(phase+1)+")"));
  check("actual_width15",api.own.filter(r=>r.name.startsWith("caps_")).every(r=>r.type.includes("(hw15 : 15≤width)")));
  check("actual_guards_same_rows",actual.includes("caps_shorter_guards\n    width rows hc b hb hw15 h27 h36")&&actual.includes("oneGuard_late_eq s hlo hhi"));
  check("actual_fresh_alternative_retained",own.get("caps_gate_filtered_code_one_cover").type.includes("Terminal22Selected16Fresh.forcedTree 22 1"));
  check("actual_no_false_survivor_endpoint",own.get("caps_head27_cover").type.includes("∈live36 ∧")&&own.get("caps_head27_cover").type.includes("∈fullAt45"));
  return {schema:"p196-code1-new36-through45-author-static-comparison-v1",status:"PASS",checks,counts:{checks:checks.length,source_files:22,own:360,called:52,parts:123,prints:174,full_rows:1221,dead_rows:701,witnesses:288},qualification:{subject_query_calls:0,predicate_evaluation:false,lean_invocation:false,comparison_only:"Stored source bytes, literal trees/partitions, saved flags/joins and witness identities."}};
}
