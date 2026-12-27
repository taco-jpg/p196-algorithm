function auditLate47SourcePacket(packet,H,syntax) {
  const out=[], eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ck=(id,pass,detail)=>{out.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(id);};
  const srcs=packet.sources,refs=packet.references,all=srcs.concat(refs);
  const sourceByModule=new Map(all.map(s=>[s.module,s])), sourceBytes=new Map(all.map(s=>[s.module,H.utf8(s.text)]));
  const own=packet.apis.flatMap(a=>a.value.own),called=packet.called.called,rec=new Map(own.map(r=>[r.qualified_name,r]));
  const namespaces={dead:"W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69",extra:"W20ScalarT240.Terminal22Selected16CodeOneThirdResidualThrough69"};
  ck("sources47",srcs.length===47);ck("references34",refs.length===34);ck("own719",own.length===719);ck("called140",called.length===140);
  let printCount=0;
  for(const s of all)ck("source_identity."+s.module,eq(H.pin(s.text),s.pin));
  for(const s of srcs){
    const a=packet.apis.find(a=>a.value.module===s.module).value;
    const imports=[...s.text.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);
    ck("imports."+s.module,eq(imports,s.imports)&&eq(imports,a.imports));
    ck("imports_available."+s.module,imports.every(i=>sourceByModule.has(i)));
    ck("declaration_count."+s.module,(s.text.match(/^(?:def|abbrev|theorem) /gm)||[]).length===a.own.length&&a.own.length===s.own_declarations);
    const ns=s.text.match(/^namespace (.+)$/m)?.[1];
    const prints=[...s.text.matchAll(/^#print axioms (.+)$/gm)].map(m=>ns+"."+m[1]);
    ck("prints."+s.module,eq(prints,s.axiom_commands)&&eq(prints,a.axiom_commands));
    ck("print_declarations."+s.module,prints.every(n=>rec.has(n)));
    ck("no_admission."+s.module,!/\bsorry\b|\bnative_decide\b|^(?:axiom|unsafe|noncomputable)\b/m.test(s.text));
    ck("limits."+s.module,s.text.includes("set_option autoImplicit false")&&s.text.includes("set_option maxHeartbeats 8000000")&&s.text.includes("set_option maxRecDepth 100000"));
    printCount+=prints.length;
  }
  ck("prints357",printCount===357);
  for(const [kind,records] of [["own",own],["called",called]])for(const r of records){
    const s=sourceByModule.get(r.module),bytes=sourceBytes.get(r.module);
    ck(kind+"."+r.qualified_name+".source",!!s&&eq(s.pin,r.source));
    ck(kind+"."+r.qualified_name+".interval",eq(Array.from(bytes.slice(r.start_byte,r.end_byte)),Array.from(H.utf8(r.full))));
    ck(kind+"."+r.qualified_name+".reconstruct",r.type+r.separator+r.body===r.full);
    ck(kind+"."+r.qualified_name+".full_pin",eq(H.pin(r.full),r.full_pin));
    ck(kind+"."+r.qualified_name+".type_pin",eq(H.pin(r.type),r.type_pin));
    ck(kind+"."+r.qualified_name+".body_pin",eq(H.pin(r.body),r.body_pin));
  }
  const get=(tag,n)=>{const x=rec.get(namespaces[tag]+"."+n);if(!x)throw Error("missing "+tag+"."+n);return x;};
  const arr=r=>JSON.parse(r.body.trim());
  for(const [family,tag] of [["late","dead"],["early","extra"]]){
    const layers=packet.data.layers[family];
    for(const l of layers){
      ck("layer."+family+"."+l.phase+".unique",new Set(l.rows.map(JSON.stringify)).size===l.rows.length&&new Set(l.node_ids).size===l.node_ids.length&&l.rows.length===l.node_ids.length);
      ck("layer."+family+"."+l.phase+".depth",l.rows.every(r=>r.length===13-Math.floor((l.phase-21)/4)&&r.every(x=>Number.isInteger(x)&&x>=0&&x<=18)));
      if(family==="early"&&l.phase===53)continue;
      const a=get(tag,tag+"At"+l.phase),t=get(tag,tag+"Tree"+l.phase),f=get(tag,tag+"Forest"+l.phase),m=get(tag,tag+"_members"+l.phase);
      ck("literal."+family+"."+l.phase,eq(arr(a),l.rows));
      ck("tree_inorder."+family+"."+l.phase,eq(syntax.literalTree(t.body),l.rows));
      ck("forest_leaf."+family+"."+l.phase,f.body.trim()===".leaf "+tag+"Tree"+l.phase);
      ck("members_rfl."+family+"."+l.phase,m.full.trim()==="theorem "+tag+"_members"+l.phase+" : forestMembers "+tag+"Forest"+l.phase+"="+tag+"At"+l.phase+" := by\n  rfl");
    }
  }
  let parts=0,bitImplications=0;
  const append=xs=>xs.length===1?xs[0]:"("+xs[0]+" ++ "+append(xs.slice(1))+")";
  const proof=(s,defs,ths,dst,gd)=>defs.length===1?ths[0]:"(PrefixTreeForest.append_sources "+s+" "+defs[0]+" "+append(defs.slice(1))+" "+dst+" "+gd+" "+ths[0]+" "+proof(s,defs.slice(1),ths.slice(1),dst,gd)+")";
  for(const [family,tag] of [["late","dead"],["early","extra"]])for(const l of packet.data.layers[family].slice(0,-1)){
    const ps=packet.data.partitions.filter(p=>p.family===tag&&p.phase===l.phase);
    ck("partition_rows."+tag+l.phase,eq(ps.flatMap(p=>p.rows),l.rows)&&ps.length===Math.ceil(l.rows.length/16));
    const dst=tag==="dead"?"deadForest"+(l.phase+1):l.phase===52?"Terminal22Selected16CodeOneThirdLateThrough69.deadForest53":"extraForest"+(l.phase+1);
    const gd=tag==="dead"?"(guard "+(l.phase+1)+")":"(Terminal22Selected16CodeOneThirdResidualThrough53.guard "+(l.phase+1)+")";
    const defs=[],ths=[];
    for(let i=0;i<ps.length;i++){
      const p=ps[i],a=get(tag,p.definition),t=get(tag,p.theorem);
      ck("partition."+tag+l.phase+"."+i+".scope",p.index===i&&p.start===16*i&&p.rows.length<=16&&p.rows.length>0&&p.target_forest===dst&&p.guard===gd);
      ck("partition."+tag+l.phase+"."+i+".rows",eq(arr(a),p.rows));
      const expected="theorem "+p.theorem+" :\n    forestStepClaim "+l.phase+" "+p.definition+" "+dst+" "+gd+" := by\n  unfold forestStepClaim\n  decide +kernel";
      ck("partition."+tag+l.phase+"."+i+".whole_proof",t.full.trim()===expected);
      defs.push(p.definition);ths.push(p.theorem);parts++;bitImplications+=2*p.rows.length;
    }
    const name=tag+"Step"+l.phase;
    const expected="theorem "+name+" :\n    forestStepClaim "+l.phase+" "+tag+"At"+l.phase+" "+dst+" "+gd+" := by\n  change forestStepClaim "+l.phase+" "+append(defs)+" "+dst+" "+gd+"\n  exact "+proof(l.phase,defs,ths,dst,gd);
    ck("whole_joined_step."+tag+l.phase,get(tag,name).full.trim()===expected);
  }
  ck("parts296",parts===296);ck("bit_implications9158",bitImplications===9158);
  const late53=packet.data.layers.late[0],early53=packet.data.layers.early.at(-1),lset=new Set(late53.rows.map(JSON.stringify));
  ck("late.entry161",late53.rows.length===161);
  ck("late.empty65",packet.data.layers.late.at(-1).phase===65&&packet.data.layers.late.at(-1).rows.length===0);
  ck("early.final160_subset",early53.rows.length===160&&early53.rows.every(r=>lset.has(JSON.stringify(r))));
  const projection=packet.projection;
  ck("late161.saved_root_projection",eq(late53.rows,projection.late_dead.map(r=>r.prefix)));
  ck("late_live_literal",eq(packet.data.live53,[12,14,12,6,9])&&eq(projection.late_live[0].prefix,packet.data.live53));
  ck("extra29.saved_root_projection",eq(packet.data.layers.early[0].rows,projection.prior87_further_dead.map(r=>r.prefix)));
  ck("retained9.root_ids",eq(packet.data.retained45.map(r=>r.root),[0,1,3,4,9,11,13,23,24]));
  ck("retained9.saved_projection",eq(packet.data.retained45,projection.prior87_retained.map(r=>({root:r.root,prefix:r.prefix}))));
  ck("old49.reused",eq(packet.data.prior_dead_reused,projection.prior87_old_dead));
  ck("retained45.definition",eq(arr(get("extra","retained45")),packet.data.retained45.map(r=>r.prefix)));
  const calledByName=new Map(called.map(r=>[r.qualified_name,r]));
  const old53=arr(calledByName.get("W20ScalarT240.Terminal22Selected16CodeOneThirdResidualThrough53.fullAt53"));
  const oldLive=arr(calledByName.get("W20ScalarT240.Terminal22Selected16CodeOneThirdResidualThrough53.live45"));
  const combined53=new Set([...late53.rows,[12,14,12,6,9]].map(JSON.stringify));
  ck("input_partition162",old53.length===162&&old53.every(r=>combined53.has(JSON.stringify(r)))&&combined53.size===162);
  const earlySet=new Set([...packet.data.layers.early[0].rows,...packet.data.retained45.map(r=>r.prefix)].map(JSON.stringify));
  ck("prior_live_partition38",oldLive.length===38&&oldLive.every(r=>earlySet.has(JSON.stringify(r)))&&earlySet.size===38);
  const extraSet=new Set(packet.data.layers.early[0].rows.map(JSON.stringify));
  ck("extra_retained_disjoint",packet.data.retained45.every(r=>!extraSet.has(JSON.stringify(r.prefix))));
  const byLayer=new Map(Object.entries(packet.data.layers).flatMap(([family,ls])=>ls.map(l=>[family+":"+l.phase,new Set(l.node_ids)])));
  const groups=new Map(),accepted=[];
  for(const o of packet.data.obligations){
    ck("obligation."+o.family+"."+o.edge+".scope",byLayer.get(o.family+":"+o.phase)?.has(o.source)&&[0,1].includes(o.eta));
    const key=o.family+":"+o.source;
    if(!groups.has(key))groups.set(key,[]);
    groups.get(key).push(o);
    ck("obligation."+o.family+"."+o.edge+".label_only",(o.target!==null)===(o.stored_partial_edge&&o.stored_guard));
    ck("obligation."+o.family+"."+o.edge+".context",eq(o.carried_context_ids,o.target===null?[]:o.source_context_ids));
    if(o.target!==null){
      ck("obligation."+o.family+"."+o.edge+".target",byLayer.get(o.family+":"+(o.phase+1))?.has(o.target));
      accepted.push({family:o.family,source:o.source,edge:o.edge,target:o.target,phase:o.phase,eta:o.eta});
    }
  }
  ck("obligations9158",packet.data.obligations.length===9158);
  for(const [family,ls] of Object.entries(packet.data.layers))for(const l of ls.slice(0,-1))for(const id of l.node_ids){
    const g=groups.get(family+":"+id)||[];
    ck("both_bits."+family+"."+id,g.length===2&&eq(g.map(x=>x.eta).sort(),[0,1]));
  }
  ck("exact7220joins",eq(accepted,packet.data.joins)&&accepted.length===7220);
  const lateActual=srcs.find(s=>s.module.endsWith("LateThrough69Actual")).text;
  const earlyActual=srcs.find(s=>s.module.endsWith("ResidualThrough69Actual")).text;
  ck("late.only12transports",(lateActual.match(/LatePrefixTransport.caps_late_guarded_forward_mem/g)||[]).length===12);
  ck("early.only8transports",(earlyActual.match(/\(caps_forest_forward_mem/g)||[]).length===8);
  for(let s=53;s<65;s++){
    const k=13-Math.floor((s-21)/4),r=13-Math.floor((s+1-21)/4),prev=s===53?"hentry":"h"+s;
    ck("late.actual."+s+".same_source",lateActual.includes(s+" (by decide) (by decide) "+k+" (by decide) (by omega)\n        deadAt"+s+" (forestMembers deadForest"+(s+1)+") (guard "+(s+1)+") "+prev));
    ck("late.actual."+s+".head_guard",lateActual.includes((s+1)+" (by decide) (by decide) "+r+" (by decide)))"));
    ck("late.actual."+s+".finite",lateActual.includes("(forest_step_members "+s+" deadAt"+s+" deadForest"+(s+1)+" (guard "+(s+1)+") deadStep"+s+"))"));
  }
  for(let s=45;s<53;s++){
    const k=13-Math.floor((s-21)/4),dst=s===52?"Terminal22Selected16CodeOneThirdLateThrough69.deadForest53":"extraForest"+(s+1);
    ck("early.actual."+s+".same_source",earlyActual.includes("(caps_forest_forward_mem width rows hc b hb "+s+" (by decide)\n        "+k+" (by decide) (by omega) extraAt"+s+" "+dst+" (Terminal22Selected16CodeOneThirdResidualThrough53.guard "+(s+1)+")"));
    ck("early.actual."+s+".full_guard_and_step",earlyActual.includes("(hg "+(s+1)+" (by decide) (by decide)) extraStep"+s+")"));
  }
  ck("late.fullwidth5",lateActual.includes("(hw5 : 5≤width)")&&!lateActual.includes("hw15"));
  ck("early.width15_h27_h36",earlyActual.includes("(hw15 : 15≤width)")&&earlyActual.includes("h27 h36")&&earlyActual.includes("(rows.getD (b+36) []).getD 4 0=13"));
  return {schema:"p196-late47-independent-source-api-literal-comparison-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks_count:out.length,passed:out.filter(c=>c.pass).length,failed:out.filter(c=>!c.pass),checks:out,counts:{sources:47,references:34,own:719,called:140,prints:printCount,partitions:parts,represented_fin2_implications:bitImplications,stored_joins:accepted.length},source_index:packet.source_index,author_data:packet.data_pin,reused_saved_data_peer:packet.data_peer,qualifications:{native_calls:0,predicate_calls:0,query_replays:0,old4238:"UNTOUCHED",new_selection_checks:"Exact saved labels and literal source/partition joins only; original physical data peer reused."}};
}
