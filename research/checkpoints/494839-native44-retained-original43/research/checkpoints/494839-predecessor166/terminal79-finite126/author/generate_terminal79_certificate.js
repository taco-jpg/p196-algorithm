"use strict";

// Text generation from a completed original result. No recurrence evaluator.
function generateTerminal79Certificate(result, provenance) {
  const ck=(p,m)=>{if(!p)throw Error("CERTIFICATE_INPUT: "+m);};
  const nat=(n,lo,hi)=>Number.isSafeInteger(n)&&lo<=n&&n<=hi;
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=q=>q.join(",");
  const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
  const depth=s=>4-Math.floor((s-65)/4);
  const stem="Terminal65FourPrefixThrough79",mod="P196.W20ScalarT240."+stem,ns="W20ScalarT240."+stem;
  const files=[],phases=[],partitions=[],groups=[],coverageCells=[],checks=[];
  function checked(name,value,expected){ck(same(value,expected),name);checks.push({name,actual:value,expected,pass:true});}
  ck(provenance&&provenance.schema==="p196-terminal79-complete-original-input-v1","provenance schema");
  for(const name of ["result","program","boundary","execution_receipt","host_receipt"]){
    const p=provenance[name];ck(p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&/^[0-9a-f]{64}$/.test(p.sha256)&&nat(p.bytes,1,134217728),"full immutable "+name+" pin");
  }
  checked("exact mathematical source",provenance.program.git_blob,"a5807095af833ba932985f034ea3660a0936aac6");
  checked("exact source boundary",provenance.boundary.git_blob,"5f14e7f7eb3f33db9213e23f65a2c063d0947b60");
  checked("full original byte authentication",provenance.full_original_bytes_verified,true);
  checked("one original query",provenance.original_query_invocations,1);
  checked("bounded successful original host outcome",provenance.host_outcome,"COMPLETE_COMPUTATIONAL_RESULT_RETAINED");
  checked("result schema",result.schema,"p196-terminal65-four-prefix-through79-result-v1");
  checked("complete classification",result.complete,true);checked("complete forward obligations",result.forward_complete,true);
  checked("no stopped reason",result.stopped,null);checked("no active partial cursor",result.active,null);
  checked("source phases",result.source_phases,[65,78]);checked("retained phase interval",result.phase_interval,[65,79]);
  checked("consumed head sources",result.consumed_head_sources,[68,72,76]);
  checked("exact limits",result.limits,{max_states:28959,max_transition_attempts:57916,max_elapsed_ms:10000});
  checked("zero old query replay",result.old_query_replays,0);checked("zero earlier phase visits",result.phases_before65_visited,0);
  checked("zero outgoing79",result.outgoing79_edges,0);checked("zero closing edge",result.closing239_to0_edges,0);
  checked("zero Lean invocation",result.Lean_invocations,0);checked("ordered phase count",result.layers.length,15);checked("root count",result.roots.length,6859);
  let rowCount=0,attemptCount=0,rejected=0,headRejected=0,accepted=0,classified=0;
  const incoming=Array.from({length:15},()=>new Set());
  for(let li=0;li<15;li++){
    const l=result.layers[li],s=65+li;checked("phase "+s,l.phase,s);checked("depth "+s,l.depth,depth(s));
    ck(Array.isArray(l.rows)&&Array.isArray(l.obligations)&&Array.isArray(l.live)&&Array.isArray(l.chosen),"complete layer arrays "+s);
    checked("complete classifications "+s,l.live.length,l.rows.length);checked("complete chosen entries "+s,l.chosen.length,l.rows.length);
    checked("complete two-bit obligations "+s,l.obligations.length,s===79?0:2*l.rows.length);
    const seen=new Set();
    for(let i=0;i<l.rows.length;i++){
      const q=l.rows[i];ck(Array.isArray(q)&&q.length===depth(s)&&q.every(x=>nat(x,0,18)),"bounded natural row "+s+":"+i);
      ck(!seen.has(key(q)),"unique row "+s+":"+i);seen.add(key(q));
      ck(typeof l.live[i]==="boolean"&&Number.isInteger(l.chosen[i]),"completed classification type "+s+":"+i);
      if(s===79){checked("free terminal "+i,l.live[i],true);checked("no terminal chosen bit "+i,l.chosen[i],-1);}
    }
    rowCount+=l.rows.length;classified+=l.live.length;
    if(s===79)continue;
    for(let i=0;i<l.rows.length;i++)for(let c=0;c<2;c++){
      const e=l.obligations[2*i+c];checked("source/bit "+s+":"+i+":"+c,[e.source_index,e.inward],[i,c]);
      ck(Array.isArray(e.raw)&&e.raw.length===depth(s)&&e.raw.every(x=>nat(x,0,18)),"saved raw shape");
      checked("saved raw/drop target "+s+":"+i+":"+c,e.target,e.raw.slice(s%4===0?1:0));ck(e.target.length===depth(s+1),"target depth");
      ck(Array.isArray(e.partial_checks)&&e.partial_checks.length===7&&e.partial_checks.every(x=>typeof x==="boolean"),"seven stored checker fields");
      checked("stored conjunction "+s+":"+i+":"+c,e.partial_edge,e.partial_checks.every(Boolean));ck(typeof e.target_head_guard==="boolean","stored head guard type");
      if(e.partial_edge&&e.target_head_guard){
        ck(nat(e.target_index,0,result.layers[li+1].rows.length-1),"accepted target index");
        checked("exact accepted target "+s+":"+i+":"+c,result.layers[li+1].rows[e.target_index],e.target);
        incoming[li+1].add(e.target_index);accepted++;
      }else{checked("rejected index "+s+":"+i+":"+c,e.target_index,-1);if(!e.partial_edge)rejected++;else headRejected++;}
      attemptCount++;
    }
  }
  ck(rowCount<=28959&&attemptCount<=57916,"frozen complete combinatorial bounds");
  for(let li=1;li<15;li++)checked("all retained rows reached "+(65+li),[...incoming[li]].sort((a,b)=>a-b),result.layers[li].rows.map((_q,i)=>i));
  for(let li=13;li>=0;li--){
    const l=result.layers[li],next=result.layers[li+1];
    for(let i=0;i<l.rows.length;i++){
      const es=[l.obligations[2*i],l.obligations[2*i+1]],bits=es.map(e=>e.target_index>=0&&next.live[e.target_index]);
      checked("stored backward equation "+l.phase+":"+i,l.live[i],bits[0]||bits[1]);
      checked("stored chosen edge "+l.phase+":"+i,l.chosen[i],bits[0]?0:bits[1]?1:-1);
    }
  }
  let ri=0;
  for(let x=0;x<19;x++)for(let y=0;y<19;y++)for(let z=0;z<19;z++){
    const q=[5,x,y,z],r=result.roots[ri];checked("complete initial row "+ri,result.layers[0].rows[ri],q);
    checked("complete original root "+ri,r.prefix,q);checked("root classification "+ri,r.feasible,result.layers[0].live[ri]);
    checked("root classification label "+ri,r.status,r.feasible?"PREFIX_PATH_EXISTS":"NO_GUARDED_PREFIX_PATH");ri++;
  }
  checked("initial state count",result.layers[0].rows.length,6859);
  const liveCount=result.roots.filter(r=>r.feasible).length;
  const expectedCounts={initial_universe:6859,live_roots:liveCount,dead_roots:6859-liveCount,unknown_roots:0,entered_states:rowCount,
    transition_attempts:attemptCount,partial_edge_rejections:rejected,target_head_rejections:headRejected,accepted_edges:accepted,classified_states:classified};
  checked("all result counts",result.counts,expectedCounts);checked("one witness per live root",result.witnesses.length,liveCount);
  const witnessed=new Set();
  for(const w of result.witnesses){
    ck(nat(w.root_index,0,6858)&&result.roots[w.root_index].feasible&&!witnessed.has(w.root_index),"unique live witness root");
    witnessed.add(w.root_index);checked("complete witness length",w.path.length,15);let i=w.root_index;
    for(let li=0;li<15;li++){
      const l=result.layers[li],p=w.path[li];checked("saved witness path",p,{phase:65+li,row:i,prefix:l.rows[i],inward:li===14?null:l.chosen[i]});
      ck(l.live[i],"witness state live");if(li<14)i=l.obligations[2*i+l.chosen[i]].target_index;
    }
  }
  // The following are projections of stored records, never recurrence calls.
  for(const l of result.layers){
    const ds=l.rows.map((q,i)=>({q,i})).filter(x=>!l.live[x.i]).sort((a,b)=>cmp(a.q,b.q));
    phases.push({phase:l.phase,depth:l.depth,rows:ds.map(x=>x.q.slice()),original_indices:ds.map(x=>x.i)});
  }
  checked("empty terminal dead tree",phases[14].rows,[]);
  const live65=result.roots.filter(r=>r.feasible).map(r=>r.prefix.slice()).sort(cmp),deadEdges=[];
  for(let li=0;li<14;li++){
    const nextDead=new Set(phases[li+1].rows.map(key)),l=result.layers[li];
    for(const oi of phases[li].original_indices)for(let c=0;c<2;c++){
      const e=l.obligations[2*oi+c];ck(e.target_index<0||nextDead.has(key(e.target)),"full dead successor cover");
      deadEdges.push({phase:l.phase,original_source_index:oi,inward:c,original_obligation_index:2*oi+c,target_index:e.target_index,
        accepted:e.target_index>=0,raw:e.raw,target:e.target,partial_checks:e.partial_checks,partial_edge:e.partial_edge,target_head_guard:e.target_head_guard});
    }
  }
  const row=q=>"["+q.join(",")+"]",rows=qs=>"["+qs.map(row).join(",\n  ")+"]",pad=n=>String(n).padStart(3,"0");
  const tuple=xs=>xs.length===1?xs[0]:"⟨"+xs.join(", ")+"⟩";
  function tree(qs){if(!qs.length)return ".empty";const m=Math.floor(qs.length/2);return "(.node "+tree(qs.slice(0,m))+" "+row(qs[m])+" "+tree(qs.slice(m+1))+")";}
  function pre(imports){return imports.map(m=>"import "+m).join("\n")+"\n\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixTreeMembership\n"+
    "set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n";}
  function add(suffix,imports,body,kind,phase=null){
    const module=mod+suffix,text=pre(imports)+body+"\nend "+ns+"\n",commands=[...text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
    files.push({module,path:"source/"+module.replaceAll(".","/")+".lean.txt",kind,phase,imports,prior_status:"NOT_INVOKED",
      print_commands:commands.map(n=>"#print axioms "+n),printed_declarations:commands.map(n=>ns+"."+n),text});
  }
  const print=n=>"#print axioms "+n+"\n",claim=(s,src)=>"treeStepClaim "+s+" "+src+" deadTree"+(s+1)+" (headGuard "+(s+1)+")";
  for(const p of phases)add("DeadTree"+p.phase,[mod+"Guards"],"def deadTree"+p.phase+" : PrefixTree :=\n  "+tree(p.rows)+"\n\n"+
    "def deadAt"+p.phase+" : List (List Nat) := members deadTree"+p.phase+"\n","dead_phase_tree",p.phase);
  add("Live65",[mod+"Guards"],"def liveTree65 : PrefixTree :=\n  "+tree(live65)+"\n\n"+
    "def live65 : List (List Nat) := members liveTree65\n","live_initial_tree",65);
  for(const p of phases.slice(0,14)){
    const s=p.phase,chunks=[];for(let i=0;i<p.rows.length;i+=32)chunks.push(p.rows.slice(i,i+32));
    for(let gi=0;gi<Math.ceil(chunks.length/8);gi++){
      let body="";const cs=[];
      for(let ci=gi*8;ci<Math.min((gi+1)*8,chunks.length);ci++){
        const src="partRows"+s+"_"+pad(ci),thm="partStep"+s+"_"+pad(ci);
        body+="def "+src+" : List (List Nat) :=\n  "+rows(chunks[ci])+"\n\n"+
          "theorem "+thm+" :\n    "+claim(s,src)+" := by\n  unfold treeStepClaim\n  decide +kernel\n\n"+print(thm)+"\n";
        const part={phase:s,part:ci,source:src,theorem:thm,rows:chunks[ci],original_indices:p.original_indices.slice(ci*32,ci*32+chunks[ci].length)};
        partitions.push(part);cs.push(part);
      }
      const src="groupRows"+s+"_"+pad(gi),thm="groupStep"+s+"_"+pad(gi);
      body+="def "+src+" : List (List Nat) :=\n  "+cs.map(c=>c.source).join(" ++ ")+"\n\n"+
        "theorem "+thm+" :\n    "+claim(s,src)+" := by\n  intro c\n";
      body+=cs.length===1?"  exact "+cs[0].theorem+" c\n":"  simp only ["+src+", List.all_append, Bool.and_eq_true]\n  exact "+tuple(cs.map(c=>c.theorem+" c"))+"\n";
      body+="\n"+print(thm);const suffix="Group"+s+"_"+pad(gi);
      add(suffix,[mod+"DeadTree"+(s+1)],body,"dead_step_group",s);
      groups.push({phase:s,group:gi,source:src,theorem:thm,module:mod+suffix,parts:cs.map(c=>c.part),rows:cs.flatMap(c=>c.rows)});
    }
  }
  for(let s=65;s<=78;s++){
    const gs=groups.filter(g=>g.phase===s);
    let body="theorem partition"+s+" : deadAt"+s+" =\n    "+(gs.length?gs.map(g=>g.source).join(" ++ "):"[]")+" := by\n  "+(gs.length?"decide +kernel":"rfl")+"\n\n"+
      "theorem step"+s+" :\n    "+claim(s,"deadAt"+s)+" := by\n  intro c\n";
    if(!gs.length)body+="  rfl\n";
    else{
      body+="  rewrite [partition"+s+"]\n";
      body+=gs.length===1?"  exact "+gs[0].theorem+" c\n":"  simp only [List.all_append, Bool.and_eq_true]\n  exact "+tuple(gs.map(g=>g.theorem+" c"))+"\n";
    }
    body+="\n"+print("partition"+s)+print("step"+s);
    add("Step"+s,[mod+"DeadTree"+s,mod+"DeadTree"+(s+1),...gs.map(g=>g.module)],body,"dead_step",s);
  }
  const coverExpr=(x,y,z)=>"(contains [5,"+x+","+y+","+z+"] deadTree65 || contains [5,"+x+","+y+","+z+"] liveTree65) = true";
  const disjunction=name=>Array.from({length:19},(_v,i)=>name+"="+i).join(" ∨ ");
  const alternatives=name=>Array.from({length:19},()=>name).join(" | ");
  for(let x=0;x<19;x++){
    let body="";
    for(let y=0;y<19;y++){
      const name="coverCell"+pad(x)+"_"+pad(y);
      body+="theorem "+name+" : ∀ z : Fin 19,\n    "+coverExpr(String(x),String(y),"z.val")+" := by\n  decide +kernel\n\n"+print(name)+"\n";
      coverageCells.push({x,y,theorem:name,z_values:19});
    }
    const name="coverFirst"+pad(x);
    body+="theorem "+name+" (y z : Fin 19) :\n    "+coverExpr(String(x),"y.val","z.val")+" := by\n"+
      "  have hylt : y.val<19 := y.isLt\n  have hy : "+disjunction("y.val")+" := by omega\n  rcases hy with "+alternatives("hy")+"\n";
    for(let y=0;y<19;y++)body+="  · simpa only [hy] using coverCell"+pad(x)+"_"+pad(y)+" z\n";
    body+="\n"+print(name);add("Cover"+pad(x),[mod+"DeadTree65",mod+"Live65"],body,"initial_cover_fixed_first",65);
  }
  let cover="theorem coverFinite (x y z : Fin 19) :\n    "+coverExpr("x.val","y.val","z.val")+" := by\n"+
    "  have hxlt : x.val<19 := x.isLt\n  have hx : "+disjunction("x.val")+" := by omega\n  rcases hx with "+alternatives("hx")+"\n";
  for(let x=0;x<19;x++)cover+="  · simpa only [hx] using coverFirst"+pad(x)+" y z\n";
  cover+="\ntheorem coverage65 (q : List Nat) (hq : q∈universe65) :\n    q∈deadAt65 ∨ q∈live65 := by\n"+
    "  unfold universe65 at hq\n  rcases List.mem_flatMap.mp hq with ⟨x,hx,hxy⟩\n"+
    "  rcases List.mem_flatMap.mp hxy with ⟨y,hy,hyz⟩\n  rcases List.mem_map.mp hyz with ⟨z,hz,hqz⟩\n"+
    "  subst q\n  have h := coverFinite ⟨x,List.mem_range.mp hx⟩ ⟨y,List.mem_range.mp hy⟩ ⟨z,List.mem_range.mp hz⟩\n"+
    "  rcases Bool.or_eq_true.mp h with hd | hl\n"+
    "  · exact Or.inl (contains_mem [5,x,y,z] deadTree65 hd)\n"+
    "  · exact Or.inr (contains_mem [5,x,y,z] liveTree65 hl)\n\n"+print("coverFinite")+print("coverage65");
  add("Coverage",Array.from({length:19},(_v,x)=>mod+"Cover"+pad(x)),cover,"complete_initial_cover",65);
  let aggregate="def deadTree (s : Nat) : PrefixTree :=\n  match s with\n";
  for(let s=65;s<=79;s++)aggregate+="  | "+s+" => deadTree"+s+"\n";
  aggregate+="  | _ => .empty\n\ntheorem allSteps (s : Nat) (hs0 : 65≤s) (hs1 : s≤78) :\n"+
    "    treeStepClaim s (members (deadTree s)) (deadTree (s+1)) (headGuard (s+1)) := by\n"+
    "  have hs : "+Array.from({length:14},(_v,i)=>"s="+(65+i)).join(" ∨ ")+" := by omega\n"+
    "  rcases hs with "+Array.from({length:14},()=>"rfl").join(" | ")+"\n";
  for(let s=65;s<=78;s++)aggregate+="  · exact step"+s+"\n";
  aggregate+="\ntheorem empty79 : members (deadTree 79)=[] := by\n  rfl\n\n"+print("allSteps")+print("empty79");
  add("Finite",[...Array.from({length:14},(_v,i)=>mod+"Step"+(65+i)),mod+"Coverage"],aggregate,"aggregate");
  const actual="/-- The complete finite cover is consumed at the original physical rows. -/\n"+
    "theorem caps_phase65_retained_four_prefix\n"+
    "    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n"+
    "    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw4 : 4≤width) :\n"+
    "    (rows.getD (b+65) []).take 4∈live65 := by\n"+
    "  exact caps_phase65_four_prefix_survives width rows hc b hb hw4 deadTree live65 coverage65 allSteps empty79\n\n"+
    "theorem caps_phase65_excluded_dead_four_prefix\n"+
    "    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n"+
    "    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw4 : 4≤width) :\n"+
    "    (rows.getD (b+65) []).take 4∉members (deadTree 65) := by\n"+
    "  exact caps_negative_tree_excluded width rows hc b hb hw4 deadTree allSteps empty79\n\n"+
    print("caps_phase65_retained_four_prefix")+print("caps_phase65_excluded_dead_four_prefix");
  add("Actual",[mod+"Finite",mod+"CertificateConsumer"],actual,"actual_consumer");
  const moduleNames=new Set(files.map(f=>f.module));ck(moduleNames.size===files.length,"unique generated modules");
  const prior=new Set([mod+"Guards",mod+"CertificateConsumer"]);
  for(const f of files){ck(f.imports.every(m=>prior.has(m)),"dependency order "+f.module);prior.add(f.module);}
  const expectedPaper={65:[[5,18,9,7]],66:[[11,16,9,15],[11,16,9,16]],67:[[11,9,7,6],[11,9,7,7]],
    68:[[3,9,15,12],[3,9,15,13],[3,9,15,14],[3,9,15,15]],69:[]};
  let selected=new Set([(18*19+9)*19+7]);const paper=[];
  for(let s=65;s<=69;s++){
    const l=result.layers[s-65],qs=[...selected].map(i=>l.rows[i]).sort(cmp);
    paper.push({phase:s,original_indices:[...selected].sort((a,b)=>a-b),rows:qs,proposed_rows:expectedPaper[s],matches_proposal:same(qs,expectedPaper[s])});
    if(s<69){const next=new Set();for(const i of selected)for(let c=0;c<2;c++){const j=l.obligations[2*i+c].target_index;if(j>=0)next.add(j);}selected=next;}
  }
  return {schema:"p196-terminal79-generated-certificate-v1",status:"SOURCE_GENERATED_NOT_LEAN_INVOKED",namespace:ns,provenance,
    source_generation_only:true,query_calls:0,transition_arithmetic_calls:0,Lean_invocations:0,files,build_order:files.map(f=>f.module),
    phases,dead_obligations:deadEdges,live65,partitions,groups,coverage_cells:coverageCells,original_result_counts:result.counts,saved_record_checks:checks,
    counts:{new_sources:files.length,dead_states:phases.reduce((n,p)=>n+p.rows.length,0),dead_successor_obligations:deadEdges.length,
      dead_initial:phases[0].rows.length,live_initial:live65.length,parts:partitions.length,groups:groups.length,
      fixed_initial_cover_cells:coverageCells.length,full_initial_cover:6859,prints:files.reduce((n,f)=>n+f.print_commands.length,0)},
    paper_crosscheck:{method:"Stored accepted-edge lookup only; no new transition evaluation.",layers:paper,all_proposed_rows_match:paper.every(x=>x.matches_proposal)},
    qualification:"Every formal finite step remains uninvoked source. The completed original classifier is checked through retained indices, Boolean fields, stored backward equations, witnesses. Closed Lean certificates must establish the mathematical exclusion. Positive prefix paths do not assert cap existence."};
}
