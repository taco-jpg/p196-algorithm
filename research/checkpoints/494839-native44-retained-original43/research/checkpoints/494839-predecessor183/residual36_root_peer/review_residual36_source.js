function reviewResidual36(H,api,prior,sourceTexts,result,index){
  const checks=[];const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,"");
  const key=x=>x.module+"|"+x.qualified_name;
  const old=new Map([...prior.own,...prior.called].map(x=>[key(x),x]));
  for(const d of api.called){const p=old.get(key(d));ck("retained_interface."+d.qualified_name,!!p&&d.full===p.full&&d.type===p.type&&d.body===p.body&&same(d.source,p.source));}
  const encoded={};
  for(const rec of index.records){
    const source=sourceTexts[rec.module];ck("whole_source."+rec.module,same(H.pin(source.text),{git_blob:rec.pin.git_blob,bytes:rec.pin.bytes,sha256:rec.pin.sha256}));
    ck("imports."+rec.module,same([...source.text.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),rec.imports));
    ck("axiom_prints."+rec.module,same([...source.text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[0]),rec.source_print_commands));
    ck("no_unsafe_holes."+rec.module,!/\b(sorry|admit|native_decide)\b|^\s*(axiom|unsafe|partial)\b/m.test(source.text));
    encoded[rec.module]=H.utf8(source.text);
  }
  for(const d of api.own){
    const actual=encoded[d.module].slice(d.start_byte,d.end_byte),expected=H.utf8(d.full);
    ck("whole_declaration."+d.qualified_name,same(actual,expected)&&same(H.pin(d.full),d.full_pin)&&same(H.pin(d.type),d.type_pin)&&same(H.pin(d.body),d.body_pin));
    ck("declaration_reconstruction."+d.qualified_name,d.type+d.separator+d.body===d.full);
  }
  const own=n=>{const a=api.own.filter(x=>x.name===n);ck("unique."+n,a.length===1);return a[0];};
  const literal=n=>JSON.parse(own(n).body.trim());
  const treeRows=text=>{
    const tokens=text.match(/\.node|\.empty|\d+|[\(\)\[\],]/g)||[];let at=0;
    const expect=t=>{if(tokens[at++]!==t)throw Error("tree_token."+t);};
    const row=()=>{expect("[");const a=[];while(tokens[at]!=="]"){a.push(Number(tokens[at++]));if(tokens[at]!=="]")expect(",");}expect("]");return a;};
    const tree=()=>{if(tokens[at]==="("){at++;const x=tree();expect(")");return x;}
      if(tokens[at]===".empty"){at++;return [];}
      expect(".node");const l=tree(),r=row(),rr=tree();return [...l,r,...rr];};
    const out=tree();if(at!==tokens.length)throw Error("tree_trailing");return out;
  };
  const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
  const tables={};
  for(let s=27;s<=36;s++){
    const d=own("pTree"+s),branches=[...d.full.matchAll(/^  \| ([0-5]) => (.*)$/gm)];
    ck("six_tree_branches."+s,branches.length===6&&d.full.includes("| _ => .empty"));
    for(const b of branches){
      const i=Number(b[1]),rows=treeRows(b[2]),expected=result.nodes.filter(n=>n.phase===s&&n.context_ids.some(c=>result.context_table[c].root===i)).map(n=>n.prefix).sort(cmp);
      ck("literal_tree_matches_saved_graph."+s+"."+i,same(rows,expected));tables[s+"."+i]=rows;
    }
    ck("member_definition."+s,norm(own("pAt"+s).full)===norm("def pAt"+s+" (i : Fin 6) : List (List Nat) := members (pTree"+s+" i)"));
    ck("forest_definition."+s,norm(own("pForest"+s).full)===norm("def pForest"+s+" (i : Fin 6) : Forest := .leaf (pTree"+s+" i)"));
  }
  ck("exact_seed_rows",same(literal("seedRows"),result.nodes.filter(n=>n.phase===27).map(n=>n.prefix)));
  for(let s=27;s<36;s++)for(let i=0;i<6;i++){
    const part="part"+s+"_"+i+"_0",step="step"+s+"_"+i,src="source_rows"+s+"_"+i;
    ck("part_full_cover."+s+"."+i,same(literal(part),tables[s+"."+i]));
    ck("part_kernel_both_bits."+s+"."+i,norm(own(part+"_ok").full)===norm("theorem "+part+"_ok : forestStepClaim "+s+" ("+part+") (pForest"+(s+1)+" (⟨"+i+",by decide⟩ : Fin 6)) (oneGuard "+(s+1)+") := by decide +kernel"));
    ck("source_exact_rfl."+s+"."+i,norm(own(src).full)===norm("theorem "+src+" : pAt"+s+" (⟨"+i+",by decide⟩ : Fin 6)="+part+" := by rfl"));
    ck("step_same_source_guard_target."+s+"."+i,norm(own(step).type)===norm("theorem "+step+" : forestStepClaim "+s+" (pAt"+s+" (⟨"+i+",by decide⟩ : Fin 6)) (pForest"+(s+1)+" (⟨"+i+",by decide⟩ : Fin 6)) (oneGuard "+(s+1)+") "));
  }
  const td=own("terminalRows").full;
  const branches=[...td.matchAll(/^  \| ([0-5]) => (.*)$/gm)];
  ck("terminal_branches",branches.length===6);
  for(const b of branches)ck("terminal_rows."+b[1],same(JSON.parse(b[2]),tables["36."+b[1]]));
  ck("all_terminal_rows",same(literal("allTerminalRows"),tables["36.4"]));
  const actual=own("caps_seed_endpoint").full;
  for(let s=27;s<36;s++){
    const depth=13-Math.floor((s-21)/4);
    ck("actual_step."+s,actual.includes("caps_forest_forward_mem width rows hc b hb\n      "+s+" (by decide) "+depth+" (by decide) (by omega)\n      (pAt"+s+" i) (pForest"+(s+1)+" i) (oneGuard "+(s+1)+") at"+s+" hg"+(s+1)+" (step"+s+" i)"));
  }
  ck("same_actual_guards",actual.includes("Terminal22Selected16ShorterProviders.caps_shorter_guards\n    width rows hc b hb hw15 h27 h36"));
  ck("witness_not_imported_by_actual",index.records.find(x=>/Actual$/.test(x.module)).imports.every(x=>!x.endsWith("Witnesses")));
  const rows=literal("witnessRows"),inlets=literal("witnessInlets"),roots=literal("witnessRoots"),seen=new Set();
  ck("witness_table_lengths",rows.length===42&&inlets.length===42&&roots.length===42);
  for(let w=0;w<42;w++){
    const candidate=result.witnesses.find(x=>same(x.terminal_prefix,rows[w][9])&&x.root===roots[w]);
    ck("witness_original_path."+w,!!candidate&&candidate.edge_ids.length===9&&rows[w].length===10&&inlets[w].length===9);
    const es=candidate.edge_ids.map(id=>result.edges[id]);
    ck("witness_exact_saved_edges."+w,same(inlets[w],es.map(e=>e.eta))&&same(rows[w],[result.nodes[es[0].source_id].prefix,...es.map(e=>e.destination)]));
    seen.add(JSON.stringify(rows[w][9]));
  }
  ck("all42_terminal_witnesses",seen.size===42);
  const sf=literal("survivingPhase27");
  ck("unique_phase27_literal",same(sf,result.root_summaries.find(x=>x.terminal_ids.length).prefix));
  ck("exact_empty_other_roots",result.root_summaries.every(x=>x.root===4||x.terminal_ids.length===0));
  const endpoints=["caps_original_head_choices","caps_seed_one_three_five_impossible","caps_original_head1_impossible","caps_original_head3_impossible","caps_original_head5_impossible"];
  for(const n of endpoints){const s=own(n).type;for(const premise of ["(hc : capsB width rows=true)","(hb : b=0 ∨ b=80 ∨ b=160)","(hw15 : 15≤width)","(h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])","(h36 : (rows.getD (b+36) []).getD 4 0=13)","(code : Fin 8)","highCarry (b+22) (rows.getD (b+22) []) 12+","2*highCarry (b+23) (rows.getD (b+23) []) 12+","4*highCarry (b+24) (rows.getD (b+24) []) 12"])ck("actual_premise."+n+"."+premise,norm(s).includes(norm(premise)));}
  return {schema:"p196-residual36-root-source-and-saved-data-comparison-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks,count:checks.length,source_count:index.records.length,own:api.own.length,called:api.called.length,phase_tables:60,finite_parts:54,finite_steps:54,local_paths:42,prints:index.counts.prints,no_replay:{physical_predicates:0,evaluator:0,native:0,host:0}};
}