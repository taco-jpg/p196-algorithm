function focusPZeroObserverCorrections(C,Tpin,P,old,H){
  const r=JSON.parse(JSON.stringify(old)),changes=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),G=C.saved_graph.complete_selected_forest;
  const nm=new Map(G.nodes.map(n=>[n.id,n])),sm=new Map(C.sources.map(s=>[s.module,s])),pm=new Map(P.map(s=>[s.module,s.decls]));
  function fix(id,ok,why){const row=r.checks.find(x=>x.id===id);if(!row||row.pass)throw Error("unexpected correction "+id);changes.push({id,original_pass:false,corrected_pass:!!ok,reason:why});row.pass=!!ok;}
  fix("input.targets.complete_order",eq(C.ordered_targets,Tpin),"Contract ordered_targets is the complete target-file pin, not an embedded array. All51 target/source/order checks already passed.");
  fix("graph.no_declared_cycles",G.cycles===0,"Saved cycles is the numeric count0, not an array. Edge/postorder checks independently retain acyclicity.");
  for(const row of r.rows.filter(x=>!x.pass)){
    const n=nm.get(row.saved_id),module=C.sources.find(s=>s.pin.blob===row.source.blob).module,d=pm.get(module).find(d=>d.name==="node"+String(row.position).padStart(4,"0"));
    const w=JSON.stringify(n.word);
    const expected="private theorem "+d.name+" : PZeroAncestorDead "+w+" := by\n  apply PZeroAncestorDead.step\n  · unfold BreaksSevenReflection\n    decide +kernel\n  · intro s hs\n    have htable : prefixPredecessors "+w+" = [] := by\n      decide +kernel\n    rw [htable] at hs\n    simp only [List.not_mem_nil] at hs";
    const ok=n.terminal===null&&n.rank===0&&eq(n.predecessor_ids,[])&&eq(n.predecessors,[])&&n.word.length===7&&n.word.every(v=>Number.isInteger(v)&&0<=v&&v<=18)&&(n.word[0]!==n.word[6]||n.word[1]!==n.word[5]||n.word[2]!==n.word[4])&&d.complete_text===expected&&G.postorder[row.position]===n.id;
    changes.push({row:row.position,saved_id:n.id,original_pass:false,corrected_pass:ok,reason:"Empty predecessor relation is a terminal step with saved rank0; original observer formula incorrectly required rank1."});
    row.pass=ok;
  }
  for(const c of r.chunks.filter(x=>!x.pass)){
    const s=sm.get(c.module),ds=pm.get(c.module),local=r.rows.slice(c.first_position,c.last_position+1);
    const ci=String(c.chunk).padStart(2,"0");
    const imports=["P196.Actual196SourceNineE8ThirdTwelvePZeroFramework",...c.imported_chunks.map(n=>"P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk"+String(n).padStart(2,"0"))];
    const prefix=imports.map(m=>"import "+m).join("\n")+"\n\n/-!\nBounded exact saved-graph certificate, chunk "+ci+".\nEach complete predecessor equality is an original saved row, with all ordered\noutputs retained. Known leaves use only the six named public terminal guards.\nThe conjunction export exposes all local proof terms without adding row-by-row\npublic endpoints. No accepted proof or earlier chunk is recomputed here.\n-/\nnamespace Actual196SourceNineE8ThirdTwelvePZeroCertificate\n\nopen SevenColumn\nopen Actual196SourceNineE8TwoThreeFifthCertificate\nopen Actual196SourceNineE8ThirdTwelvePZeroFramework\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 20000\nset_option maxHeartbeats 4000000\n\n";
    const bundle="theorem pzero_chunk"+ci+"_certificate :\n    "+local.map(x=>"PZeroAncestorDead "+JSON.stringify(x.word)).join(" ∧\n    ")+" := by\n  exact ⟨"+local.map(x=>"node"+String(x.position).padStart(4,"0")).join(",")+"⟩";
    const expected=prefix+ds.slice(0,-1).map(d=>d.complete_text).join("\n\n")+"\n\n"+bundle+"\n\n#print axioms pzero_chunk"+ci+"_certificate\n\nend Actual196SourceNineE8ThirdTwelvePZeroCertificate\n";
    const ok=local.every(x=>x.pass)&&ds.at(-1).complete_text===bundle&&eq(imports,s.imports)&&s.complete_source===expected;
    c.pass=ok;fix("chunk."+ci+".whole_source_template_and_all_ordered_references",ok,"All original literal/projection/template checks retained; only the empty-row rank observer was corrected.");
  }
  fix("graph.total_accounting",r.rows.every(x=>x.pass)&&r.summary.terminals===365&&r.summary.nonterminal===1132&&r.summary.edges===1664&&r.summary.max_rank===12,"Effective row dispositions incorporate the focused rank-zero correction.");
  r.summary.failed=r.checks.filter(x=>!x.pass).length;r.summary.failed_rows=r.rows.filter(x=>!x.pass).length;
  r.observer_corrections=changes;r.original_binding_report_preserved=true;r.source_changes=0;
  return r;
}
