function pzeroSourcePeer(C,T,B,F,A,I,P,H){
  const J=JSON.stringify,eq=(a,b)=>J(a)===J(b),checks=[],rows=[],chunks=[],bindings=[];
  const ck=(id,ok,evidence)=>{checks.push({id,pass:!!ok,...(evidence===undefined?{}:{evidence})});};
  const byModule=new Map(B.map(r=>[r.module,r]));
  const sourceIndex=new Map(C.sources.map((s,i)=>[s.module,i]));
  const sourceMap=new Map(C.sources.map(s=>[s.module,s]));
  const declMap=new Map(P.map(s=>[s.module,s.decls]));
  const G=C.saved_graph.complete_selected_forest,N=new Map(G.nodes.map(n=>[n.id,n]));
  const pos=new Map(G.postorder.map((id,i)=>[id,i]));
  const z2=n=>String(n).padStart(2,"0"),z4=n=>String(n).padStart(4,"0");
  const word=w=>J(w);
  const guard=w=>[
    w[0]===1&&w[1]===2&&w[2]>=12,
    w[0]===3&&w[1]===8&&w[2]>=16,
    w[0]===3&&w[1]===2,
    w[0]===1&&w[1]===10&&w[2]<8,
    w[0]===1&&w[1]>=11,
    w[0]===3&&w[1]>=13
  ];
  const projection=(row,fromChunk)=>{
    const c=Math.floor(row/32),offset=row%32,len=Math.min(32,G.postorder.length-c*32);
    if(c===fromChunk)return "node"+z4(row);
    return "pzero_chunk"+z2(c)+"_certificate"+".2".repeat(offset)+(offset===len-1?"":".1");
  };
  ck("input.forest.complete_literal",eq(G,F.forest));
  ck("input.api.complete_documents",eq(C.defining_documents,A.documents));
  ck("input.targets.complete_order",eq(C.ordered_targets,T));
  ck("input.counts",C.sources.length===51&&T.length===51&&G.nodes.length===1497&&G.postorder.length===1497);
  ck("graph.unique_nodes_words_order",N.size===1497&&pos.size===1497&&new Set(G.nodes.map(n=>word(n.word))).size===1497);
  ck("graph.no_declared_cycles",Array.isArray(G.cycles)&&G.cycles.length===0);
  for(let i=0;i<C.sources.length;i++){
    const s=C.sources[i],t=T[i],ds=declMap.get(s.module)||[];
    const actualImports=[...s.complete_source.matchAll(/^import ([^\r\n]+)$/gm)].map(m=>m[1]);
    const actualPrints=[...s.complete_source.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(m=>m[1].includes(".")?m[1]:s.namespace+"."+m[1]);
    const publics=ds.filter(d=>d.kind==="theorem"&&d.visibility==="public").map(d=>s.namespace+"."+d.name);
    const pin=H(s.complete_source);
    ck("source."+i+".binding",eq(pin,s.pin)&&eq(pin,t.source)&&s.module===t.module&&s.namespace===t.namespace,{module:s.module,pin});
    ck("source."+i+".ordered_api",eq(actualImports,s.imports)&&eq(actualImports,t.imports)&&eq(actualPrints,s.ordered_public_endpoints)&&eq(publics,actualPrints)&&eq(t.endpoints,actualPrints)&&eq(t.ordered_public_endpoints,actualPrints)&&eq(t.ordered_audit_endpoints,actualPrints));
    ck("source."+i+".fresh",!byModule.has(s.module)&&t.current_source_invocations===0&&t.prior_source_invocation_count===0&&t.native_status==="NEVER_STARTED"&&t.expected_object===null);
    ck("source."+i+".source_span_coverage",ds.every(d=>s.complete_source.slice(d.start,d.end)===d.complete_text));
    ck("source."+i+".policy",s.complete_source.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 20000\nset_option maxHeartbeats 4000000")&&!/\b(?:sorry|admit|unsafe|native_decide)\b/.test(s.complete_source));
    ck("source."+i+".topology",actualImports.every(m=>byModule.has(m)||(sourceIndex.has(m)&&sourceIndex.get(m)<i)));
    for(const dep of t.current_direct_dependencies){
      const earlier=sourceMap.get(dep.module),old=byModule.get(dep.module);
      const good=earlier?eq(dep.source,earlier.pin):!!old&&eq(dep.source,old.source)&&(dep.object===null||eq(dep.object,old.object));
      ck("source."+i+".dependency."+dep.module,good);
    }
  }
  for(const d of C.defining_documents){
    ck("document."+d.module,eq(H(d.raw),d.pin)&&eq(d.pin,byModule.get(d.module)?.source));
    for(const a of d.selected){
      const text=d.raw.slice(a.start_utf16,a.end_utf16);
      ck("api."+a.qualified_name,eq(H(text),a.span_identity)&&text===a.complete_declaration&&eq(H(a.header),a.header_identity));
      bindings.push({module:d.module,source:d.pin,name:a.qualified_name,visibility:a.visibility,start_utf16:a.start_utf16,end_utf16:a.end_utf16,complete_span:a.span_identity,header:a.header_identity});
    }
  }
  for(const r of I.accepted443_rows){
    const b=byModule.get(r.module);
    ck("accepted443."+r.module,!!b&&eq(r.source,b.source)&&eq(r.object,b.object)&&eq(r.imports,b.imports));
  }
  const overlay=[];
  for(const r of I.passed081_supplemental_rows){
    const b=byModule.get(r.module);
    ck("accepted081."+r.module,!!b&&eq(r.source,b.source)&&eq(r.imports,b.imports)&&r.object===null&&r.root_reported_object.blob===b.object.blob&&r.root_reported_object.bytes===b.object.bytes);
    if(b)overlay.push({module:r.module,original_source:r.source,original_object:r.object,original_status:r.status,bound_source:b.source,bound_object:b.object,imports:b.imports,authority:"EXACT_ACCEPTED454_ROW; original null retained"});
  }
  const providerSet=new Set([...I.accepted443_rows,...I.passed081_supplemental_rows].map(r=>r.module));
  const needed=new Set();
  function visit(m){if(sourceMap.has(m))return;if(needed.has(m))return;const b=byModule.get(m);if(!b)return;needed.add(m);for(const x of b.imports)if(x.startsWith("P196."))visit(x);}
  for(const s of C.sources)for(const m of s.imports)visit(m);
  ck("accepted.complete_current_closure",needed.size===148&&needed.size===providerSet.size&&[...needed].every(m=>providerSet.has(m)));
  const rootExpected=[[18,2,12,8,8,0,9],[18,2,12,8,17,0,9],[18,2,12,8,17,0,18]];
  ck("graph.root_scope",eq(G.roots.map(r=>r.word),rootExpected));
  const terminalTotals=[0,0,0,0,0,0];
  let edges=0,terminals=0,active=0,maxRank=0;
  for(let ci=0;ci<47;ci++){
    const sm="P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk"+z2(ci);
    const s=sourceMap.get(sm),ds=declMap.get(sm),local=ds.slice(0,-1),bd=ds.at(-1);
    const ids=G.postorder.slice(ci*32,ci*32+32),proofs=[],cross=new Set();
    let chunkOk=eq(s.row_ids,ids)&&local.length===ids.length&&bd.name==="pzero_chunk"+z2(ci)+"_certificate";
    for(let j=0;j<ids.length;j++){
      const index=ci*32+j,n=N.get(ids[j]),d=local[j],refs=[];
      const w=word(n.word),head="private theorem node"+z4(index)+" : PZeroAncestorDead "+w+" := by\n";
      let expected=head,mode,checksHere=[];
      if(n.terminal!==null){
        mode="known";
        expected+="  apply PZeroAncestorDead.known\n  unfold KnownThreePrefix\n  decide +kernel";
        terminals++;const which=guard(n.word);which.forEach((x,k)=>{if(x)terminalTotals[k]++;});
        checksHere.push(which.some(Boolean),n.predecessor_ids.length===0,n.predecessors===null,n.rank===0);
      }else{
        mode="step";active++;edges+=n.predecessor_ids.length;
        const prev=n.predecessor_ids.map(id=>N.get(id));
        const mapped=prev.map(x=>x?.word);
        refs.push(...n.predecessor_ids.map(id=>projection(pos.get(id),ci)));
        for(const id of n.predecessor_ids){const pc=Math.floor(pos.get(id)/32);if(pc!==ci)cross.add(pc);}
        checksHere.push(eq(n.predecessors,mapped),n.word[0]!==n.word[6]||n.word[1]!==n.word[5]||n.word[2]!==n.word[4],prev.every(x=>x&&pos.get(x.id)<index&&x.rank<n.rank),n.rank===1+Math.max(0,...prev.map(x=>x.rank)));
        expected+="  apply PZeroAncestorDead.step\n  · unfold BreaksSevenReflection\n    decide +kernel\n  · intro s hs\n    have htable : prefixPredecessors "+w+" = "+word(n.predecessors)+" := by\n      decide +kernel\n    rw [htable] at hs\n";
        if(refs.length===0)expected+="    simp only [List.not_mem_nil] at hs";
        else expected+="    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs\n    rcases hs with "+refs.map(()=>"rfl").join(" | ")+"\n"+refs.map(r=>"    · exact "+r).join("\n");
      }
      checksHere.push(n.word.length===7,n.word.every(x=>Number.isInteger(x)&&0<=x&&x<=18),d.name==="node"+z4(index),d.visibility==="private",d.complete_text===expected);
      maxRank=Math.max(maxRank,n.rank);
      const ok=checksHere.every(Boolean);chunkOk&&=ok;proofs.push(expected);
      rows.push({position:index,saved_id:n.id,word:n.word,kind:mode,rank:n.rank,source:s.pin,complete_declaration:d.complete_pin,predecessor_ids:n.predecessor_ids,ordered_proof_references:refs,pass:ok});
    }
    const bundle="theorem pzero_chunk"+z2(ci)+"_certificate :\n    "+ids.map(id=>"PZeroAncestorDead "+word(N.get(id).word)).join(" ∧\n    ")+" := by\n  exact ⟨"+ids.map((_,j)=>"node"+z4(ci*32+j)).join(",")+"⟩";
    const imports=["P196.Actual196SourceNineE8ThirdTwelvePZeroFramework",...[...cross].sort((a,b)=>a-b).map(x=>"P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk"+z2(x))];
    const prefix=imports.map(m=>"import "+m).join("\n")+"\n\n/-!\nBounded exact saved-graph certificate, chunk "+z2(ci)+".\nEach complete predecessor equality is an original saved row, with all ordered\noutputs retained. Known leaves use only the six named public terminal guards.\nThe conjunction export exposes all local proof terms without adding row-by-row\npublic endpoints. No accepted proof or earlier chunk is recomputed here.\n-/\nnamespace Actual196SourceNineE8ThirdTwelvePZeroCertificate\n\nopen SevenColumn\nopen Actual196SourceNineE8TwoThreeFifthCertificate\nopen Actual196SourceNineE8ThirdTwelvePZeroFramework\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 20000\nset_option maxHeartbeats 4000000\n\n";
    const expectedSource=prefix+proofs.join("\n\n")+"\n\n"+bundle+"\n\n#print axioms pzero_chunk"+z2(ci)+"_certificate\n\nend Actual196SourceNineE8ThirdTwelvePZeroCertificate\n";
    chunkOk&&=bd.complete_text===bundle&&eq(imports,s.imports)&&expectedSource===s.complete_source;
    ck("chunk."+z2(ci)+".whole_source_template_and_all_ordered_references",chunkOk,{rows:ids.length,source:s.pin});
    chunks.push({chunk:ci,module:sm,source:s.pin,rows:ids.length,first_position:ci*32,last_position:ci*32+ids.length-1,imported_chunks:[...cross].sort((a,b)=>a-b),bundle:bd.complete_pin,header:bd.header_pin,pass:chunkOk});
  }
  const aggregation=sourceMap.get("P196.Actual196SourceNineE8ThirdTwelvePZeroCertificate");
  const aggregateRefs=[...aggregation.complete_source.matchAll(/using (pzero_chunk\d+_certificate(?:\.[12])+)/g)].map(m=>m[1]);
  ck("roots.exact_bundle_projections",eq(aggregateRefs,G.roots.map(r=>projection(pos.get(r.id),-1))),{actual:aggregateRefs});
  ck("graph.total_accounting",rows.length===1497&&terminals===365&&active===1132&&edges===1664&&maxRank===12&&rows.every(r=>r.pass));
  const copies=C.attributed_helper_copies.names.map(name=>{
    const now=declMap.get("P196.Actual196SourceNineE8ThirdTwelvePZeroActual").find(d=>d.name===name);
    const old=C.defining_documents.find(d=>d.module==="P196.Actual196SourceNineE8ThirdTwelveRestriction").selected.find(d=>d.name===name);
    const ok=now.complete_text===old.complete_declaration;ck("private_copy."+name,ok);
    return{name,current:now.complete_pin,old:old.span_identity,pass:ok};
  });
  return {schema:"P196.Cap.PZeroPeerFocusedBindings.v1",scope:"Current source templates, literal saved rows, ordered proof references, exact current APIs and accepted454 metadata only",checks,rows,chunks,api_bindings:bindings,accepted081_overlay:overlay,copies,summary:{checks:checks.length,failed:checks.filter(x=>!x.pass).length,row_dispositions:rows.length,failed_rows:rows.filter(x=>!x.pass).length,chunks:chunks.length,sources:C.sources.length,declarations:P.reduce((n,s)=>n+s.decls.length,0),exports:T.reduce((n,t)=>n+t.endpoints.length,0),accepted_closure:needed.size,terminal_guards:terminalTotals,rows:rows.length,terminals,nonterminal:active,edges,max_rank:maxRank,kernel_finite_decisions:2*active+terminals},operations:{inverse_calls:0,native_calls:0,author_checker_calls:0,author_generator_calls:0,object_codecs:0}};
}
