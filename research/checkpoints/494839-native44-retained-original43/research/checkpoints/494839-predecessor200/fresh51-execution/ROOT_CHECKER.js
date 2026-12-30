function rootFresh51Review(C,H){
  const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ck=(name,ok,detail=null)=>checks.push({name,pass:!!ok,detail});
  const pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const F=p=>C.files[p],J=p=>JSON.parse(F(p).text);
  for(const rec of C.index.files)ck("whole file "+rec.path,pinEq(H.pin(F(rec.path).text),rec));
  const A=J("COMPLETE_API.json"),I=J("INPUT.json"),B=J("BOUNDARY.json");
  ck("API counts",eq(A.counts,{own:5,called:50,whole_sources:21,prints:3}));
  ck("all 21 sources",A.source_map.length===21&&A.reference_texts.length===20);
  for(const ref of A.reference_texts){ck("reference copy "+ref.module,ref.text===F(ref.path).text&&pinEq(ref.pin,H.pin(ref.text)));}
  const bytes={};for(const ref of A.source_map){const t=F(ref.path).text;bytes[ref.path]=H.utf8(t);ck("source map "+ref.module,pinEq(H.pin(t),ref.pin));}
  for(const d of [...A.own,...A.called]){
    const t=F(d.source_file).text,bs=bytes[d.source_file]||H.utf8(t),ds=H.utf8(d.full);
    ck("API source "+d.qualified_name,pinEq(H.pin(t),d.source));
    ck("API byte range "+d.qualified_name,d.end_byte-d.start_byte===ds.length&&eq(bs.slice(d.start_byte,d.end_byte),ds));
    ck("API reconstruction "+d.qualified_name,d.full===d.type+d.separator+d.body);
    for(const k of ["full","type","body"])ck("API "+k+" identity "+d.qualified_name,pinEq(H.pin(d[k]),d[k+"_pin"]));
  }
  function inverse(path,beforePath,afterPath,count){
    const inv=J(path);let t=F(beforePath).text;
    ck(path+" before",pinEq(H.pin(t),inv.before));ck(path+" operation count",inv.operations.length===count);
    for(const [i,o]of inv.operations.entries()){const n=t.split(o.before).length-1;ck(path+" forward "+i,n===o.count);t=t.split(o.before).join(o.after);}
    ck(path+" whole forward",t===F(afterPath).text&&pinEq(H.pin(t),inv.after));
    for(const [i,o]of [...inv.operations].reverse().entries()){const n=t.split(o.after).length-1;ck(path+" reverse "+i,n===o.count);t=t.split(o.after).join(o.before);}
    ck(path+" whole reverse",t===F(beforePath).text);
  }
  inverse("PROGRAM_WHOLE_INVERSE.json","history/fresh27/PROGRAM.js","PROGRAM.js",18);
  inverse("DRIVER_WHOLE_INVERSE.json","history/fresh27/RUN_ONCE.js","RUN_ONCE.js",3);
  const R=J("original/fixed55/RESULT.json"),O=J("original/fixed55/INPUT.json");
  ck("retained completed selection",R.status==="COMPLETE"&&R.query_count===55&&R.matched_queries===4&&R.unmatched_queries===51&&R.row_equalities===94050);
  const U=R.records.filter(r=>r.any_literal_match===false);
  ck("all selected misses",U.length===51&&I.roots.length===51&&I.context_table.length===51);
  ck("source depths",eq(I.natural_depths,[10,9,9,9,9,8,8,8,8,7])&&eq(I.natural_depths,B.natural_depths));
  ck("limits",eq(I.limits,{wall_ms:15000,max_nodes:52173,max_bit_obligations:52122,max_context_witnesses:26112,max_output_bytes:67108864})&&eq(I.limits,B.limits));
  ck("combinatorial bounds",51*(2**10-1)===I.limits.max_nodes&&2*51*(2**9-1)===I.limits.max_bit_obligations&&51*2**9===I.limits.max_context_witnesses);
  ck("upstream contexts",eq(I.original_context_table,O.context_table)&&I.original_context_table.length===2);
  for(let n=0;n<51;n++){
    const r=I.roots[n],c=I.context_table[n],u=U[n],o=O.query_contexts[u.query_index];
    ck("root index "+n,r.id===n&&r.endpoint_index===n&&eq(r.context_ids,[n]));
    ck("root saved literal "+n,eq(r.prefix,u.row)&&eq(r.prefix,o.row)&&r.prefix.length===10);
    ck("root original ids "+n,r.original_query_index===u.query_index&&r.original_node_id===u.original_node_id&&eq(r.original_context_ids,u.context_ids)&&eq(u.context_ids,o.context_ids));
    ck("context identity "+n,c.id===n&&c.root===n&&c.endpoint_index===n&&c.phase===36&&eq(c.prefix,r.prefix));
    ck("context saved lineage "+n,c.original_query_index===r.original_query_index&&c.original_node_id===r.original_node_id&&eq(c.original_context_ids,r.original_context_ids));
    ck("context source and code "+n,c.source_data===I.provenance.source_data.git_blob&&c.selection_result===I.provenance.selection_result.git_blob&&c.code===null&&c.code_constraint==="code.val/2=1");
  }
  ck("unique current roots",new Set(I.roots.map(r=>JSON.stringify(r.prefix))).size===51);
  ck("all66 provenance incidences",I.roots.reduce((n,r)=>n+r.original_context_ids.length,0)===66);
  const get=name=>A.called.find(d=>d.name===name);
  ck("left stock source literal",eq(JSON.parse(get("leftRows").body.trim()),I.left_rows));
  ck("51 Lean initial literal",eq(JSON.parse(get("unmatchedRows").body.trim()),I.roots.map(r=>r.prefix)));
  const domainLine=F("reference/Terminal53Finite.lean.txt").text.match(/^  \| 45 => (.*)$/m);
  ck("97 exact terminal45 rows",!!domainLine&&eq(JSON.parse(domainLine[1]),I.terminal_domain45)&&I.terminal_domain45.length===97);
  for(const [key,path]of [["program","PROGRAM.js"],["input","INPUT.json"],["complete_api","COMPLETE_API.json"],["conditional_actual_source","source/P196/W20ScalarT240/Terminal22Selected16FreshResidual36Through45Consumer.lean.txt"]])
    ck("boundary "+key,pinEq(B[key],H.pin(F(path).text)));
  ck("boundary fixed scope",B.source_phase===36&&B.terminal_phase===45&&B.roots===51&&B.release_protocol.calls===1&&B.release_protocol.retries===0&&B.release_protocol.widening===false);
  const P=F("PROGRAM.js").text,D=F("RUN_ONCE.js").text,L=F("source/P196/W20ScalarT240/Terminal22Selected16FreshResidual36Through45Consumer.lean.txt").text;
  const rootsLiteral=P.match(/const exactRoots=(\[[^\n]+\]);/),idsLiteral=P.match(/const exactOriginIds=(\[[^\n]+\]);/);
  ck("program exact roots",!!rootsLiteral&&eq(JSON.parse(rootsLiteral[1]),I.roots.map(r=>r.prefix)));
  ck("program exact lineage",!!idsLiteral&&eq(JSON.parse(idsLiteral[1]),I.roots.map(r=>[r.original_query_index,r.original_node_id,r.original_context_ids])));
  const pOld=F("history/fresh27/PROGRAM.js").text;
  for(const [a,b]of [["  const div =","  // Exact full oneGuard"],["  const partialEdgeParts =","  const depth="]]){
    ck("unchanged physical block "+a,P.slice(P.indexOf(a),P.indexOf(b))===pOld.slice(pOld.indexOf(a),pOld.indexOf(b)));
  }
  const guard=P.slice(P.indexOf("  const oneGuardParts="),P.indexOf("  const partialEdgeParts ="));
  ck("full late guard range",guard.includes('ck(37<=t && t<=45,"GUARD_OUTSIDE_FROZEN_PHASES")'));
  ck("drop-last actual guard",guard.includes("q.slice(0,Math.max(0,q.length-1))")&&guard.includes("prefix4=base.slice(0,4)"));
  ck("both terminal45 tests",(guard.match(/input\.terminal_domain45\.some/g)||[]).length===2&&guard.includes("!equal(prefix4,[4,5,10,9])"));
  ck("no phase extrapolation",P.includes("for(let s=36;s<45;s++)")&&P.includes("for(const eta of [0,1])")&&P.includes("physical.value&&guard.value?before:[]"));
  ck("complete bit accounting",P.includes("edges.length===2*nodes.filter(n=>n.phase<45).length"));
  ck("new 9-edge witnesses",P.includes("path.length!==9")&&P.includes("original_context_ids:input.context_table[c].original_context_ids"));
  ck("partial root nonadoption",P.includes('"UNKNOWN_PARTIAL"')&&P.includes("adoptable:complete && finalFailure===null"));
  ck("serialization retention",P.indexOf('retain({stage:"SERIALIZED_CANDIDATE"')<P.indexOf('ck(text.length<=limits.max_output_bytes')&&P.includes('retain({stage:"PRE_SERIALIZATION"'));
  ck("no native or acquisition",!/\bfetch\s*\(|\btools\.|\brequire\s*\(|native_decide/.test(P));
  for(const w of ["REMOTE_MARKERS_REQUIRED","SINGLE_CALL_ONLY","RELEASE_DRIVER","CONSUMED_RELEASE","FAILED_NO_AUTOMATIC_RETRY","FINAL_OUTCOME"])
    ck("driver retained control "+w,D.includes(w));
  ck("driver exact attempt",D.includes('boundary.attempt==="fresh-residual36-through45-01"'));
  ck("source 5 declarations",A.own.length===5&&(L.match(/^#print axioms /gm)||[]).length===3&&!/\b(sorry|admit|axiom|native_decide)\b/.test(L.replace(/^#print axioms .*$/gm,"")));
  ck("certificate honest open fields",L.includes("seed_cover :")&&L.includes("steps : ∀ s : Nat, 36≤s → s≤44")&&L.includes("(hempty : forestMembers (cert.forest 45)=[])"));
  for(let s=36;s<=44;s++){
    ck("same actual step "+s,L.includes("exact caps_forest_forward_mem width rows hc b hb\n      "+s+" (by decide) "+I.natural_depths[s-36]+" (by decide) (by omega)")&&L.includes("(cert.steps "+s+" (by decide) (by decide))"));
    ck("same actual guard "+(s+1),L.includes("rw [← oneGuard_late_eq "+(s+1)+" (by decide) (by decide)]")&&L.includes("exact guards "+(s+1)+" (by decide) (by decide)"));
  }
  const endpoint=A.own.find(r=>r.name==="caps_residual24_certificate_endpoint"),exclusion=A.own.find(r=>r.name==="caps_residual24_excluded_of_empty");
  for(const d of [endpoint,exclusion])for(const token of ["(cert : Certificate)","(hw15 : 15≤width)","(code : Fin 8)","(hremaining : code.val/2=1)","highCarry (b+22)","highCarry (b+23)","highCarry (b+24)","residual24Rows"])
    ck("same actual premise "+d.name+" "+token,d.type.includes(token));
  return {schema:"p196-fresh51-root-independent-source-control-comparison-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_CONTROL_ONLY":"FAIL_SOURCE_CONTROL",checks:checks.length,failures:checks.filter(c=>!c.pass),records:checks,qualification:{query_calls:0,guard_calls:0,transition_calls:0,native_calls:0,old_query_replays:0,new_Lean_status:"SOURCE_ONLY_NATIVE_PENDING",global_verdict:"UNDECIDED"}};
}