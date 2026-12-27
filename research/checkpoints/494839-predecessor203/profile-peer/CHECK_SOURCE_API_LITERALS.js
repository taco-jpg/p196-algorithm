function independentlyReviewLive118Profile(docs,index,api,H) {
  const rows=[], byPath=new Map(docs.map(d=>[d.path,d]));
  const get=p=>{const d=byPath.get(p);if(!d)throw Error("Missing retained file "+p);return d;};
  const obj=p=>JSON.parse(get(p).text), pinKeys=["git_blob","bytes","sha256"];
  const pin=p=>Object.fromEntries(pinKeys.map(k=>[k,p[k]]));
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const brief=v=>{const s=JSON.stringify(v);return s.length<=220?v:{json_pin:H.pin(s)};};
  const ck=(id,pass,evidence={})=>rows.push({id,status:pass?"PASS":"FAIL",...evidence});
  const eq=(id,a,b)=>ck(id,same(a,b),same(a,b)?{value:brief(a)}:{actual:a,expected:b});
  const compact=s=>s.replace(/\s+/g," ").trim();
  const si=obj("SOURCE_INDEX.json"),profile=obj("inputs/ORIGINAL_DERIVED_PROFILE.json");
  const own=new Map(api.own.map(r=>[r.name,r])),sourceMap=new Map(api.source_map.map(r=>[r.path,r]));
  eq("boundary.files",docs.length,41);eq("boundary.index_files",index.files.length,41);
  eq("boundary.own",api.own.length,95);eq("boundary.retained",api.retained.length,88);
  eq("boundary.source_map",api.source_map.length,17);
  for(const f of index.files){
    const d=get(f.path),actual=H.pin(d.text);
    for(const k of pinKeys)eq("file."+f.path+"."+k,actual[k],f[k]);
    ck("file."+f.path+".readback",d.remote_readback===true||d.remote_full_readback===true);
  }
  const names=new Set();
  for(const [group,records]of[["own",api.own],["retained",api.retained]]){
    for(let i=0;i<records.length;i++){
      const r=records[i],key=group+"."+i+"."+r.qualified_name,d=get(r.source_file);
      const sourcePin=r.source_pin||r.source,start=r.start_utf8??r.start_byte,end=r.end_utf8??r.end_byte;
      eq(key+".source_pin",pin(H.pin(d.text)),pin(sourcePin));
      eq(key+".reconstruction",r.type+r.separator+r.body,r.full);
      for(const field of["full","type","body"])eq(key+"."+field+"_pin",pin(H.pin(r[field])),pin(r[field+"_pin"]));
      const sb=H.utf8(d.text),fb=H.utf8(r.full);
      ck(key+".span_bounds",Number.isInteger(start)&&Number.isInteger(end)&&start>=0&&end>=start&&end<=sb.length,{start,end});
      ck(key+".span_bytes",end-start===fb.length&&fb.every((v,j)=>sb[start+j]===v),{source_file:r.source_file,start,end,full_pin:r.full_pin});
      const matches=[...d.text.matchAll(new RegExp("^"+(group==="own"?"(?:private\\\\s+)?(?:def|abbrev|theorem|lemma)":"(?:private\\\\s+)?(?:def|abbrev|theorem|lemma|inductive|structure)")+"\\s+"+r.name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+"\\b","gm"))];
      const at=d.text.indexOf(r.full);
      ck(key+".whole_source_contains",at>=0);
      const before=at>=0?d.text.slice(0,at):"",ns=[];
      for(const m of before.matchAll(/^(namespace|end)\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$/gm)){
        if(m[1]==="namespace")ns.push(m[2]);else ns.pop();
      }
      const q=[...ns,r.name].join(".");
      eq(key+".qualified_source_namespace",r.qualified_name,q);
      if(r.module)eq(key+".physical_module",r.module,sourceMap.get(r.source_file)?.module);
      if(group==="own"){ck(key+".unique",!names.has(r.qualified_name));names.add(r.qualified_name);}
    }
  }
  const importedOrigins=[];
  for(const p of["reference/LATE_COMPLETE_API.json","reference/OBSTRUCTION_COMPLETE_API.json"]){
    const a=obj(p);importedOrigins.push(...(a.own||[]),...(a.called||[]));
  }
  for(let i=0;i<api.retained.length;i++){
    const r=api.retained[i];
    const origin=importedOrigins.find(o=>o.qualified_name===r.qualified_name&&o.full===r.full);
    ck("retained.origin."+i,!!origin,{qualified_name:r.qualified_name});
    if(origin){
      for(const k of["type","separator","body","full_pin","type_pin","body_pin"])
        eq("retained.origin."+i+"."+k,r[k],origin[k]);
    }
  }
  const modules=new Map(api.source_map.map(s=>[s.module,s]));
  const build=new Map(si.build_order.map((m,i)=>[m,i]));
  eq("sources.seven",si.sources.length,7);eq("sources.ten_references",si.retained_sources.length,10);
  eq("sources.order",si.build_order,si.sources.map(s=>s.module));
  let prints=0;
  for(const sm of api.source_map){
    const d=get(sm.path);
    eq("source_map."+sm.module,pin(H.pin(d.text)),pin(sm));
    const expected=sm.path.replace(/^source\//,"").replace(/\.lean(?:\.txt)?$/,"").replace(/\//g,".");
    eq("physical_name."+sm.module,sm.module,expected);
  }
  for(const s of si.sources){
    const text=get(s.path).text,imports=[...text.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]);
    const commands=[...text.matchAll(/^#print axioms\s+(.+)$/gm)].map(m=>m[0]);
    const declarations=api.own.filter(r=>r.source_file===s.path);
    eq("source."+s.module+".imports",imports,s.imports);
    eq("source."+s.module+".prints",commands,s.printed_commands);
    eq("source."+s.module+".print_names",commands.map(x=>si.namespace+"."+x.replace(/^#print axioms\s+/,"")),s.printed_declarations);
    eq("source."+s.module+".declarations",declarations.map(d=>d.qualified_name),s.declarations);
    eq("source."+s.module+".status",s.status,"NOT_INVOKED");
    ck("source."+s.module+".safe_proof_forms",!/\b(?:sorry|admit|axiom|native_decide|unsafe|run_tac)\b/.test(text));
    for(const setting of["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 8000000","set_option maxRecDepth 10000"])
      ck("source."+s.module+"."+setting,text.includes(setting));
    for(const m of imports){
      ck("source."+s.module+".import_resolves."+m,modules.has(m));
      if(build.has(m))ck("source."+s.module+".topological."+m,build.get(m)<build.get(s.module));
    }
    prints+=commands.length;
  }
  eq("sources.total_prints",prints,41);
  function parseLiteral(text){
    let i=0;const ws=()=>{while(i<text.length&&/\s/.test(text[i]))i++;};
    function value(){
      ws();const c=text[i];
      if(c==="["||c==="("){i++;const close=c==="["?"]":")",a=[];ws();
        if(text[i]===close){i++;return a;}
        for(;;){a.push(value());ws();if(text[i]===close){i++;break;}
          if(text[i++]!==",")throw Error("Literal separator");}
        if(c==="("&&a.length!==3)throw Error("Expected exact triple");return a;
      }
      const m=/^(0|[1-9][0-9]*)/.exec(text.slice(i));if(!m)throw Error("Nonliteral token");
      i+=m[0].length;const n=Number(m[0]);if(!Number.isSafeInteger(n))throw Error("Nat outside safe range");return n;
    }
    const result=value();ws();if(i!==text.length)throw Error("Trailing literal source");return result;
  }
  const literals={};for(const r of api.own.filter(r=>/^(reachable|live|edges)\d+$/.test(r.name)))literals[r.name]=parseLiteral(r.body);
  eq("literal.count",Object.keys(literals).length,50);
  eq("profile.schema",profile.schema,"p196-root118-saved-dag-profile-v1");
  eq("profile.identity",[profile.context,profile.root,profile.source_node],[485,118,118]);
  eq("profile.phases",profile.profile.map(p=>p.phase),Array.from({length:17},(_,i)=>i+53));
  eq("profile.operations",profile.operations,{transition_evaluations:0,guard_evaluations:0,query_invocations:0});
  const stageSummaries=[];let nr=0,nl=0,ne=0;const globalIds=new Set(),allEdgeIds=new Set();
  for(let j=0;j<profile.profile.length;j++){
    const p=profile.profile[j],s=p.phase,depth=5-Math.floor((s-53)/4);
    const src=new Map(p.reachable.map(r=>[r.id,r.prefix])),live=new Map(p.successful.map(r=>[r.id,r.prefix]));
    nr+=p.reachable.length;nl+=p.successful.length;
    eq("profile."+s+".reachable",literals["reachable"+s],p.reachable.map(r=>r.prefix));
    eq("profile."+s+".live",literals["live"+s],p.successful.map(r=>r.prefix));
    for(const r of p.reachable){
      ck("profile."+s+"."+r.id+".unique",!globalIds.has(r.id));globalIds.add(r.id);
      eq("profile."+s+"."+r.id+".depth",r.prefix.length,depth);
      ck("profile."+s+"."+r.id+".nat_digits",r.prefix.every(n=>Number.isInteger(n)&&n>=0&&n<=18));
    }
    for(const r of p.successful)eq("profile."+s+"."+r.id+".retained_live",src.get(r.id),r.prefix);
    if(s<69){
      const next=new Map(profile.profile[j+1].reachable.map(r=>[r.id,r.prefix])),nextLive=new Map(profile.profile[j+1].successful.map(r=>[r.id,r.prefix]));
      const triples=p.successful_edges.map(e=>{
        const key="profile.edge."+e.id;
        ck(key+".unique",!allEdgeIds.has(e.id));allEdgeIds.add(e.id);
        ck(key+".source",src.has(e.source)&&live.has(e.source));
        ck(key+".inlet",e.eta===0||e.eta===1,{value:e.eta});
        eq(key+".next_reachable",next.get(e.target),e.destination);
        eq(key+".next_live",nextLive.get(e.target),e.destination);
        return[src.get(e.source),e.eta,e.destination];
      });
      eq("profile."+s+".edges",literals["edges"+s],triples);ne+=triples.length;
      for(const d of["forward","backward"]){
        const r=own.get(d+s),expected=d==="forward"
          ?`theorem forward${s} : forwardClaim ${s} reachable${s} reachable${s+1}`
          :`theorem backward${s} : backwardClaim ${s} reachable${s} live${s} live${s+1} edges${s}`;
        eq("finite."+d+s+".type",compact(r.type),expected);
        eq("finite."+d+s+".proof",r.body,`by\n  unfold ${d}Claim\n  decide`);
      }
    }else eq("profile.terminal.edges",p.successful_edges,[]);
    stageSummaries.push({phase:s,depth,reachable:p.reachable.length,live:p.successful.length,edges:p.successful_edges.length});
  }
  eq("profile.counts",[nr,nl,ne],[167,28,40]);
  eq("profile.recorded_counts",[profile.reachable_nodes,profile.coreachable_nodes,profile.coreachable_edges],[167,28,40]);
  eq("profile.root",literals.reachable53,[[12,14,12,6,9]]);
  eq("profile.terminal_reachable",literals.reachable69,[[12]]);
  eq("profile.terminal_live",literals.live69,literals.reachable69);
  eq("profile.pairs_each_direction",(nr-1)*2,332);
  const inverse=obj("DATA_COMMENT_INVERSE.json"),old=get("history/ORIGINAL_LITERAL_DRAFT.lean.txt").text,current=get(si.sources[0].path).text;
  eq("comment.old_pin",pin(H.pin(old)),pin(inverse.old_source));
  eq("comment.new_pin",pin(H.pin(current)),pin(inverse.current_source));
  let forward=old,back=current;
  for(const op of inverse.operations){
    eq("comment.forward_occurrences",forward.split(op.before).length-1,1);forward=forward.replace(op.before,op.after);
    eq("comment.reverse_occurrences",back.split(op.after).length-1,1);back=back.replace(op.after,op.before);
  }
  eq("comment.whole_forward",forward,current);eq("comment.whole_reverse",back,old);
  for(const r of api.own.filter(r=>r.source_file===si.sources[0].path))ck("comment.declaration_preserved."+r.name,old.includes(r.full));
  const actual=own.get("caps_profile_and_carries").body,supportForward=own.get("caps_forward").body,supportBack=own.get("caps_backward").body;
  eq("support.nextPrefix",compact(own.get("nextPrefix").body),"(partialRaw s q c).drop (advance s)");
  eq("support.actualInward",compact(own.get("actualInward").body),"(norm ((rows.getD (b + s) []).drop k).reverse (scalarCarry (b + s))).2");
  eq("support.forwardClaim",compact(own.get("forwardClaim").body),"∀ c : Fin 2, srcs.all (fun q => decide ( partialEdgeB s q (nextPrefix s q c.val) c.val = true → LatePrefixTransport.headGuard (s + 1) (nextPrefix s q c.val) = true → nextPrefix s q c.val ∈ dsts)) = true");
  eq("support.backwardClaim",compact(own.get("backwardClaim").body),"∀ c : Fin 2, srcs.all (fun q => decide ( partialEdgeB s q (nextPrefix s q c.val) c.val = true → nextPrefix s q c.val ∈ liveNext → q ∈ liveHere ∧ (q, c.val, nextPrefix s q c.val) ∈ edgeRows)) = true");
  ck("support.actual_head_guard",supportForward.includes("LatePrefixTransport.caps_late_head_guard width rows hc b hb")&&supportForward.includes("(k - advance s) hnext0"));
  ck("support.actual_inward_definition",supportBack.includes("let inward := actualInward rows b s k"));
  ck("support.actual_partial_edge",supportBack.includes("width rows hc b hb s hs0 hs1 k hk0 hkw"));
  ck("support.actual_bit_bound",supportBack.includes("let c : Fin 2 := ⟨inward, Nat.lt_succ_of_le hf.1⟩"));
  ck("support.actual_target_rewrite",supportBack.includes("rw [hf.2] at he hnext ⊢"));
  ck("support.complete_backward_implication",supportBack.includes("(List.all_eq_true.mp (hstep c) _ hsrc)")&&supportBack.includes("exact certificate he hnext"));
  const directExpected=[
    "W20ScalarT240.LatePrefixTransport.caps_late_guarded_forward_mem",
    "W20ScalarT240.LatePrefixTransport.caps_late_head_guard",
    "W20ScalarT240.LatePrefixTransport.caps_late_partial_edge",
    "W20ScalarT240.ActualPrefixForward.partial_edge_forward",
    "W20ScalarT240.Terminal22Selected16Live118Obstruction.caps_profile54_58_excluded"
  ];
  const direct=api.direct_project_calls.map(x=>typeof x==="string"?x:x.qualified_name||x.name);
  eq("api.direct_calls",direct,directExpected);
  for(const q of directExpected)ck("api.direct_available."+q,api.retained.some(r=>r.qualified_name===q));
  for(let s=53;s<=68;s++){
    const k=5-Math.floor((s-53)/4),n=s+1,nextK=5-Math.floor((n-53)/4);
    const f=`have r${n} : (rows.getD (b + ${n}) []).take ${nextK} ∈ reachable${n} := caps_forward width rows hc b hb ${s} (by decide) (by decide) ${k} (by decide) (by omega) (by decide) reachable${s} reachable${n} r${s} forward${s}`;
    const b=`have back${s} := caps_backward width rows hc b hb ${s} (by decide) (by decide) ${k} (by decide) (by omega) reachable${s} live${s} live${n} edges${s} r${s} ${s===68?"l69":"back"+n+".1"} backward${s}`;
    ck("actual.forward."+s,compact(actual).includes(f),{source_depth:k,target_depth:nextK});
    ck("actual.backward."+s,compact(actual).includes(b),{source_depth:k,target_depth:nextK});
  }
  eq("actual.forward_count",(actual.match(/caps_forward width rows hc b hb /g)||[]).length,16);
  eq("actual.backward_count",(actual.match(/caps_backward width rows hc b hb /g)||[]).length,16);
  for(const[s,row]of[[54,[5,10,5,14,9]],[55,[7,6,6,10,4]],[56,[14,12,13,0,9]],[58,[16,14,9,1]]]){
    eq("actual.singleton."+s,literals["live"+s],[row]);
    ck("actual.singleton_proof."+s,actual.includes(`[live${s}, List.mem_cons, List.not_mem_nil, or_false] using back${s}.1`));
  }
  for(const[s,c]of[[53,1],[54,0],[55,0],[56,1],[57,1]]){
    eq("actual.inlet_edges."+s,literals["edges"+s].map(e=>e[1]),[c]);
    eq("actual.inlet_type."+s,compact(own.get("edge"+s+"_inlet").type),`theorem edge${s}_inlet (q z : List Nat) (c : Nat) (h : (q,c,z)∈edges${s}) : c=${c}`);
    ck("actual.inlet_use."+s,actual.includes(`edge${s}_inlet _ _ _ back${s}.2`));
    ck("actual.inlet_pair_projection."+s,own.get("edge"+s+"_inlet").body.endsWith("exact h.2.1"));
  }
  ck("actual.width5_profile",own.get("caps_profile_and_carries").type.includes("(hw5 : 5 ≤ width)"));
  eq("actual.width6_endpoint",compact(own.get("caps_root118_excluded").type),"theorem caps_root118_excluded (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true) (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw6 : 6 ≤ width) (h53 : (rows.getD (b + 53) []).take 5 = [12,14,12,6,9]) : False");
  eq("actual.final_obstruction_call",compact(own.get("caps_root118_excluded").body),"by have hp := caps_profile_and_carries width rows hc b hb (by omega) h53 exact Terminal22Selected16Live118Obstruction.caps_profile54_58_excluded width rows hc b hb hw6 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1");
  ck("actual.no_extra_public_premises",!/\b(?:h27|h36|CaseFacts|ProviderCertificate|selectedFutureCodeDomain)\b/.test(own.get("caps_root118_excluded").type));
  const quals=obj("QUALIFICATIONS.json");
  eq("qualifications.sources",quals.current_sources.map(s=>[s.module,s.git_blob,s.status]),si.sources.map(s=>[s.module,s.git_blob,"NOT_INVOKED"]));
  eq("qualifications.obstruction_native",quals.obstruction.native,"NOT_INVOKED");
  ck("qualifications.custody_boundary",quals.late_prefix.qualification.includes("raw decode/install mandatory pending"));
  ck("qualifications.novelty",quals.novelty.claim.includes("no first computational discovery claim"));
  const receipt=obj("GENERATION_RECEIPT.json"),boundary=obj("GENERATION_BOUNDARY.json");
  eq("lineage.receipt_sources",receipt.sources.map(s=>[s.path,s.module,...pinKeys.map(k=>s[k])]),si.sources.map(s=>[s.path,s.module,...pinKeys.map(k=>s[k])]));
  eq("lineage.boundary_pin",pin(receipt.boundary),pin(H.pin(get("GENERATION_BOUNDARY.json").text)));
  eq("lineage.generator_pin",pin(receipt.generator),pin(H.pin(get("GENERATOR.js").text)));
  eq("lineage.profile_pin",pin(receipt.inputs.profile),pin(H.pin(get("inputs/ORIGINAL_DERIVED_PROFILE.json").text)));
  eq("lineage.draft_pin",pin(receipt.inputs.literal_draft),pin(H.pin(old)));
  for(const[label,value]of[["boundary",boundary.operations],["receipt",receipt.operations],["qualification",quals.operations]])
    eq("lineage.operations."+label,value,{transition_evaluations:0,guard_evaluations:0,query_invocations:0,native_invocations:0});
  const failed=rows.filter(r=>r.status==="FAIL");
  return {schema:"p196-live118-profile-independent-source-api-literal-review-v1",
    status:failed.length?"REVIEWER_COMPARISON_FINDINGS_RETAINED":"SOURCE_MATH_API_SAVED_LITERAL_PEER_PASS_NATIVE_PENDING",
    counts:{checks:rows.length,pass:rows.length-failed.length,failed:failed.length,author_files:41,new_sources:7,source_texts:17,own:95,retained:88,prints,
      reachable:nr,live:nl,edge_alternatives:ne,finite_forward:16,finite_backward:16,represented_pairs_each_direction:332,actual_forward:16,actual_backward:16},
    stage_summaries:stageSummaries,checks:rows,
    operations:{subject_source_invocations:0,generator_invocations:0,transition_evaluations:0,guard_evaluations:0,finite_proof_evaluations:0,query_invocations:0,native_invocations:0,host_probes:0},
    limitations:["Source/API and saved-literal inspection only; all seven new sources and the two obstruction sources remain native pending.",
      "No carry at depth5/4 is identified with the obstruction's depth6/5 carry; only four actual row-prefix equalities are passed.",
      "Saved negative absence is not a premise: each finite claim quantifies every Fin2 inlet and the complete partialEdgeB implication.",
      "No claim of first computational exclusion; prior SOURCE_ONLY Outer53ResidualCover coordination is retained."]};
}
