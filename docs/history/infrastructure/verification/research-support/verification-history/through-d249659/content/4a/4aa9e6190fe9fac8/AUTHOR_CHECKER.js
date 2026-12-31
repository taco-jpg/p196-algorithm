function checkFirstPort(I) {
  const H=new Function(I.hash_utility.body)();
  const D=new Function("return "+I.declaration_utility.body)();
  const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const N=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob??p.blob});
  const need=(id,ok,detail=null)=>checks.push({id,pass:!!ok,detail});
  const exact=(id,x)=>{need(id,eq(N(H.pin(x.body)),N(x.pin)),x.pin);};
  for(const k of ["A","B","C","plan","provider_union","contracts","hash_utility","declaration_utility"])exact("input:"+k,I[k]);
  const A=JSON.parse(I.A.body),B=JSON.parse(I.B.body),C=JSON.parse(I.C.body);
  const P=JSON.parse(I.plan.body),U=JSON.parse(I.provider_union.body);
  const old=JSON.parse(B.original147_union.body),OP=JSON.parse(B.inherited_pending_plan.body);
  exact("original147",B.original147_union);exact("original_pending_plan",B.inherited_pending_plan);
  exact("qualification_checkpoint",C.qualification_checkpoint);
  const Q=JSON.parse(C.qualification_checkpoint.body),Z=Q.original_accepted_row;
  need("three_target_count",A.modules.length===3);
  const contractFile=JSON.parse(I.contracts.body);
  need("complete_contract_file",eq(contractFile.modules,A.modules.map(({key,module,namespace,contracts,predicates,query_counts,ordered_queries})=>({key,module,namespace,contracts,predicates,query_counts,ordered_queries}))));
  const sourceByModule={};
  for(const m of A.modules){
    for(const k of ["source","full","imported"])exact(m.key+":"+k,m[k]);
    sourceByModule[m.module]=m.source.body;
    need(m.key+":header_namespace",m.source.body.includes("namespace "+m.namespace+"\n"));
    need(m.key+":no_placeholder",!/\b(sorry|admit|native_decide)\b|^\s*(?:axiom|opaque)\s|\bby_contra\b|(?<![A-Za-z0-9_])prefix(?![A-Za-z0-9_])/m.test(m.source.body.replace(/\/-![\s\S]*?-\//g,"")));
    need(m.key+":explicit_elaboration_scope",m.source.body.includes("set_option autoImplicit false")&&m.source.body.includes("set_option Elab.async false"));
    const query=t=>[...t.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
    need(m.key+":source_queries",eq(query(m.source.body),m.ordered_queries));
    need(m.key+":full_queries",eq(query(m.full.body),m.ordered_queries));
    need(m.key+":imported_queries",eq(query(m.imported.body),m.ordered_queries));
    need(m.key+":query_counts",eq(m.query_counts,[m.ordered_queries.length,0,m.ordered_queries.length,m.ordered_queries.length]));
    need(m.key+":imported_whole",m.imported.body==="import "+m.module+"\n\n"+m.ordered_queries.map(n=>"#print axioms "+n+"\n").join(""));
    need(m.key+":full_namespace_opens",m.full.body.includes("open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization")&&m.full.body.includes("open "+m.namespace+"\n"));
    for(const c of m.contracts){
      const header=D(m.source.body,c.name).split(":=")[0].trimEnd();
      need(m.key+":"+c.name+":literal_type",header===c.header);
      need(m.key+":"+c.name+":whole_full_example",m.full.body.includes(header.replace("theorem "+c.name,"example")+" :=\n  "+c.endpoint+" "+c.arguments+"\n"));
    }
    for(const p of m.predicates){
      const d=D(m.source.body,p.name),ix=d.indexOf(":=");
      need(m.key+":"+p.name+":whole_definition_header",d.slice(0,ix).trimEnd()===p.header);
      need(m.key+":"+p.name+":whole_definition_body",d.slice(ix+2).trimEnd()===p.body);
      need(m.key+":"+p.name+":definition_body_pin",eq(N(H.pin(p.body)),N(p.body_pin)));
      need(m.key+":"+p.name+":expanded_audit",m.full.body.includes(p.header.replace("def "+p.name,"example").replace(/:\s*Prop$/,":\n    "+p.endpoint+" "+p.arguments+" = (")+p.body+"\n    ) := rfl"));
      need(m.key+":"+p.name+":no_helper_contamination",!/\n(?:private\s+)?(?:theorem|def|macro)\s/.test(p.body));
    }
    const target=P.targets.find(t=>t.module===m.module);
    need(m.key+":target_identity",target&&eq(target.source,m.source.pin)&&eq(target.audit,m.full.pin)&&eq(target.imported_audit,m.imported.pin));
    need(m.key+":target_queries",eq(target.source_stage_query_contract,m.query_counts));
    need(m.key+":target_source_only",target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null);
    need(m.key+":target_import_header",eq(target.imports,[...m.source.body.matchAll(/^import (.+)$/gm)].map(x=>x[1])));
  }
  need("147_whole_rows_count",Object.keys(old.providers).length===147);
  for(const [n,r]of Object.entries(old.providers)){
    need("old147_literal:"+n,eq(r,P.providers[n])&&eq(r,U.providers[n]));
  }
  need("new_historical_supplier_only",Object.keys(P.providers).length===148&&Object.keys(U.providers).length===148);
  const added=P.providers[Z.module];
  need("new_original_row_literal",eq(added.original_accepted_row,Z));
  need("new_original_source_object",eq(N(added.source),N(Z.source))&&eq(N(added.object),N(Z.raw_olean_identity)));
  need("new_original_scope",added.status==="ORIGINAL_THREE_STAGE_RECEIPT_VERIFIED"&&added.authority.original_three_stages.length===3&&added.current_registry_promotion===false&&added.object_bytes_acquired_in_this_work===false);
  need("new_transport_metadata_only",added.transport.object_bytes_acquired_in_this_work===false&&eq(added.transport.pin,Z.exact_object_transport));
  need("pending_two_count",Object.keys(P.pending_providers).length===2);
  for(const [n,r]of Object.entries(P.pending_providers)){
    need("pending_literal:"+n,eq(r,OP.pending_providers[n]));
    need("pending_uncompiled:"+n,r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null);
  }
  const records={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(r=>[r.module,r]))};
  need("153_nodes",Object.keys(records).length===153&&P.node_count===153);
  let projectEdges=0;
  for(const [n,r]of Object.entries(records)){
    need("graph_imports:"+n,eq(P.graph[n],r.imports));
    for(const dep of r.imports)if(!["Lean","Std"].includes(dep)){need("graph_edge:"+n+"->"+dep,!!records[dep]);projectEdges++;}
  }
  need("237_project_edges",projectEdges===237&&P.project_import_edges===237);
  const done=new Set(),active=new Set(),top=[];
  function visit(n){if(["Lean","Std"].includes(n)||done.has(n))return;if(active.has(n))throw Error("cycle "+n);if(!records[n])throw Error("missing "+n);active.add(n);for(const d of records[n].imports)visit(d);active.delete(n);done.add(n);top.push(n);}
  Object.keys(records).forEach(visit);
  need("exact_acyclic_topology",eq(top,P.topological_order));
  for(const [j,m]of A.modules.entries()){
    const s=new Set();const walk=n=>{if(["Lean","Std"].includes(n)||s.has(n))return;s.add(n);records[n].imports.forEach(walk);};walk(m.module);
    const list=top.filter(n=>s.has(n)),edges=list.reduce((n,k)=>n+records[k].imports.filter(d=>!["Lean","Std"].includes(d)).length,0),mc=P.minimal_target_closures[m.module];
    need(m.key+":minimal_closure",eq(list,mc.nodes)&&list.length===[142,143,146][j]&&mc.node_count===list.length&&edges===mc.project_import_edges);
  }
  exact("old_r_source",A.old_r_source);exact("bound_source",A.bound_source);
  for(const [x,n]of [[A.old_r_source,"P196.Direct196Overflow.BNineNineFifteenSelectedOlderReturn"],[A.bound_source,"P196.Direct196Overflow.BTwoSevenEightTwelveFifthLower"]]){
    need("parent_source_binding:"+n,eq(N(x.pin),N(P.pending_providers[n].source)));
    need("parent_header_binding:"+n,eq([...x.body.matchAll(/^import (.+)$/gm)].map(t=>t[1]),P.pending_providers[n].imports));
  }
  let apiCount=0;
  for(const a of A.apis){
    exact("api_source:"+a.module,a.source);
    need("api_provider_source:"+a.module,eq(N(a.source.pin),N(P.providers[a.module].source)));
    need("api_provider_imports:"+a.module,eq([...a.source.body.matchAll(/^import (.+)$/gm)].map(t=>t[1]),P.providers[a.module].imports));
    for(const d of a.declarations){need("api_body:"+a.module+"."+d.name,D(a.source.body,d.name)===d.body&&d.body.split(":=")[0].trimEnd()===d.header);apiCount++;}
  }
  need("17_whole_consulted_apis",apiCount===17);
  const core=A.modules[0].source.body,u=A.modules[1].source.body,r=A.modules[2].source.body;
  for(const [needle,id]of [
    ["let supplier := \u0060P196.Actual196NineNineSixteenIncomingModes\n  let space := \u0060Actual196NineNineSixteenIncomingModes","incoming_private_namespace"],
    ["let supplier := \u0060P196.Direct196Overflow.BTenEighteenZeroNineReturn\n  let space := \u0060Direct196Overflow.BTenEighteenZeroNineReturn","ten_private_namespace"],
    ["actual_eleven_fourteen_three_impossible\n            (t-1) K e (by omega) canE bad","same_first_bit_obstruction"],
    ["actual_eleven_five_twelve_first_port_zero\n          (t-1) K p e (by omega) pbit canE twelve","same_twelve_first_bit"],
    ["growing_source_balance 3 B b x r z","first_generic_balance"],
    ["growing_source_balance B C r (q 4) s f","fifth_generic_balance"],
    ["let s:=carry q (K-4)\n  let f:=carry q (K-5)","actual_last_ports"],
    ["have terminal : SevenColumn.carry (C+9*s) f=s","actual_terminal"],
    ["have q4bound : q 4<19 := by\n    have h : q 4≤18:=ad.2.2.1 4 (by omega)","local_q_bound"],
    ["far1,far2,far3,rfl,rfl,terminal","constructor_physical_ports"]
  ])need("core:"+id,core.includes(needle));
  for(const [needle,id]of [
    ["rcases values with ⟨q3,low4⟩ | ⟨q3,low4⟩","both_neutral_fourth_branches"],
    ["two_seven_eight_growing_fourth_bound\n        14 (columnSum f J) J adF (by omega) oneF imageF","bad14_actual_mode_bound"],
    ["(t-1) K 6 5 e roomK","case9_3_same_row"],
    ["(t-1) K 8 6 e roomK","case3_9_same_row"],
    ["(t-1) K 8 8 e roomK","case3_14_same_row"],
    ["have q4 : q 4=14 := by omega","neutral_fifth_retained"],
    ["have far5 : carry q (K-5)=0 := by omega","neutral_fifth_zero_port"]
  ])need("U:"+id,u.includes(needle));
  const inv=A.definition_inverse,oldDef=D(A.old_r_source.body,"NineNineFifteenSelectedOlderAt").trimEnd(),newDef=D(r,"NineNineFifteenSelectedSecondOlderAt").trimEnd();
  need("R:whole_old_definition",oldDef===inv.old_definition);
  need("R:whole_new_definition",newDef===inv.selected_definition);
  need("R:exact_definition_forward_inverse",oldDef.replace("def "+inv.definition_rename.old,"def "+inv.definition_rename.new)+inv.exact_append===newDef);
  need("R:same_eKa_constructor",r.includes("low1,low2,low3,far1,far2,far3,selected,?_⟩")&&r.includes("intro aone"));
  need("R:old_entry_called_once",(r.match(/previous_nine_nine_fifteen_nine_eight_or_eight_nine/g)||[]).length===1);
  need("R:full_old_projection",r.includes("low1,low2,low3,far1,far2,far3,selected⟩"));
  for(const args of ["(t-1) K 9 3 e roomK","(t-1) K 3 14 e roomK","(t-1) K 3 9 e roomK"])need("R:same_case:"+args,r.includes(args));
  const dc=A.draft_inverse;
  for(const [k,v]of Object.entries(dc.originals))exact("draft:"+k,v);
  need("draft:documentation_exact_inverse",core.replace(dc.changes[0].new,dc.changes[0].old)===dc.originals.core.body);
  need("draft:binder_alpha_exact_inverse",u.replace("(selected :","(cases :").replace("rcases selected with","rcases cases with")===dc.originals.U.body);
  const e=Q.original_evidence;
  exact("accepted_source",Q.source);
  for(const [k,v]of Object.entries(e))exact("original_evidence:"+k,v);
  const res=JSON.parse(e.result.body),op=JSON.parse(e.original_plan.body),idx=JSON.parse(e.object_index.body),guard=JSON.parse(e.guard.body);
  need("original_result_status",res.status==="PASSED"&&Z.status==="PASSED_ALL_THREE_NATIVE_STAGES");
  need("original_final_source_identity",eq(N(res.target.source),N(Q.source.pin))&&eq(N(Z.source),N(Q.source.pin)));
  need("original_final_object_identity",eq(N(res.object),N(Z.raw_olean_identity))&&eq(N(idx[0].object),N(res.object)));
  need("original_final_input_integrity",res.same_object_unchanged===true&&res.input_files_unchanged===true&&eq(res.terminal_identity_errors,[]));
  need("original_final_three_stages",res.stages.length===3&&eq(res.stages.map(x=>x.name),["strict-build","official-replay","imported-audit"]));
  for(const s of res.stages){
    need("original_stage:"+s.name,s.exit_code===0&&s.status==="passed"&&s.wall_timeout===false);
    const log=s.name==="strict-build"?e.strict_log:s.name==="imported-audit"?e.imported_log:{body:"",pin:H.pin("")};
    need("original_log:"+s.name,eq(N(log.pin),N(s.log_pin)));
  }
  const allowed=["propext","Classical.choice","Quot.sound"];
  for(const n of res.target.ordered_public_endpoints){
    need("original_axioms:"+n,eq(res.build_axioms[n],allowed)&&eq(res.imported_axioms[n],allowed));
    need("original_stdout:"+n,e.strict_log.body.includes("'"+n+"' depends on axioms:")&&e.imported_log.body.includes("'"+n+"' depends on axioms:"));
  }
  need("original_parent_plan_identity",eq(N(res.plan),N(e.original_plan.pin))&&op.native_parent_count===137);
  let joinCount=0;
  for(const [path,pin]of Object.entries(op.input_files)){
    const m=/\/parents\/(sources|lib)\/(.+)\.(lean|olean)$/.exec(path);
    if(!m){need("original_pair_path:"+path,false);continue;}
    const n=m[2].replace(/\//g,"."),side=m[1]==="sources"?"source":"object",selected=old.providers[n]?.[side];
    need("original_pair:"+n+":"+side,selected&&eq(N(selected),N(pin)));
    joinCount++;
  }
  need("original_274_pair_joins",joinCount===274);
  need("original_imports_exact",eq(res.target.imports,op.imports)&&eq(op.imports,added.imports)&&eq(idx[0].imports,added.imports));
  need("original_transport_index",eq(N(idx[0].opaque),N(added.transport.pin))&&idx[0].codec==="gzip-base64-literal");
  need("original_actions_target_vs_job",Z.actions.native_target==="PASSED"&&Z.actions.whole_job==="failure"&&guard.run_id===Z.actions.run_id&&guard.commit===Z.actions.commit);
  need("old_log_gaps_retained",eq(U.original_raw_log_custody_gaps,old.raw_log_custody_gaps));
  const F=A.fixtures,carry=(x,b)=>Math.floor((x+b)/10),digit=(x,b)=>(x+b)%10;
  for(const [j,x]of F.nongrowing.entries()){
    const low=[0,...x.low],far=[0,...x.far];
    need("fixture_ng:"+j+":bounds",x.input.every(v=>0<=v&&v<=18));
    need("fixture_ng:"+j+":all_lows",x.input.every((v,i)=>carry(v,low[i])===low[i+1]));
    need("fixture_ng:"+j+":all_reverse",x.input.every((v,i)=>carry(v,far[i+1])===far[i]));
    need("fixture_ng:"+j+":emissions",eq(x.input.map((v,i)=>digit(v,low[i])+digit(v,far[i+1])),x.output));
  }
  for(const [j,x]of F.growing.entries()){
    const q=[11,5,3+9*x.b,x.B+9*x.r,x.C+9*x.s],low=[0,1,0,x.b,x.r,x.s],far=[1,0,x.b,x.r,x.s,x.f];
    need("fixture_g:"+j+":bounds",q.every(v=>0<=v&&v<=18));
    need("fixture_g:"+j+":all_lows",q.every((v,i)=>carry(v,low[i])===low[i+1]));
    need("fixture_g:"+j+":all_reverse",q.every((v,i)=>carry(v,far[i+1])===far[i]));
    need("fixture_g:"+j+":emissions",eq(q.slice(1).map((v,i)=>digit(v,low[i+1])+digit(q[i],far[i+1])),[7,8,3+x.B,x.B+x.C]));
    need("fixture_g:"+j+":terminal",carry(q[4],x.f)===x.s);
  }
  need("operations_source_only",P.native_actions===0&&P.provider_replays===0&&P.object_acquisitions===0&&F.profile_searches===0&&F.orbit_searches===0&&F.accepted_certificate_evaluations===0);
  return {schema:"p196-first-port-author-actual-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_CHECKS_NATIVE_NOT_RUN":"FAIL_SOURCE_CHECKS",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,qualification:{historical_providers:148,pending:2,targets:3,nodes:153,project_edges:237,consulted_apis:17,original_pair_joins:joinCount,chosen_fixtures:9},kernel:"NOT_RUN",native_actions:0,provider_replays:0,object_acquisitions:0};
}