return function runAuthorChecks(files) {
  const {utf8,sha256}=(new Function(files["checks/hash_integrity.js"]))();
  const checks=[];
  function check(id,ok,detail){checks.push({id,pass:!!ok,detail});if(!ok)throw new Error(id+": "+JSON.stringify(detail));}
  const J=JSON.parse, S=files["BTenThirteenFiveNineExclusion.lean"], A=files["BTenThirteenFiveNineExclusion.full4.audit.lean"],
    P=J(files["dependency_plan.json"]), B=J(files["reference/base1060_plan.json"]), O=J(files["reference/old124_plan.json"]),
    U=J(files["utility_attribution.json"]), C=J(files["public_contracts.json"]);
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  check("integrity.sha256.empty",sha256("")==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","standard functional vector");
  check("integrity.sha256.abc",sha256("abc")==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad","standard functional vector");
  for(const [label,body,pin] of [["source",S,P.target.source],["audit",A,P.target.audit],["base_plan",files["reference/base1060_plan.json"],P.source_inventory_origin],["old124_plan",files["reference/old124_plan.json"],P.old124_original_plan]]){
    check(label+".bytes",utf8(body).length===pin.bytes,{actual:utf8(body).length,expected:pin.bytes});
    check(label+".sha256",sha256(body)===pin.sha256,pin.sha256);
  }
  check("source.builder_exact",(new Function(files["build_source.js"]))()===S,"complete source builder inverse");
  const imports=[...S.matchAll(/^import ([^\s]+)$/gm)].map(m=>m[1]);
  check("source.imports",eq(imports,P.target.imports),imports);
  check("source.only_three_imports",imports.length===3,"Lean and two accepted P196 modules");
  check("source.no_admission",!/\b(?:sorry|admit|unsafe)\b/.test(S),"no proof admission or unsafe declaration");
  check("source.no_new_axiom",!/^axiom\b/m.test(S),"no axioms introduced");
  check("source.no_by_contra",!/\bby_contra\b/.test(S),"no bare unavailable tactic");
  check("source.options",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 1000000"].every(x=>S.includes(x)),"frozen options");
  const names=[...S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
  check("public.four",eq(names,C.theorems.map(r=>r.name)),names);
  check("public.no_predicate",!/^def\b/m.test(S)&&P.target.definition_endpoints.length===0,"False endpoints only");
  const targetNS="Direct196Overflow.BTenThirteenFiveNineExclusion";
  for(let i=0;i<C.theorems.length;i++){
    const r=C.theorems[i], expected=targetNS+"."+r.name;
    check(r.name+".header_exact",S.includes(r.header+" := by"),r.header);
    check(r.name+".no_entry_guard",r.raw_type===P.target.theorem_endpoints[i].raw_type&&!/\((?:h[ntLKR]|room|clock|positive)\b/.test(r.raw_type),"only t,n,d,actual canonical witness,exact head4");
    check(r.name+".audit_type",A.includes("example"+r.raw_type+" :=\n  _root_."+expected+" t n d can head"),"entire public type");
    check(r.name+".source_print",S.includes("#print axioms "+expected),"one source axiom print");
    check(r.name+".audit_print",A.includes("#print axioms "+expected),"one full-type audit axiom print");
  }
  check("audit.examples",([...A.matchAll(/^example\b/gm)]).length===4,"four typed examples");
  check("audit.prints",([...A.matchAll(/^#print axioms /gm)]).length===4,"four axiom prints");
  check("source.prints",([...S.matchAll(/^#print axioms /gm)]).length===4,"four axiom prints");
  check("source.three_same_row_selections",([...S.matchAll(/actual_nongrowing_four_relation t n/g)]).length===3,"one canonical predecessor selection per NG wrapper");
  check("source.no_extra_previous_selection",!/\bprevious_columns\b/.test(S),"uses the complete accepted relation");
  check("source.four_derived_rooms",([...S.matchAll(/accepted101359Ten\[actual_room_five_of_three\]/g)]).length===4,"each public entry derives own width");
  check("source.full_map_transfer",([...S.matchAll(/\(image_four q R n d \(by omega\) mapsR\)\.trans head/g)]).length===3,"same selected canonical source maps");
  check("source.same_predecessor_calls",["actual_one_six_twelve_eighteen_impossible","actual_two_thirteen_five_seventeen_impossible","actual_five_six_twelve_fourteen_impossible"].every(n=>S.includes("exact "+n+" (t-1) R r canR source")),"no head-only witness reselection");
  check("source.physical_cell_calls",([...S.matchAll(/:= accepted101359Ten\[ng_cell\]/g)]).length===12,"four original physical cells per profile");
  check("source.ordinary_inverse_calls",([...S.matchAll(/:= accepted101359Ten\[ng_old_inverse\]/g)]).length===11,"all non-nine output cells");
  check("source.nine_boundary",S.includes("accepted101359Ten[NgCell] x 1 1 9 a b")&&S.includes("rcases (show a=0 ∨ a=1 by omega)")&&S.includes("rcases (show b=0 ∨ b=1 by omega)"),"all four outgoing bit cases at equal incoming ports");
  check("source.nine_conjunction_split",S.includes("refine ⟨?_,?_,?_⟩ <;> omega"),"separate scalar goals");
  check("source.growing_two_balances",S.includes("growing_source_balance 1 5 1 a z w")&&S.includes("growing_source_balance 5 7 z b w f"),"exact accepted balance pairs");
  check("source.growing_fourth_bound",S.includes("growing_output_bounds 7 w 18 d f hw hf hy3 hv3"),"accepted bound gives18<=17");
  check("utility.fifteen",U.donors.length===15&&U.private_alias_count===8&&U.public_api_count===7,"eight private aliases plus seven public APIs");
  const references=new Set();
  for(const d of U.donors){
    const body=files[d.reference_path];
    check("donor."+d.name+".body_present",typeof body==="string"&&body.includes(d.declaration_body),d.reference_path);
    check("donor."+d.name+".declaration_hash",utf8(d.declaration_body).length===d.declaration_bytes&&sha256(d.declaration_body)===d.declaration_sha256,"exact complete declaration slice");
    check("donor."+d.name+".zero_credit",d.new_proof_credit===0&&d.accepted_body_copied_into_target===false,"reuse only");
    if(d.kind==="private_direct_alias"){
      const macro=d.module.includes("BTenEighteenZeroNineReturn")?"accepted101359Ten":"accepted101359Escape";
      check("donor."+d.name+".direct_use",S.includes(macro+"["+d.name+"]"),"official private alias call");
      check("donor."+d.name+".not_copied",!S.includes(d.declaration_body.trim()),"no literal accepted proof copy");
      check("donor."+d.name+".private_header",new RegExp("^private (?:def|theorem) "+d.name+"\\b").test(d.declaration_body),"exact accepted private declaration");
    }
    if(!references.has(d.reference_path)){
      check("reference."+d.module+".bytes",utf8(body).length===d.source.bytes,d.source.bytes);
      check("reference."+d.module+".sha256",sha256(body)===d.source.sha256,d.source.sha256);
      const ri=[...body.matchAll(/^import ([^\s]+)$/gm)].map(m=>m[1]);
      check("reference."+d.module+".imports",eq(ri,P.providers[d.module].imports),ri);
      references.add(d.reference_path);
    }
  }
  for(const [macro,supplier] of Object.entries(U.macro_supplier_names)){
    check(macro+".supplier_name",S.includes("macro \""+macro+"[\"")&&S.includes("let supplier := "+String.fromCharCode(96)+supplier),"exact module Name");
    check(macro+".private_name_api",S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"),"official Lean private-name construction");
  }
  check("providers.count",Object.keys(P.providers).length===138&&P.accepted_provider_count===138,"138 accepted records");
  check("providers.no_pending",P.pending_provider_count===0,"new target uncompiled; imported providers accepted under retained original qualification");
  check("providers.graph_count",Object.keys(P.graph).length===139&&P.node_count===139,"138 providers plus one target");
  check("providers.old124_count",Object.keys(O.providers).length===124,"original frozen old124");
  for(const [m,r]of Object.entries(P.providers)){
    check("provider."+m+".whole_base_row",eq(r,B.providers[m]),"whole original140 metadata row retained");
    check("provider."+m+".graph_imports",eq(P.graph[m],r.imports),"actual retained import record");
    for(const k of ["source","object"])check("provider."+m+"."+k+"_pin",Number.isInteger(r[k].bytes)&&r[k].bytes>0&&/^[a-f0-9]{64}$/.test(r[k].sha256)&&/^[a-f0-9]{40}$/.test(r[k].git_blob),"retained exact source/object identity; no raw object read");
  }
  for(const [m,r]of Object.entries(O.providers))check("old124."+m+".literal",eq(r,P.providers[m]),"whole original qualified row");
  const additional=Object.keys(P.providers).filter(m=>!O.providers[m]);
  check("providers.fourteen_additions",additional.length===14,additional);
  const omitted=Object.keys(B.providers).filter(m=>!P.providers[m]).sort();
  check("providers.only_two_omissions",eq(omitted,["P196.Actual196BandP1SurvivorIncoming","P196.Actual196BandP1TerminalHistories"]),"unused modules omitted");
  const seen=new Set(),active=new Set(),order=[];
  function walk(m){if(m==="Lean"||m==="Std")return;if(seen.has(m))return;if(active.has(m))throw Error("cycle:"+m);active.add(m);check("graph."+m+".available",Array.isArray(P.graph[m]),"closed P196 dependency");for(const d of P.graph[m])walk(d);active.delete(m);seen.add(m);order.push(m);}
  walk(P.target.module);
  check("graph.reachable_all",seen.size===139,"no unused provider nodes");
  check("graph.topological_nodes",P.topological_order.length===139&&new Set(P.topological_order).size===139&&P.topological_order.every(m=>seen.has(m)),"complete unique topological nodes");
  for(const m of P.topological_order)check("order."+m,P.graph[m].filter(d=>seen.has(d)).every(d=>P.topological_order.indexOf(d)<P.topological_order.indexOf(m)),"providers before consumers");
  check("graph.target_imports",eq(P.graph[P.target.module],imports),"target actual imports");
  check("graph.runtime_roots",eq([...new Set(Object.values(P.graph).flat().filter(m=>!m.startsWith("P196.")))].sort(),["Lean","Std"]),"existing external runtime only");
  const terminal=files["reference/Actual196BandP1TerminalHistories.scope.lean"];
  check("dedup.terminal_scope",terminal.includes("theorem actual_ten_thirteen_band_terminal_history")&&terminal.includes("[10,13,6+j+9*u,8-j+9*r]"),"old structured band exact hypothesis");
  const thirds=[];for(let j=0;j<2;j++)for(let u=0;u<2;u++)thirds.push(6+j+9*u);
  check("dedup.third_five_outside_band",!thirds.includes(5),thirds);
  const tail=files["reference/LowNineThirteenBZeroNongrowingTail.scope.lean"],tidx=tail.indexOf("theorem actual_two_thirteen_five_impossible");
  check("dedup.old2135_different_fourth",tidx>=0&&tail.slice(tidx,tidx+650).includes("[2,13,5,5,7]"),"old fifth-column exclusion cannot discharge current fourth17");
  const profiles=J(files["physical_profiles.json"]),physical=[];
  const ng=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
  for(const p of profiles){
    let lo=0,hi=0;const start=S.indexOf("private theorem nongrowing_"+p.name+"_ports"),next=S.indexOf("\nprivate theorem ",start+1),pub=S.indexOf("\ntheorem ",start+1),end=Math.min(...[next,pub].filter(i=>i>=0));const section=S.slice(start,end);
    check("profile."+p.name+".body",start>=0&&section.includes("wordPrefix q 4=["+p.output.join(",")+"]"),"complete source profile");
    for(let i=0;i<4;i++){
      const solutions=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)if(ng(x,lo,hi,p.input[i],a,b))solutions.push([x,a,b]);
      check("scalar."+p.name+"."+i,eq(solutions,[[p.output[i],p.low[i],p.far[i]]]),{incoming:[lo,hi],current:p.input[i],solutions});
      check("profile."+p.name+".low"+(i+1),section.includes("carry q "+(i+1)+"="+p.low[i]),"physical low-port statement");
      check("profile."+p.name+".far"+(i+1),section.includes("carry q (R-"+(i+1)+")="+p.far[i]),"physical reflected-port statement");
      physical.push({profile:p.name,index:i,current:p.input[i],incoming:[lo,hi],solutions});lo=p.low[i];hi=p.far[i];
    }
  }
  const nine=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)if(ng(x,1,1,9,a,b))nine.push([x,a,b]);
  check("scalar.equal_port_nine_unique",eq(nine,[[14,1,0]]),nine);
  const growingRows=[];let maxFourth=-1,hits18=0;const carry=(a,c)=>Math.floor((a+c)/10),digit=(a,c)=>(a+c)%10;
  for(let a=0;a<19;a++)for(let z=0;z<2;z++)for(let b=0;b<19;b++)for(let w=0;w<2;w++)for(let d=0;d<19;d++)for(let f=0;f<2;f++){
    if(carry(10,z)!==1||digit(a,1)+digit(10,z)!==6||carry(a,w)!==z||digit(b,carry(a,1))+digit(a,w)!==12||carry(b,f)!==w)continue;
    const value=digit(d,carry(b,carry(a,1)))+digit(b,f);maxFourth=Math.max(maxFourth,value);if(value===18)hits18++;growingRows.push([a,z,b,w,d,f,value]);
  }
  check("scalar.growing_fourth_at_most17",growingRows.length>0&&maxFourth===17&&hits18===0,{retained_scalar_cases:growingRows.length,maxFourth,hits18});
  check("status.source_only",P.target.status==="SOURCE_ONLY_UNCOMPILED"&&S.includes("SOURCE_ONLY_UNCOMPILED"),"no Lean acceptance claimed");
  return {schema:"p196.direct196.101359.author-source-checks.v1",status:"PASS_AUTHOR_SOURCE_CHECKS_PENDING_INDEPENDENT_PEER_AND_NATIVE",author:true,independent_peer:false,passed:checks.length,failed:0,checks,physical_scalar_cases:physical,equal_port_nine:nine,growing_diagnostic:{retained_scalar_cases:growingRows.length,maxFourth,hits18,note:"Bounded original-equation diagnostic only. No actual-orbit existence or Lean acceptance follows."},native_actions:0,accepted_proof_replays:0,object_reads:0,restorations:0,original_transition_queries:0};
};