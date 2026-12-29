function verify229CurrentSource(files,carrier,descriptor,readback,H,U) {
 const checks=[],interfaces=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=s=>s.replace(/\s+/g," ").trim();
 const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const sourcePath="source/OneEightLow111MatchedEightSecondSuccessor.lean",auditPath="source/OneEightLow111MatchedEightSecondSuccessorAudit.lean";
 const source=files[sourcePath],audit=files[auditPath],ds=U.decls(source),da=U.decls(audit);
 const find=(list,name)=>{const got=list.filter(x=>x.name===name);if(got.length!==1)throw Error("Unique declaration "+name);return got[0];};
 const parent=U.decls(files["reference/OneEightLow111SmallSurvivorSuccessor.lean"]),ancestor=U.decls(files["reference/ActualAncestorPhaseClosure.lean"]),matched=U.decls(files["reference/NineMatchedAncestorPorts.lean"]);
 const sourceNames=["same_matched_eight_nine_low011_second_support","same_small_low110_q8_two_successor_support"],expectedArgs=["P","U","W","L","i","hP","hU","hT","hR","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR","state"];
 const imports=s=>[...s.matchAll(/^import\s+(\S+)$/gm)].map(x=>x[1]),queries=s=>s.split("\n").filter(x=>x.trimStart().startsWith("#"));
 check("complete18_body_set",Object.keys(files).length===18&&eq(Object.keys(files).sort(),Object.keys(carrier.manifest).sort()));
 for(const [path,raw]of Object.entries(files)){
  const p=H.fingerprint(raw);check("whole_current_body_"+path,eq(p,carrier.manifest[path]));
  const saved=readback.rows.filter(x=>x.path===path);check("whole_saved_readback_"+path,saved.length===1&&saved[0].whole_readback===true&&["bytes","sha256","git_blob_sha1"].every(k=>saved[0][k]===p[k]));
 }
 check("source_exact_current_pin",H.fingerprint(source).git_blob_sha1==="b664f6b1a672e72ef30d3006073ea21ae00988dd"&&eq(H.fingerprint(source),descriptor.source));
 check("full_audit_exact_current_pin",H.fingerprint(audit).git_blob_sha1==="74b091ab184ed581766c3ac3e84031f0934148a6"&&eq(H.fingerprint(audit),descriptor.audit));
 check("sole_source_import228",eq(imports(source),["OneEightLow111SmallSurvivorSuccessor"]));
 check("sole_audit_import229",eq(imports(audit),["OneEightLow111MatchedEightSecondSuccessor"]));
 check("two_exact_public_endpoints",eq(ds.filter(d=>d.kind==="theorem"&&!d.private).map(d=>d.name),sourceNames));
 check("two_exact_literal_endpoints",eq(da.filter(d=>d.kind==="theorem").map(d=>d.name),sourceNames.map(n=>"literal_"+n)));
 check("four_source_ordered_queries",eq(queries(source),sourceNames.flatMap(n=>["#check "+n,"#print axioms "+n])));
 check("four_audit_ordered_queries",eq(queries(audit),sourceNames.flatMap(n=>["#check literal_"+n,"#print axioms literal_"+n])));
 for(const [label,text]of [["source",source],["audit",audit]]){
  const code=text.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check(label+"_no_unproved_postulates",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(code));
  check(label+"_no_warning_suppression",!/(?:set_option\s+(?:linter|warningAsError)|set_option\s+diagnostics)/.test(code));
  for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 2048","set_option maxHeartbeats 8000000"])check(label+"_"+option,text.includes(option));
 }
 check("parent228_source_whole_pin",H.fingerprint(files["reference/OneEightLow111SmallSurvivorSuccessor.lean"]).git_blob_sha1==="5f66930b6c62b6fec04ec0d60e4059fd7faab1ee");
 check("parent228_audit_whole_pin",H.fingerprint(files["reference/OneEightLow111SmallSurvivorSuccessorAudit.lean"]).git_blob_sha1==="a7a035a93585db5c063a657a3c6ad6c4631e70c1");
 check("parent228_genuine_source_peer",H.fingerprint(files["reference/PARENT228_INDEPENDENT_SOURCE_REVIEW.json"]).git_blob_sha1==="56d4dc5cc9d49adf61fcb552806d812e68346442");
 check("parent228_peer_descriptor",H.fingerprint(files["reference/PARENT228_PEER_COMPLETE.json"]).git_blob_sha1==="5833555df97ab7d73f81b65f1cd123d63b4a25f8");
 for(const name of ["row_bit","row_high","row_low","row_ng"])check("exact_reused_row_helper_"+name,find(ds,name).block===find(parent,name).block);
 const oldHead=U.decls(files["reference/Source227_Uncompiled.lean"]);
 check("source227_head_copy_whole",find(ds,"head_ten_next_low_zero").block===find(oldHead,"head_ten_next_low_zero").block);
 check("source227_reference_only",!imports(source).some(n=>/PositiveMaxima|Source227/.test(n)));
 const foundation=U.decls(files["reference/Foundation.lean"]);
 check("Foundation_exact_whole_pin",H.fingerprint(files["reference/Foundation.lean"]).git_blob_sha1==="8a865176625283648a8a20dd2411ed77670eb0a2");
 check("Foundation_head_identity",compact(find(foundation,"next_column_overflow_outer").header)===compact("theorem next_column_overflow_outer (q : Nat → Nat) (L : Nat) (hL : 0 < L) (hc : carry q L = 1) : nextColumns q L 0 + 10 * carry q 1 = q 0 + 1"));
 check("accepted_ancestor_source_pin",H.fingerprint(files["reference/ActualAncestorPhaseClosure.lean"]).git_blob_sha1==="fdceba699779055a93892e2d2d2a0c128eace654");
 check("Matched_actual_definition",compact(find(matched,"Matched").body)===compact("A i = base + 9 * carry A (V - i) ∧ carry A (i + 1) = carry A (V - i)"));
 check("Upper_actual_definition",compact(find(ancestor,"UpperMismatch").body)===compact("A i = 9 ∧ carry A (i + 1) = 0 ∧ carry A (V - i) = 1"));
 check("Lower_actual_definition",compact(find(ancestor,"LowerMismatch").body)===compact("A i = 9 ∧ carry A (i + 1) = 1 ∧ carry A (V - i) = 0"));
 const newDefs=["MatchedEightNineLow011Entry","MatchedEightNextRows","MatchedEightSecondSupport"];
 check("three_new_predicates_only",eq(ds.filter(d=>d.kind==="def").map(d=>d.name),newDefs));
 const defs=Object.fromEntries(newDefs.map(n=>[n,find(ds,n)]));
 for(const n of ["SmallLow110Survivor","SmallLow110SurvivingAt","SmallLow110SurvivingEntry","SmallMatchedNextRange","SmallLow011SelectedRows","SmallLow110NextSupport"])defs[n]=find(parent,n);
 defs.Matched=find(matched,"Matched");defs.UpperMismatch=find(ancestor,"UpperMismatch");
 const provided=JSON.parse(files["LITERAL_TEMPLATES.json"]).templates,templates={};
 check("complete11_template_names",Object.keys(defs).length===11&&eq(Object.keys(defs).sort(),Object.keys(provided).sort()));
 for(const [n,d]of Object.entries(defs)){
  const args=U.telescope(d.header).args;
  check("source_bound_template_"+n,eq(args,provided[n].args)&&compact(d.body)===compact(provided[n].body));
  templates[n]={args,body:U.leanTypeAST(U.eraseScopedLiteralLets(d.body))};
 }
  let fresh=0;
  function substitute(n,env,renamed={}){
    if(n.atom!==undefined){if(Object.hasOwn(renamed,n.atom))return {atom:renamed[n.atom]};return Object.hasOwn(env,n.atom)?env[n.atom]:n;}
    if(n.op==="∀"||n.op==="∃"){
      const e={...env},r={...renamed};
      const bind=n.bind.map(x=>{delete e[x];const label="__cap229_bound_"+fresh++;r[x]=label;return label;});
      return{op:n.op,bind,body:substitute(n.body,e,r)};
    }
    if(n.op==="app")return{op:n.op,head:substitute(n.head,env,renamed),args:n.args.map(x=>substitute(x,env,renamed))};
    if(n.arg)return{op:n.op,arg:substitute(n.arg,env,renamed)};
    return{op:n.op,left:substitute(n.left,env,renamed),right:substitute(n.right,env,renamed)};
  }
  function expand(n,depth=0){
    if(depth>80)throw Error("Template depth");
    if(n.atom!==undefined)return n;
    if(n.op==="∀"||n.op==="∃")return{op:n.op,bind:n.bind,body:expand(n.body,depth+1)};
    if(n.op==="app"){
      const head=expand(n.head,depth+1),args=n.args.map(x=>expand(x,depth+1));
      if(head.atom&&templates[head.atom]){
        const t=templates[head.atom];if(args.length!==t.args.length)throw Error("Template arity "+head.atom);
        return expand(substitute(t.body,Object.fromEntries(t.args.map((x,i)=>[x,args[i]]))),depth+1);
      }
      return{op:"app",head,args};
    }
    if(n.arg)return{op:n.op,arg:expand(n.arg,depth+1)};
    return{op:n.op,left:expand(n.left,depth+1),right:expand(n.right,depth+1)};
  }
  function alpha(n,env={},depth=0){
    if(n.atom!==undefined)return{atom:env[n.atom]??n.atom};
    if(n.op==="∀"||n.op==="∃"){
      const e={...env},bind=n.bind.map((x,i)=>{const y="$"+depth+"_"+i;e[x]=y;return y;});
      return{op:n.op,bind,body:alpha(n.body,e,depth+1)};
    }
    if(n.op==="app"){
      const head=alpha(n.head,env,depth),args=n.args.map(x=>alpha(x,env,depth));
      return head.op==="app"?{op:"app",head:head.head,args:[...head.args,...args]}:{op:"app",head,args};
    }
    if(n.arg)return{op:n.op,arg:alpha(n.arg,env,depth)};
    return{op:n.op,left:alpha(n.left,env,depth),right:alpha(n.right,env,depth)};
  }
  const parse=s=>U.leanTypeAST(U.eraseScopedLiteralLets(s));
  const groupParts=g=>{const inner=g.slice(1,-1),colon=inner.indexOf(":");return {names:inner.slice(0,colon).trim().split(/\s+/),type:inner.slice(colon+1)};};
 const endpointData=[];
 for(let k=0;k<sourceNames.length;k++){
  const name=sourceNames[k],s=find(ds,name),l=find(da,"literal_"+name),st=U.telescope(s.header),lt=U.telescope(l.header),args=k===0?expectedArgs:[...expectedArgs,"qEight"];
  check(name+"_complete_source_arity",eq(st.args,args));check(name+"_complete_literal_arity",eq(lt.args,args));
  check(name+"_binder_group_count",st.groups.length===14+k&&lt.groups.length===14+k);
  for(let i=0;i<st.groups.length;i++){
   const a=groupParts(st.groups[i]),b=groupParts(lt.groups[i]),sa=alpha(expand(parse(a.type))),la=alpha(parse(b.type));
   check(name+"_entire_binder_"+i,eq(a.names,b.names)&&eq(sa,la));
   interfaces.push({endpoint:name,kind:"binder",index:i,names:a.names,source_type:a.type,literal_type:b.type,expanded_source_ast:sa,literal_ast:la});
  }
  const sr=alpha(expand(parse(st.result))),lr=alpha(parse(lt.result));
  check(name+"_entire_literal_result",eq(sr,lr));
  interfaces.push({endpoint:name,kind:"result",source_type:st.result,literal_type:lt.result,expanded_source_ast:sr,literal_ast:lr});
  check(name+"_no_unexpanded_predicates_in_audit",Object.keys(defs).every(n=>!new RegExp("\\b"+n+"\\b").test(l.header)));
  check(name+"_exact_all_arguments_application",compact(l.body)===compact("by exact "+name+" "+args.join(" ")));
  endpointData.push({name,source:st,literal:lt,source_body:s.body,literal_body:l.body});
 }
 const core=find(ds,sourceNames[0]).body,adapter=find(ds,sourceNames[1]).body,head=find(ds,"head_ten_next_low_zero").body,scalar=find(ds,"reflected_eleven_low01_range").body;
 check("head_actual_emission_and_head10",head.includes("next_column_overflow_outer P W hP.1 hGrowP")&&head.includes("have actual := hPU 0 (by omega)")&&head.includes("rw [actual,pOne,hP0] at emitted"));
 check("head_firstcarry_derived",head.includes("have uOne : U 0=1 := by omega")&&head.includes("change (U 0+0)/10=0"));
 check("original_state_preserved_before_destructure",core.includes("have originalState := state")&&core.includes("obtain ⟨inside,matched,uNine,tNine,rZero,lowU,lowT,lowR⟩ := state"));
 check("current_local_aliases_normalized",["change Admissible L T at hT","change Admissible L R at hR","change T i=9 at tNine","change R i=0 at rZero","change carry T i=1 at lowT","change carry R i=1 at lowR"].every(s=>core.includes(s)));
 check("actual_oldA_and_oldB_derived",core.includes("have oldAOne : oldA=1 := by omega")&&core.includes("have oldBOne : oldB=1 := by omega"));
 check("actual_Q_oldR_bit_retained",core.includes("have currentQ : Q i=1+oldC := by")&&core.includes("have choices : Q i=1 ∨ Q i=2 := by omega"));
 check("room_internal_case_split",core.includes("have room : j<W := by")&&core.includes("by_cases more : j<W")&&core.includes("have terminal : W=i+1")&&core.includes("have index : L-(i+1)=1"));
 check("terminal_head_contradiction",core.includes("have first := head_ten_next_low_zero P U W hP hGrowP hPU hP0")&&core.includes("have oldAZero : oldA=0 := by"));
 for(const [n,value]of [["U",0],["T",1],["R",0]])check("next_actual_low"+n,core.includes("have nextLow"+n+" : carry "+n+" j="+value+" := by"));
 check("all_next_actual_reflected_bits_bounded",["have aBit : a≤1","have bBit : b≤1","have cBit : c≤1"].every(s=>core.includes(s)));
 check("reflected_indices_typed",core.includes("change oldA=(U j+a)/10 at step")&&core.includes("change oldB=(T j+b)/10 at step")&&core.includes("change oldC=(R j+c)/10 at step"));
 check("single_actual_matched_phase_supplier",(core.match(/\bsame_matched_ancestor_phase_step\b/g)||[]).length===1&&compact(core).includes(compact("same_matched_ancestor_phase_step P U W i 8 hP room hGrowP hPU (by omega) matched")));
 const phaseType=U.telescope(find(ancestor,"same_matched_ancestor_phase_step").header);
 check("complete11_supplier_formals",eq(phaseType.args,["A","P","V","i","base","hA","hi","hGrowA","hAP","hBase","hMatch"]));
 check("lower_and_upper_phase_values_preserved",core.includes("(LowerMismatch P W j ∧ U j+1=8)")&&core.includes("(UpperMismatch P W j ∧ U j=18)"));
 check("no_upper18_discard",core.includes("exact Or.inr (Or.inr upperCase)")&&core.includes("exact Or.inr upperCase"));
 check("scalar_nine_exact_rows",scalar.includes("have aOne : a=1")&&scalar.includes("have tNine : t=9")&&scalar.includes("have bOne : b=1")&&scalar.includes("have rZero : r=0"));
 check("scalar_modulo_balances_preserved",scalar.includes("have tBalance : t+20=2*u+a")&&scalar.includes("have rBalance : r+20=2*t+b+1")&&(scalar.match(/\bNat\.mod_add_div\b/g)||[]).length===4);
 check("scalar_currentQ2_guard_conditional",U.telescope(find(ds,"reflected_eleven_low01_range").header).result.includes("(q=2 → 17≤u)"));
 check("full_original_state_and_rows_returned",core.includes("refine ⟨originalState,room,choices,?_,?_,?_⟩")&&core.includes("⟨nextLowU,nextLowT,nextLowR,aBit,bBit,cBit,nextT,nextR,nextQ,"));
 check("base1_and_base6_9_existential_retained",core.includes("have baseOne : base=1")&&core.includes("⟨base,by omega,bound,nextMatched,emission⟩"));
 check("Q2_base9_derived",core.includes("have large := ranges.2 qTwo")&&core.includes("have baseNine : base=9"));
 check("adapter_single_existing228_call",(adapter.match(/\bsame_small_low110_surviving_next_support\b/g)||[]).length===1);
 check("adapter_retains_previous_local",adapter.includes("have retained := previous")&&adapter.includes("obtain ⟨_base,_entry,room,rows,_q3,_q4,_q5,q8,_q12,_q13,_q14⟩ := retained")&&adapter.includes("exact ⟨previous,"));
 check("adapter_exact_Q8_actual_rows",adapter.includes("obtain ⟨matched,uNine,tNine,rZero,_qChoices⟩ := q8 qEight")&&adapter.includes("obtain ⟨lowU,lowT,lowR,_remainingRows⟩ := rows"));
 check("adapter_same_shifted_inlet",adapter.includes("MatchedEightNineLow011Entry P U W L (i+1)")&&adapter.includes("⟨room,matched,uNine,tNine,rZero,lowU,lowT,lowR⟩"));
 check("adapter_exact_second_supplier_args",compact(adapter).includes(compact("same_matched_eight_nine_low011_second_support P U W L (i+1) hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet")));
 check("adapter_whole228_result_same_index",compact(endpointData[1].source.result)===compact("SmallLow110NextSupport P U W L i ∧ MatchedEightSecondSupport P U W L (i+1)"));
 check("native_and_original26_remain_unclaimed",descriptor.native===0&&descriptor.original26_transport===false&&descriptor.canonical_reset===false&&descriptor.global_p196==="UNRESOLVED");
 check("preparation_parent_status_retained",descriptor.parent228_native==="PENDING_AT_PREPARATION");
 return {schema:"p196-cap229-current-independent-data-v1",checks,count:checks.length,failed:checks.filter(x=>!x.pass),interfaces,endpointData,scope:"New229 proofs, full17/18 interfaces and whole18 custody; existing source228116 and author22947 are not rerun.",execution:{author47:0,author_scalar_diagnostic:0,parent_source116:0,old_source_suites:0,native:0,provider_compile:0,provider_replay:0,controller:0,environment_probe:0,ref_mutation:0}};
}
