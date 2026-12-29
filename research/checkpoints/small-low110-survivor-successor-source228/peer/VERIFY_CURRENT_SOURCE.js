function verifySmallSurvivor228Current(files, carrier, descriptor, readback, H, U) {
  const checks=[];
  const check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const compact=s=>s.replace(/\s+/g," ").trim();
  const sourcePath="source/OneEightLow111SmallSurvivorSuccessor.lean";
  const auditPath="source/OneEightLow111SmallSurvivorSuccessorAudit.lean";
  const source=files[sourcePath],audit=files[auditPath];
  const ds=U.decls(source), da=U.decls(audit);
  const publicName="same_small_low110_surviving_next_support";
  const literalName="literal_"+publicName;
  const find=(list,name)=>{const matches=list.filter(x=>x.name===name);if(matches.length!==1)throw Error("Unique declaration "+name);return matches[0];};
  const publicDecl=find(ds,publicName), literalDecl=find(da,literalName);
  const sourceType=U.telescope(publicDecl.header), literalType=U.telescope(literalDecl.header);
  const admission=JSON.parse(files["reference/ROOT_COMPONENT_ADMISSION_221.json"]);
  const imports=s=>[...s.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]);
  const queries=s=>[...s.matchAll(/^#(check|print axioms)\s+(\S+)$/gm)].map(m=>({kind:m[1],name:m[2]}));
  check("exact16 body set",Object.keys(files).length===16&&eq(Object.keys(files).sort(),Object.keys(carrier.manifest).sort()));
  for(const [path,text] of Object.entries(files)){
    const fp=H.fingerprint(text);
    check("whole immutable carrier identity "+path,eq(fp,carrier.manifest[path]),fp);
    const rr=readback.member_readbacks.filter(x=>x.path===carrier.root+"/"+path);
    check("saved whole readback "+path,rr.length===1&&rr[0].pass===true&&rr[0].bytes===fp.bytes&&rr[0].sha256===fp.sha256&&rr[0].git_blob_sha1===fp.git_blob_sha1);
  }
  check("exact current source",eq(H.fingerprint(source),descriptor.source)&&descriptor.source.git_blob_sha1==="5f66930b6c62b6fec04ec0d60e4059fd7faab1ee");
  check("exact current full audit",eq(H.fingerprint(audit),descriptor.audit)&&descriptor.audit.git_blob_sha1==="a7a035a93585db5c063a657a3c6ad6c4631e70c1");
  check("sole accepted221 import",eq(imports(source),["OneEightLow111FifteenSixReduction"]));
  check("sole current audit import",eq(imports(audit),["OneEightLow111SmallSurvivorSuccessor"]));
  check("one new public theorem",eq(ds.filter(x=>x.kind==="theorem"&&!x.private).map(x=>x.name),[publicName]));
  check("one literal theorem",eq(da.filter(x=>x.kind==="theorem").map(x=>x.name),[literalName]));
  check("source2 query inventory",eq(queries(source),[{kind:"check",name:publicName},{kind:"print axioms",name:publicName}]));
  check("audit2 query inventory",eq(queries(audit),[{kind:"check",name:literalName},{kind:"print axioms",name:literalName}]));
  for(const [name,text] of [["source",source],["audit",audit]]){
    const code=text.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
    check(name+" no proof postulate or native tactic",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(code));
    check(name+" no warning suppression",!/(?:set_option\s+(?:linter|warningAsError)|set_option\s+diagnostics)/.test(code));
    for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 2048","set_option maxHeartbeats 8000000"])
      check(name+" exact "+option,text.includes(option));
  }
  const expectedArgs=["P","U","W","L","i","hP","hU","hT","hR","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR","state"];
  check("source complete17 argument names",eq(sourceType.args,expectedArgs));
  check("literal complete17 argument names",eq(literalType.args,expectedArgs));
  check("same14 input binder groups",sourceType.groups.length===14&&literalType.groups.length===14);
  check("actual221 admission exact immutable pin",H.fingerprint(files["reference/ROOT_COMPONENT_ADMISSION_221.json"]).git_blob_sha1==="11ba739b66d273f31272d9dc966af0ba9bb15923");
  check("actual221 admission retains all3 gates",admission.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&admission.actual_gate_commands.length===3&&admission.actual_gate_commands.every(x=>x.returncode===0));
  check("actual221 admission binds complete source",admission.exact_source===H.fingerprint(files["reference/OneEightLow111FifteenSixReduction.lean"]).git_blob_sha1);
  check("actual221 admission binds complete audit",admission.exact_audit===H.fingerprint(files["reference/OneEightLow111FifteenSixReductionAudit.lean"]).git_blob_sha1);
  check("actual221 original object retained",admission.actual_generated_object.bytes===3147640&&admission.actual_generated_object.sha256==="60d024b8cc45a48e04872d2b5df4b41165e51a8795e3864b9ea3837157f55911");
  const parent=U.decls(files["reference/OneEightLow111FifteenSixReduction.lean"]);
  for(const name of ["row_bit","row_high","row_low","row_ng"])
    check("byte-exact accepted221 helper "+name,find(ds,name).block===find(parent,name).block);
  check("source227 provenance whole binding",H.fingerprint(files["reference/Source227_Uncompiled.lean"]).git_blob_sha1==="135875aa134722f50b301bb98a2386719c97a645");
  check("source227 excluded as import",!imports(source).some(x=>/PositiveMaxima|Source227/.test(x)));
  const foundation=U.decls(files["reference/Foundation.lean"]);
  check("exact original Foundation whole binding",H.fingerprint(files["reference/Foundation.lean"]).git_blob_sha1==="8a865176625283648a8a20dd2411ed77670eb0a2");
  check("Foundation original head identity",compact(find(foundation,"next_column_overflow_outer").header)===compact("theorem next_column_overflow_outer (q : Nat → Nat) (L : Nat) (hL : 0 < L) (hc : carry q L = 1) : nextColumns q L 0 + 10 * carry q 1 = q 0 + 1"));
  const ancestors=U.decls(files["reference/ActualAncestorPhaseClosure.lean"]);
  const matched=U.decls(files["reference/NineMatchedAncestorPorts.lean"]);
  check("exact actual ancestor source",H.fingerprint(files["reference/ActualAncestorPhaseClosure.lean"]).git_blob_sha1==="fdceba699779055a93892e2d2d2a0c128eace654");
  check("matched definition actual reflected factor",compact(find(matched,"Matched").body)===compact("A i = base + 9 * carry A (V - i) ∧ carry A (i + 1) = carry A (V - i)"));
  check("upper definition actual carries",compact(find(ancestors,"UpperMismatch").body)===compact("A i = 9 ∧ carry A (i + 1) = 0 ∧ carry A (V - i) = 1"));
  const definitionNames=["SmallLow110Survivor","SmallLow110SurvivingAt","SmallLow110SurvivingEntry","SmallMatchedNextRange","SmallLow011SelectedRows","SmallLow110NextSupport"];
  check("six exact source predicates",eq(ds.filter(x=>x.kind==="def").map(x=>x.name),definitionNames));
  const templateDefinitions=Object.fromEntries(definitionNames.map(n=>[n,find(ds,n)]));
  templateDefinitions.Matched=find(matched,"Matched");
  templateDefinitions.UpperMismatch=find(ancestors,"UpperMismatch");
  const authorTemplates=JSON.parse(files["LITERAL_TEMPLATES.json"]).templates;
  const templates={};
  for(const [name,d] of Object.entries(templateDefinitions)){
    const args=U.telescope(d.header).args;
    templates[name]={args,body:U.leanTypeAST(U.eraseScopedLiteralLets(d.body))};
    check("source-bound complete template "+name,eq(args,authorTemplates[name].args)&&d.body===authorTemplates[name].body);
  }
  let fresh=0;
  function substitute(n,env,renamed={}){
    if(n.atom!==undefined){if(Object.hasOwn(renamed,n.atom))return {atom:renamed[n.atom]};return Object.hasOwn(env,n.atom)?env[n.atom]:n;}
    if(n.op==="∀"||n.op==="∃"){
      const e={...env},r={...renamed};
      const bind=n.bind.map(x=>{delete e[x];const label="__cap228_bound_"+fresh++;r[x]=label;return label;});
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
  const interfaces=[];
  for(let i=0;i<sourceType.groups.length;i++){
    const a=groupParts(sourceType.groups[i]),b=groupParts(literalType.groups[i]);
    const sa=alpha(expand(parse(a.type))),la=alpha(parse(b.type));
    check("complete binder "+(i+1)+" "+a.names.join(","),eq(a.names,b.names)&&eq(sa,la));
    interfaces.push({kind:"binder",index:i+1,names:a.names,source_type:a.type,literal_type:b.type,expanded_source_ast:sa,literal_ast:la});
  }
  const sr=alpha(expand(parse(sourceType.result))),lr=alpha(parse(literalType.result));
  check("entire expanded literal result",eq(sr,lr));
  interfaces.push({kind:"result",source_type:sourceType.result,literal_type:literalType.result,expanded_source_ast:sr,literal_ast:lr});
  check("literal contains no source predicate aliases",definitionNames.every(n=>!new RegExp("\\b"+n+"\\b").test(literalDecl.header))&&!/\b(?:Matched|UpperMismatch)\b/.test(literalDecl.header));
  check("literal exact17 supplier arguments",compact(literalDecl.body)===compact("by exact "+publicName+" "+expectedArgs.join(" ")));
  const head=find(ds,"head_ten_next_three_low_zero").body;
  check("original head supplier used once",(head.match(/\bnext_column_overflow_outer\b/g)||[]).length===1);
  check("head actual emission supplied",head.includes("have actual := hPU 0 (by omega)")&&head.includes("rw [actual,pOne,hP0] at emitted"));
  check("three head cut bounds",head.includes("have uOne : U 0=1")&&head.includes("have tSmall : T 0≤3")&&head.includes("have rSmall : R 0≤7"));
  check("same current witness saved before destructuring",publicDecl.body.includes("have originalData := data")&&publicDecl.body.includes("obtain ⟨inside,bases,matched,uCurrent,lowU,lowT,lowR,survivors⟩ := data"));
  check("internally derived room",publicDecl.body.includes("have room : j<W := by")&&publicDecl.body.includes("have terminal : W=i+1")&&publicDecl.body.includes("have index : L-(i+1)=1"));
  check("same ancestor actual11 arguments",compact(publicDecl.body).includes(compact("same_matched_ancestor_phase_step P U W i base hP room hGrowP hPU (by omega) matched")));
  check("one same ancestor call",(publicDecl.body.match(/\bsame_matched_ancestor_phase_step\b/g)||[]).length===1);
  check("next physical rows retained",publicDecl.body.includes("⟨nextLowU,nextLowT,nextLowR,aBit,bBit,cBit,et,er,eq,uh.symm,th.symm,rh.symm⟩"));
  check("same base and complete original state in conclusion",publicDecl.body.includes("exact ⟨base,originalData,room,physical,q3,q4,q5,q8,q12,q13,q14⟩"));
  const supports=find(ds,"SmallLow110NextSupport").body;
  for(const [q,lo,hi] of [[3,1,3],[4,3,6],[5,6,8],[12,2,5],[13,5,7]])
    check("exact guarded matched interval Q"+q,supports.includes("Q i="+q+" → SmallMatchedNextRange P U W j base "+lo+" "+hi));
  check("Q8 actual matched8 and small nextQ retained",supports.includes("Q i=8 → Matched P W j 8 ∧ U j=9 ∧ T j=9 ∧ R j=0 ∧")&&supports.includes("(Q j=1 ∨ Q j=2)"));
  check("Q14 actual upper alternative retained",supports.includes("(UpperMismatch P W j ∧ U j=12)"));
  check("uncompiled and no original26 admission",descriptor.status==="SOURCE_ONLY_INDEPENDENT_REVIEW_AND_NATIVE_PENDING"&&descriptor.original26_transport==="NOT_YET_CONSTRUCTED");
  check("author execution fields remain zero",Object.values(descriptor.execution).every(x=>x===0));
  return{schema:"p196-cap228-current-independent-data-v1",checks,count:checks.length,failed:checks.filter(x=>!x.pass),interfaces,execution:{author33:0,author_scalar_diagnostic:0,old_suites:0,native:0,provider_replay:0,controller:0},scope:"Current independent source, full17 interface, exact supplier custody, and whole16 carrier only"};
}
