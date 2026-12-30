function reviewLate162Preparation(H, packet, original) {
  const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const test=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
  const byPath=new Map(packet.documents.map(x=>[x.path,x]));
  const doc=p=>{const d=byPath.get(p);if(!d)throw Error("MISSING_PHYSICAL_TEXT:"+p);return d;};
  const raw=p=>doc(p).text,json=p=>JSON.parse(raw(p));
  const wholePin=p=>H.pin(raw(p));
  const pinFrom=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
  for(const f of packet.index.files){
    test("physical whole identity "+f.path,same(wholePin(f.path),pinFrom(f)));
    test("physical full readback "+f.path,doc(f.path).remote_readback===true);
  }
  test("exact56 authored paths",packet.index.files.length===56&&byPath.size===56);
  const program=raw("PROGRAM.js"),driver=raw("DRIVER.js"),baseline=raw("baseline/PROGRAM.js"),oldDriver=raw("baseline/DRIVER.js");
  const programInverse=json("PROGRAM_INVERSE.json"),driverInverse=json("DRIVER_INVERSE.json");
  const inverseRecords=[];
  function inverse(label,before,after,record,n){
    test(label+" declared exact operation count",record.operations.length===n&&record.operation_count===n);
    test(label+" complete baseline pin",same(record.baseline,H.pin(before)));
    test(label+" complete successor pin",same(record.current,H.pin(after)));
    let candidate=before;
    for(let i=0;i<n;i++){
      const op=record.operations[i],occurrences=candidate.split(op.before).length-1,wanted=op.before_count??op.count;
      test(label+" exact forward region "+i,occurrences===wanted);
      candidate=candidate.split(op.before).join(op.after);
    }
    test(label+" whole forward equality",candidate===after);
    let back=after;
    for(let i=n-1;i>=0;i--){
      const op=record.operations[i],occurrences=back.split(op.after).length-1,wanted=op.before_count??op.count;
      test(label+" exact reverse region "+i,occurrences===wanted);
      back=back.split(op.after).join(op.before);
    }
    test(label+" whole reverse equality",back===before);
    inverseRecords.push({label,baseline:H.pin(before),current:H.pin(after),operations:record.operations,forward_exact:candidate===after,reverse_exact:back===before});
  }
  inverse("program",baseline,program,programInverse,19);
  inverse("driver",oldDriver,driver,driverInverse,8);
  function constBlock(text,name){
    const re=new RegExp("^  const "+name+"\\s*=","m"),hit=re.exec(text);
    if(!hit)throw Error("MISSING_PROGRAM_HELPER:"+name);
    const tail=text.slice(hit.index),next=/\n  (?:const|let) [A-Za-z_]/.exec(tail.slice(1));
    const end=next?1+next.index+1:tail.length;
    const declaration = tail.slice(0,end);
    return declaration.slice(0,declaration.lastIndexOf(";")+1)+"\n";
  }
  const unchangedNames=["div","getD","equal","norm","leftRow","clock","advance","cut","leftLow","leftHigh","leftHighDigit","partialRaw","headDomain","partialEdgeParts","depth"];
  const helperRecords=unchangedNames.map(name=>{
    const old=constBlock(baseline,name),current=constBlock(program,name);
    test("complete unchanged physical helper "+name,old===current);
    return {name,baseline:old,current,pin:H.pin(current)};
  });
  test("physical helper inventory exactly declared",same(unchangedNames,programInverse.physical_helpers_unchanged));
  const api=json("COMPLETE_API.json"),sources=new Map();
  for(const s of api.source_map){
    const body=raw(s.path),actual=H.pin(body);
    test("API complete source "+s.module,same(actual,pinFrom(s)));
    test("API physical module path "+s.module,s.module===s.path.replace(/^source\//,"").replace(/\.lean$/,"").replace(/\//g,"."));
    sources.set(s.module,{path:s.path,text:body,bytes:H.utf8(body),pin:actual});
  }
  const apiRecords=[];
  for(const [group,records] of [["own",api.own],["called",api.called]]){
    for(const r of records){
      const source=sources.get(r.module);
      test(group+" complete defining source "+r.qualified_name,!!source&&same(source.pin,r.source)&&r.source_file===source.path);
      if(!source)continue;
      const bytes=source.bytes.slice(r.start_byte,r.end_byte),fullBytes=H.utf8(r.full);
      test(group+" exact UTF8 interval "+r.qualified_name,bytes.length===fullBytes.length&&bytes.every((v,i)=>v===fullBytes[i]));
      test(group+" complete declaration reconstruction "+r.qualified_name,r.type+r.separator+r.body===r.full);
      for(const part of ["full","type","body"])test(group+" exact "+part+" pin "+r.qualified_name,same(H.pin(r[part]),r[part+"_pin"]));
      test(group+" qualified declaration name "+r.qualified_name,r.qualified_name===r.namespace+"."+r.name&&new RegExp("^(?:private )?"+r.kind+" "+r.name+"(?:\\s|\\()").test(r.full));
      test(group+" defining namespace "+r.qualified_name,source.text.includes("namespace "+r.namespace));
      apiRecords.push({...r,review_group:group,independently_verified_source_interval:true});
    }
  }
  test("complete4 own96 called12 texts",api.own.length===4&&api.called.length===96&&api.source_map.length===12);
  test("norm equation signature boundary",api.called.find(r=>r.name==="norm").type==="def norm : List Nat → Nat → List Nat × Nat"&&api.called.find(r=>r.name==="norm").separator==="\n");
  test("HeadData where separator retained",api.called.find(r=>r.name==="HeadData").separator==="where");
  const ar=n=>[...api.own,...api.called].find(r=>r.name===n);
  const literal=r=>{const t=r.body.trim();if(!/^[\[\],\s0-9]+$/.test(t))throw Error("NOT_PURE_LIST_LITERAL:"+r.name);return JSON.parse(t);};
  const input=json("INPUT.json"),boundary=json("BOUNDARY.json"),prep=packet.preparation;
  const expectedLimits={wall_ms:15000,max_nodes:30000,max_bit_obligations:60000,max_context_witnesses:50000,max_output_bytes:134217728};
  test("input complete exact scope",input.schema==="p196-late-residual162-phase53-through69-input-v1"&&input.source_phase===53&&input.terminal_phase===69&&same(input.limits,expectedLimits));
  test("boundary limits match all fields",same(boundary.limits,expectedLimits)&&same(prep.limits,expectedLimits));
  for(const [key,path] of [["input","INPUT.json"],["evaluator","PROGRAM.js"],["boundary","BOUNDARY.json"],["driver","DRIVER.js"],["complete_api","COMPLETE_API.json"],["lean_companion","Terminal22Selected16LatePrefix53Input.lean"],["program_inverse","PROGRAM_INVERSE.json"],["driver_inverse","DRIVER_INVERSE.json"]])test("preparation exact binding "+key,same(prep[key],wholePin(path)));
  for(const [key,path] of [["input","INPUT.json"],["evaluator","PROGRAM.js"],["api","COMPLETE_API.json"],["lean_companion","Terminal22Selected16LatePrefix53Input.lean"],["physical_adapter","source/P196/W20ScalarT240/LatePrefixTransport.lean"],["physical_peer","support/LATE_SOURCE_PEER.md"]])test("boundary exact binding "+key,same(boundary[key],wholePin(path)));
  test("all160 exterior literals equal Spec",same(input.left_rows,literal(ar("leftRows")))&&input.left_rows.length===8&&input.left_rows.every(r=>r.length===20));
  test("original full result identity",same(H.pin(original.text),input.provenance.source_data)&&same(original.pin,input.provenance.source_data));
  test("original complete result retained without query",original.value.status==="COMPLETE"&&original.value.nodes.length===2118&&original.value.edges.length===3912&&original.value.witnesses.length===716);
  test("all27 retained parts reconstruct exact original",Array.from({length:27},(_,i)=>raw("original/RESULT.part"+String(i).padStart(3,"0")+".txt")).join("")===original.text);
  for(const [key,path] of [["source_transport","original/TRANSPORT.json"],["source_execution","original/EXECUTION.json"],["phase53_literals","source/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdResidualThrough53Tree53.lean"],["actual_source","source/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdResidualThrough53Actual.lean"],["actual_context","source/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdResidualThrough53Context.lean"],["late_transport","source/P196/W20ScalarT240/LatePrefixTransport.lean"],["late_peer","support/LATE_SOURCE_PEER.md"]])test("provenance exact binding "+key,same(input.provenance[key],wholePin(path)));
  const literalRows=literal(ar("fullAt53")),old=original.value,oldNodes=new Map(old.nodes.map(n=>[n.id,n])),oldTerminal=old.nodes.filter(n=>n.phase===53);
  test("all162 ordered roots equal exact Lean literals",input.roots.length===162&&same(input.roots.map(r=>r.prefix),literalRows));
  test("all162 original terminal nodes represented",oldTerminal.length===162&&same(input.roots.map(r=>r.source_node_id).sort((a,b)=>a-b),oldTerminal.map(n=>n.id).sort((a,b)=>a-b)));
  const seenRows=new Set(),seenContexts=new Set(),seenWitnesses=new Set(),incidenceRows=[];
  for(const root of input.roots){
    const node=oldNodes.get(root.source_node_id);
    test("root exact original terminal "+root.id,node&&node.phase===53&&same(node.prefix,root.prefix)&&root.id===input.roots.indexOf(root)&&root.prefix.length===5&&root.prefix.every(n=>Number.isSafeInteger(n)&&n>=0&&n<=18));
    test("root unique physical prefix "+root.id,!seenRows.has(JSON.stringify(root.prefix)));seenRows.add(JSON.stringify(root.prefix));
    const contextOrigins=[];
    for(const cid of root.context_ids){
      const c=input.context_table[cid],w=old.witnesses[c?.original_witness_index],oc=old.context_table[c?.original_context_id];
      test("new incidence exact ownership "+cid,c&&c.id===cid&&c.root===root.id&&c.source_node_id===root.source_node_id&&c.code===1&&c.phase===53&&same(c.prefix,root.prefix)&&!seenContexts.has(cid));
      test("new incidence exact saved witness "+cid,w&&w.terminal_id===root.source_node_id&&same(w.terminal_prefix,root.prefix)&&w.context_id===c.original_context_id&&w.root===c.original_root&&w.query_index===c.original_query_index&&w.code===c.code&&!seenWitnesses.has(c.original_witness_index));
      test("new incidence exact original context "+cid,oc&&oc.id===c.original_context_id&&oc.root===c.original_root&&oc.query_index===c.original_query_index&&node.context_ids.includes(c.original_context_id)&&c.source_data===original.pin.git_blob);
      seenContexts.add(cid);seenWitnesses.add(c.original_witness_index);contextOrigins.push(c.original_context_id);
      incidenceRows.push({new_context:cid,new_root:root.id,original_node:root.source_node_id,original_context:c.original_context_id,original_root:c.original_root,original_query_index:c.original_query_index,original_witness_index:c.original_witness_index});
    }
    test("root every original context retained "+root.id,same(contextOrigins.slice().sort((a,b)=>a-b),node.context_ids.slice().sort((a,b)=>a-b)));
  }
  test("exact716 original incidences once each",input.context_table.length===716&&seenContexts.size===716&&seenWitnesses.size===716&&Array.from({length:716},(_,i)=>i).every(i=>seenContexts.has(i)&&seenWitnesses.has(i)));
  const depthRows=[];
  for(let s=53;s<=69;s++){
    const depth=13-Math.floor((s-21)/4),source=s<69,advance=s%4===0?1:0;
    const row={phase:s,depth,source,target_depth:source?13-Math.floor((s+1-21)/4):null,advance:source?advance:null};
    test("positive natural observed depth "+s,depth>=1&&depth<=5);
    if(source){test("successor depth recurrence "+s,row.target_depth===depth-advance);for(const b of [0,80,160])test("actual row does not wrap "+b+"+"+s,b+s+1<240&&s>=53&&s<=78);}
    depthRows.push(row);
  }
  test("declared17 exact depths",same(boundary.scope.observed_depths,depthRows.map(r=>r.depth))&&same(prep.scope.observed_depths,depthRows.map(r=>r.depth)));
  test("new guard uses full prefix head only",constBlock(program,"headGuardParts").includes("const head=getD(q,0),domain=headDomain(t);")&&constBlock(program,"headGuardParts").includes("value:domain.includes(head)")&&!constBlock(program,"headGuardParts").includes("slice("));
  test("query does not access old terminal profiles",!program.includes("input.terminal_domains")&&!program.includes("input.pair53_domain")&&!program.includes("oneGuardParts("));
  test("exact both inlet branches every source53..68",program.includes("for(let s=53;s<69;s++)")&&program.includes("for(const eta of [0,1])")&&program.includes("const raw=partialRaw(s,node.prefix,eta),dst=raw.slice(advance(s));"));
  test("no saved bit fixes a current inlet",!program.includes("origin.eta")&&!program.includes("input.witnesses")&&!program.includes("candidate_indices")&&program.includes('source_gates:"Code1 is provenance only.'));
  test("accepted branches require full physical and actual guard",program.includes("const physical=partialEdgeParts(s,node.prefix,dst,eta,raw);")&&program.includes("const guard=headGuardParts(s+1,dst);")&&program.includes("const carried=physical.value&&guard.value?before:[];"));
  test("all source contexts retained across each accepted edge",program.includes("for(const c of carried){")&&program.includes("target.contexts.add(c);")&&program.includes("source_context_ids:before")&&program.includes("carried_context_ids:carried"));
  test("witness preserves shared source path",program.includes("node.witness.get(c).concat(edgeId)")&&program.includes("if(!target.witness.has(c))")&&program.includes("if(!path || path.length!==16)"));
  test("node budget before new node",program.indexOf('ck(nodes.length<limits.max_nodes,"NODE_LIMIT")')<program.indexOf("target={id:nodes.length,phase:s+1"));
  test("obligation budget before evaluation",program.indexOf('ck(attempted<limits.max_bit_obligations,"EDGE_LIMIT")')<program.indexOf("const raw=partialRaw(s,node.prefix,eta)"));
  test("completion requires all16 layers and both bits",program.includes("layers.length===17 && edges.length===attempted")&&program.includes("edges.length===2*nodes.filter(n=>n.phase<69).length"));
  test("any search interruption preserves global unknown",program.includes('status:complete?(terminal_ids.length?"SURVIVES_THROUGH69":"DEAD_BY69"):"UNKNOWN_PARTIAL"')&&program.includes('status:complete?"COMPLETE":"PARTIAL_UNRESOLVED"')&&program.includes("surviving_roots:complete?")&&program.includes("dead_roots:complete?"));
  test("terminal witness cap and shape revoke completeness",program.includes('complete=false;failure=failure||"WITNESS_LIMIT"')&&program.includes('complete=false;failure=failure||"WITNESS_SHAPE"'));
  test("completed records retained before serialization",program.indexOf('retain({stage:"PRE_SERIALIZATION"')<program.indexOf("text=JSON.stringify(result"));
  test("candidate retained before final output checks",program.indexOf('retain({stage:"SERIALIZED_CANDIDATE"')<program.indexOf('"OUTPUT_LIMIT"'));
  test("final size and deadline revoke adoption",program.includes('ck(text.length<=limits.max_output_bytes,"OUTPUT_LIMIT");\n    checkTime();')&&program.includes("adoptable:complete && finalFailure===null"));
  const drvExpected=JSON.parse(driver.match(/  const expected=(\{[^\n]+\});/)[1]);
  for(const [key,path] of [["input","INPUT.json"],["evaluator","PROGRAM.js"],["boundary","BOUNDARY.json"],["hashing","control/integrity.js"],["bounded_hashing","control/integrity_bounded.js"]])test("driver full expected pin "+key,same(drvExpected[key],wholePin(path)));
  test("driver distinct store/attempt boundary",driver.includes("root_late_residual162_to69_execution_attempt")&&!driver.includes("frontier_code_one_residual87_to53_execution_attempt")&&driver.includes("late-residual162-phase53-through69-execution01"));
  test("independent release full pins required",driver.includes('a.ready===true')&&driver.includes('fullPin(a.independent_review)')&&driver.includes('same(a.preparation,prepared.pin)')&&driver.includes('a.authorized_evaluator_calls===1')&&driver.includes('a.old_query_calls===0&&a.native_calls===0'));
  test("source and input complete bytes checked before consumed",driver.includes('same(H.pin(r.text),pin)')&&driver.indexOf('const input=getRecord(')<driver.indexOf('const consumed={'));
  test("consumed readback before function construction",driver.indexOf('await publish("execution01/CONSUMED.json"')<driver.indexOf('const evaluate=Function('));
  test("one exact function call and no retry",driver.split("returned=evaluate(JSON.parse(input.text),retain);").length-1===1&&driver.includes('need(!load("root_late_residual162_to69_execution_attempt"),"ATTEMPT_ALREADY_CONSUMED")')&&driver.includes("retries:0,retry_permitted:false"));
  test("unknown create outcome logged before dispatch",driver.indexOf('status:"CREATE_REQUEST_NOT_YET_OBSERVED"')<driver.indexOf("const created=await tools.mcp__codex_apps__github_create_blob"));
  test("exact review bytes reread at activation",driver.includes("INDEPENDENT_REVIEW_READBACK")&&driver.includes("same(H.pin(reviewText),a.independent_review)"));
  test("raw candidate retained before hash",driver.indexOf('status:"HASH_PENDING_ORIGINAL_RETAINED"')<driver.indexOf("resultPin=pinResult(originalText)"));
  test("hash and post-call controls gate complete adoption",driver.includes("failure===null&&resultHashError===null&&returned!==null")&&driver.includes("returned.finalization_failure===null&&observedMs<=15000")&&driver.includes("resultPin.bytes<=134217728")&&driver.includes("const adopted=controlOk&&returned.adoptable===true"));
  test("control failures explicit with no retry",driver.includes('"ORIGINAL_RETAINED_CONTROL_FAILURE"')&&driver.includes('RSS:"NOT_OBSERVED_NO_HOST_PROCESS"')&&driver.includes("retry_permitted:false"));
  test("separate retained original publication",driver.includes("large-result publication is a separate lossless custody operation, never a new call."));
  const companion=raw("Terminal22Selected16LatePrefix53Input.lean");
  test("companion only4 declarations2 prints",api.own.length===4&&Array.from(companion.matchAll(/^#print axioms /gm)).length===2);
  test("initial definition is exact existing fullAt53",ar("initial53").body.trim()==="Terminal22Selected16CodeOneThirdResidualThrough53.fullAt53");
  test("depth definition exact natural formula",ar("depth").body.trim()==="13-(s-21)/4");
  test("actual guard same caps/base/row/depth",ar("caps_guards54_to69").type.includes("(hc : capsB width rows=true)")&&ar("caps_guards54_to69").type.includes("(hb : b=0 ∨ b=80 ∨ b=160)")&&ar("caps_guards54_to69").type.includes("(hs0 : 54≤s) (hs1 : s≤69)")&&ar("caps_guards54_to69").type.includes("headGuard s ((rows.getD (b+s) []).take (depth s))=true"));
  test("actual guard uses exact reviewed supplier",ar("caps_guards54_to69").body.includes("apply caps_late_head_guard width rows hc b hb s hs0 (by omega)")&&ar("caps_guards54_to69").body.includes("unfold depth\n  omega"));
  test("closed source basis remains source-only",raw("support/LATE_SOURCE_PEER.md").includes("1062")&&raw("support/LATE_SOURCE_PEER.md").includes("NATIVE_NOT_INVOKED")&&input.provenance.source_status.includes("no native acceptance"));
  test("no Lean proof escape in new companion",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(companion.replace(/^#print axioms .+$/gm,"")));
  return {
    schema:"p196-late162-independent-source-math-control-comparison-v1",
    status:checks.every(x=>x.pass)?"ALL_STATIC_CHECKS_PASS_NOT_INVOKED":"FINDINGS_RETAINED",
    checks,count:checks.length,failed:checks.filter(x=>!x.pass),inverseRecords,helperRecords,apiRecords,incidenceRows,depthRows,
    complete_program:{pin:H.pin(program),text:program},complete_driver:{pin:H.pin(driver),text:driver},
    source_scope:{roots:162,original_incidences:716,source_phases:[53,68],terminal_phase:69,depths:depthRows.map(x=>x.depth),both_inlets:[0,1]},
    limits:expectedLimits,
    classification_policy:"Only an adopted COMPLETE result could classify any root. All bounded stops remain UNKNOWN_PARTIAL; finalization/control failure prevents adoption.",
    resource_qualification:"15-second cooperative call budget including candidate serialization; separate bounded-size hash and publication. No host process, sampled RSS or hard host kill is asserted.",
    execution:{query:0,old_query:0,transition_or_guard_evaluation:0,Lean:0,native:0,host_probe:0},
    prior_physical_peer:wholePin("support/LATE_SOURCE_PEER.md"),
    qualification:"This source/math/control peer does not release execution, provide a finite certificate, establish actual cap existence, or prove an exclusion beyond the stated conditional initial family."
  };
}
