function checkLate97SourcePacket(files, own, called, controls, H) {
  const checks=[],ck=(v,label,detail)=>checks.push({label,pass:v===true,detail:detail??null});
  const byPath=new Map(files.map(f=>[f.path,f]));
  for(const f of files){const p=H.pin(f.text);ck(p.git_blob===f.pin.git_blob&&p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256,"WHOLE_SOURCE_IDENTITY",{path:f.path});}
  for(const r of own.concat(called)){
    const f=byPath.get(r.source_file),at=f?.text.indexOf(r.full)??-1;
    ck(!!f&&at>=0&&f.text.indexOf(r.full,at+1)<0,"COMPLETE_DECLARATION_UNIQUE",{name:r.qualified_name});
    ck(r.type+r.separator+r.body===r.full,"TYPE_SEPARATOR_BODY_RECONSTRUCTION",{name:r.qualified_name});
    for(const field of ["full","type","body"]){
      const p=H.pin(r[field]),q=r[field+"_pin"];
      ck(p.git_blob===q.git_blob&&p.bytes===q.bytes&&p.sha256===q.sha256,"DECLARATION_FIELD_PIN",{name:r.qualified_name,field});
    }
    ck(at>=0&&H.utf8(f.text.slice(0,at)).length===r.span.start_byte&&
      H.utf8(f.text.slice(0,at+r.full.length)).length===r.span.end_byte,
      "WHOLE_UTF8_DECLARATION_INTERVAL",{name:r.qualified_name});
  }
  ck(own.length===10&&called.length===23,"COMPLETE_API_COUNTS");
  const lean=files.filter(f=>f.kind==="NEW_LEAN");
  ck(lean.length===2,"TWO_NEW_LEAN_SOURCES");
  ck(lean.reduce((n,f)=>n+(f.text.match(/^#print axioms /gm)||[]).length,0)===4,"EXACT_FOUR_PRINTS");
  for(const f of lean)ck(!/^\s*(axiom|opaque)\b|\bsorry\b|\bnative_decide\b/.test(f.text),
    "NO_NEW_AXIOM_OR_NATIVE_SHORTCUT",{path:f.path});
  const program=controls.program.text,driver=controls.driver.text;
  ck(program.includes(controls.physics.text),"EXACT_PRIOR_PHYSICAL_BLOCK");
  ck(program.indexOf(controls.physics.text)===program.lastIndexOf(controls.physics.text),"SINGLE_PHYSICAL_BLOCK");
  const programAnchors=[
    'limits.max_context_witnesses===1029','const depth3Of5=(q,c)=>',
    'if(node.phase===55)','if(node.phase===56)',
    'node.phase>=57&&node.history===null','s===53?{z:gate.z,u:gate.u}:s<56?node.history:null',
    'const key=physicalKey(s,src,eta),seen=physicalMemo.get(key)',
    'if(seen!==undefined){sharedPhysical++;return physical_records[seen];}',
    'const old=oldCache.get(key)','origin:{kind:"SAVED_OLD162"',
    'origin:{kind:"NEW_PHYSICAL_EVALUATION"}','for(const eta of [0,1])',
    'for(const rootId of node.roots){target.roots.add(rootId);',
    'carried_all_source_roots:carried','parent_incidence_ids:root.context_ids.slice()',
    'status:complete?(terminal_ids.length?"SURVIVES_THROUGH69":"DEAD_BY69"):"UNKNOWN_PARTIAL"',
    'retain({stage:"PRE_SERIALIZATION",result,text:null})',
    'retain({stage:"SERIALIZED_CANDIDATE",result,text})',
    'ck(text.length<=limits.max_output_bytes,"OUTPUT_LIMIT")',
    'pending_physical_record:pendingPhysical','limits.max_output_bytes-4194304',
    'edges.length===2*nodes.filter(n=>n.phase<69).length'
  ];
  for(const anchor of programAnchors)ck(program.includes(anchor),"CONTROL_PROGRAM_ANCHOR",{anchor});
  const driverAnchors=[
    'state.consumed===true && state.driver_entered!==true',
    'release.authorized_calls===1','consumed.request_ordinal===1',
    'pinEq(H.pin(payload.cache_text),boundary.saved_cache)',
    'boundary.scope.linked_parent_incidences===1029',
    'boundary.limits.total_wall_ms===45000',
    'boundary.limits.output_utf8_bytes===134217728',
    'state.entered=true;state.original_calls=1;',
    'RAW_RESULT_RETAINED_BEFORE_IDENTITY','result_pin.bytes<=boundary.limits.output_utf8_bytes',
    'post_retention_checked:true','POST_RETENTION_WALL_LIMIT',
    'original_calls:state.original_calls,retries:0'
  ];
  for(const anchor of driverAnchors)ck(driver.includes(anchor),"CONTROL_DRIVER_ANCHOR",{anchor});
  ck(driver.indexOf('const evaluate=Function(')<driver.indexOf('state.entered=true;state.original_calls=1;'),
    "PARSE_FAILURE_DOES_NOT_COUNT_AS_QUERY_CALL");
  ck(driver.indexOf('ORIGINAL_CALL_RESERVED_BEFORE_INVOCATION')<driver.indexOf('state.entered=true;state.original_calls=1;'),
    "PRE_CALL_RETENTION_PRECEDES_QUERY_COUNT");
  ck(controls.program.syntax==="PARSE_ONLY_PASS"&&controls.driver.syntax==="PARSE_ONLY_PASS","RETAINED_SYNTAX_ONLY_RECEIPTS");
  ck(controls.program.invoked===false&&controls.driver.invoked===false,"SUBJECTS_NOT_INVOKED");
  const depths=[5,5,5,5,4,4,4,4,3,3,3,3,2,2,2,2,1];
  for(let i=0;i<17;i++)ck(13-Math.floor((53+i-21)/4)===depths[i],"EXACT_POSITIVE_DEPTH",{phase:53+i,depth:depths[i]});
  for(let i=0;i<16;i++)ck(depths[i]-((53+i)%4===0?1:0)===depths[i+1],"MOVING_DEPTH_LINK",{phase:53+i});
  let previous=97;const bounds=[97];
  for(let i=1;i<17;i++){const n=i<=3?2*previous:Math.min(2*previous,19**(depths[i]-1));bounds.push(n);previous=n;}
  const nodeBound=bounds.reduce((a,b)=>a+b,0),edgeBound=2*(nodeBound-bounds.at(-1));
  ck(nodeBound===20699&&edgeBound===41396,"STRUCTURAL_NODE_BIT_UPPER_BOUNDS",{bounds,nodeBound,edgeBound});
  ck(nodeBound<=30000&&edgeBound<=60000,"LIMITS_COVER_STRUCTURAL_BOUNDS");
  const largestNode={id:29999,phase:69,prefix:[18,18,18,18,18],history:{z:7,u:1},root_ids:Array.from({length:97},(_,i)=>i)};
  ck(JSON.stringify(largestNode).length+1<512,"NODE_ACCOUNTING_RESERVE",{bytes:JSON.stringify(largestNode).length+1});
  ck(bounds.at(-1)===1,"SINGLETON_HEAD69_TERMINAL_BOUND");
  const defs=lean.find(f=>f.path.endsWith("Defs.lean.txt")).text,consumer=lean.find(f=>f.path.endsWith("Consumer.lean.txt")).text;
  for(const s of [53,54,55,56]){
    ck(defs.includes("have he"+s+" := LatePrefixTransport.caps_late_partial_edge"),"SAME_ACTUAL_EARLY_EDGE",{phase:s});
    ck(defs.includes("let c"+s+" : Fin 2 := ⟨highCarry (b+"+s+")"),"SAME_ACTUAL_EARLY_CARRY",{phase:s});
  }
  for(let s=57;s<=68;s++){
    ck(consumer.includes("(cert.nextSteps "+s+" (by decide) (by decide))"),"EVERY_LATE_CERTIFICATE_PREMISE",{phase:s});
    ck(consumer.includes("(forest_step_members "+s+" "),"EXISTING_FOREST_MEMBER_ADAPTER",{phase:s});
  }
  ck(defs.includes("∀ c53 c54 c55 c56 : Fin 2"),"ALL_SIXTEEN_EARLY_INLET_COMBINATIONS");
  ck(consumer.includes("(hempty : forestMembers (cert.forests 69) = [])"),"EMPTY_ENDPOINT_REMAINS_EXPLICIT");
  return {schema:"p196-late97-source-control-static-comparison-v1",checks,
    counts:{checks:checks.length,failed:checks.filter(x=>!x.pass).length},
    structural_bounds:{depths,per_phase_nodes:bounds,nodes:nodeBound,bits:edgeBound,
      assumptions:"Both bits, exact headDomain singleton at54..69, coefficients0..18, history forgotten at57. This is a combinatorial bound, not a physical evaluation."},
    invocation_counts:{new_query:0,old_query:0,physical_predicate:0,Lean:0}};
}