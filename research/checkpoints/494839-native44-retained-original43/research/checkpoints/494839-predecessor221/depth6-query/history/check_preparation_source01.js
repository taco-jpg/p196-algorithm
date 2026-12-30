function checkDepth6Preparation(b,H) {
  "use strict";
  const checks=[];
  const ck=(v,label,detail=null)=>{checks.push({label,pass:v===true,detail});if(v!==true)throw Error(label);};
  const eq=(a,c)=>JSON.stringify(a)===JSON.stringify(c);
  const pinEq=(a,c)=>a&&c&&a.git_blob===c.git_blob&&a.bytes===c.bytes&&a.sha256===c.sha256;
  for(const name of ["program","driver","input","cache","api","control","boundary","mapping","bounds"]){
    ck(pinEq(H.pin(b[name].text),b[name].pin),"WHOLE_ARTIFACT_PIN",{name});
  }
  const p=b.program.text,d=b.driver.text,input=b.input.value,cache=b.cache.value,bd=b.boundary.value;
  for(const [name,inv,subject]of[["program",b.programInverse.value,b.program],["driver",b.driverInverse.value,b.driver]]){
    let forward=inv.whole_before;
    for(const op of inv.operations){
      for(const at of op.positions_before.slice().reverse()){
        ck(forward.slice(at,at+op.old.length)===op.old,"FORWARD_REGION",{name,at});
        forward=forward.slice(0,at)+op.new+forward.slice(at+op.old.length);
      }
    }
    ck(forward===subject.text&&forward===inv.whole_after,"WHOLE_FORWARD_INVERSE",{name});
    let reverse=subject.text;
    for(const op of inv.operations.slice().reverse())for(const at of op.positions_after.slice().reverse()){
      ck(reverse.slice(at,at+op.new.length)===op.new,"REVERSE_REGION",{name,at});
      reverse=reverse.slice(0,at)+op.old+reverse.slice(at+op.new.length);
    }
    ck(reverse===inv.whole_before&&pinEq(H.pin(reverse),inv.before),"WHOLE_REVERSE_INVERSE",{name});
  }
  ck(b.programInverse.value.operations.length===35&&b.driverInverse.value.operations.length===8,"EXACT_EDIT_COUNTS");
  const physics=b.control.value.physics;
  ck(physics.original_block.full.replace("54<=t && t<=69","54<=t && t<=73")===physics.current_block.full,"PHYSICS_ONLY_GUARD_RANGE_CHANGED");
  ck(p.includes(physics.current_block.full),"FULL_PHYSICS_BLOCK_IN_CURRENT_PROGRAM");
  const sourceMap=new Map(b.leanSources.map(s=>[s.pin.git_blob,s]));
  for(const s of b.leanSources)ck(pinEq(H.pin(s.text),s.pin),"WHOLE_LEAN_SOURCE_PIN",{module:s.module});
  for(const r of [...b.api.value.own,...b.api.value.called]){
    const s=sourceMap.get(r.source.git_blob),sp=r.span||{start_byte:r.start_byte,end_byte:r.end_byte};
    ck(!!s,"API_SOURCE_AVAILABLE",{name:r.qualified_name});
    ck(r.full===r.type+r.separator+r.body,"API_RECONSTRUCTION",{name:r.qualified_name});
    for(const f of ["full","type","body"])ck(pinEq(H.pin(r[f]),r[f+"_pin"]),"API_COMPONENT_PIN",{name:r.qualified_name,field:f});
    ck(eq(Array.from(H.utf8(s.text)).slice(sp.start_byte,sp.end_byte),Array.from(H.utf8(r.full))),
      "API_UTF8_INTERVAL",{name:r.qualified_name});
  }
  const codeSources=new Map([b.program,b.driver,b.builder].map(x=>[x.pin.git_blob,x]));
  for(const r of [...b.control.value.top_level_functions,...b.control.value.nested_functions]){
    const s=codeSources.get(r.source.git_blob);
    ck(!!s&&pinEq(H.pin(r.full),r.full_pin),"CODE_FULL_FUNCTION_PIN",{name:r.qualified_name||r.name});
    ck(eq(Array.from(H.utf8(s.text)).slice(r.span.start_byte,r.span.end_byte),Array.from(H.utf8(r.full))),
      "CODE_COMPLETE_UTF8_INTERVAL",{name:r.qualified_name||r.name});
    ck(r.kind==="function"?r.full===r.signature+r.body:r.full===r.signature+r.separator+r.body,
      "CODE_FULL_RECONSTRUCTION",{name:r.qualified_name||r.name});
  }
  ck(input.roots.length===133&&input.predecessor_roots.length===7&&input.context_table.length===1368,"FIXED_INPUT_COUNTS");
  ck(eq(input.predecessor_roots.map(r=>r.id),[74,75,79,80,93,94,95]),"EXACT_SEVEN_PREDECESSOR_IDS");
  const seen=new Set();
  for(const root of input.roots){
    const group=Math.floor(root.id/19),x=root.id%19,pr=input.predecessor_roots[group];
    ck(root.predecessor_root_id===pr.id&&root.sixth_coefficient===x&&eq(root.prefix,pr.prefix.concat([x]))&&
      eq(root.source_context_ids,pr.context_ids)&&root.source_terminal53_node_id===pr.source_terminal53_node_id,
      "ALL19_UNFILTERED_EXTENSIONS",{id:root.id});
    ck(eq(pr,b.predecessor.root_context_groups[pr.id]),"EXACT_PREDECESSOR_GROUP",{id:root.id});
    for(let j=0;j<root.context_ids.length;j++){
      const cid=root.context_ids[j],c=input.context_table[cid],oldId=pr.context_ids[j];
      ck(!seen.has(cid)&&c.id===cid&&c.root===root.id&&c.predecessor_root_id===pr.id&&
        c.sixth_coefficient===x&&c.source_context_id===oldId&&
        c.source_terminal53_node_id===root.source_terminal53_node_id&&
        eq(c.source_binding,b.predecessor.context_table[oldId]),"FULL_PARENT_CONTEXT_PRESERVED",{root:root.id,cid});
      seen.add(cid);
    }
  }
  ck(seen.size===1368,"EXACT_PARENT_PARTITION");
  ck(cache.record_count===0&&cache.records.length===0&&cache.source_results.length===0&&
    input.limits.max_prior_records===0&&cache.audit===input.provenance.cache_audit,"EXACT_EMPTY_COMPATIBLE_CACHE");
  const spec=b.leanSources.find(s=>s.module==="P196.W20ScalarT240.Spec");
  const match=/def leftRows : List \\(List Nat\\) := ([\\s\\S]*?)\\n\\ndef leftRow/.exec(spec.text);
  ck(!!match&&eq(JSON.parse(match[1]),input.left_rows),"EXACT_SPEC_LEFT_ROWS");
  ck(eq(bd.scope.depth_schedule,[6,6,6,6,5,5,5,5,4,4,4,4,3,3,3,3,2,2,2,2,1]),"EXACT21_LAYER_DEPTHS");
  ck(p.includes("const depth=s=>14-div(s-21,4);")&&p.includes("for(let s=53;s<73;s++)")&&
    p.includes("layers.length===21")&&p.includes("path.length===20"),"EXACT_HORIZON_AND_WITNESS_LENGTH");
  ck(p.includes("for(const eta of [0,1])")&&p.includes('edges.length===2*nodes.filter(n=>n.phase<73).length'),"BOTH_BITS_COMPLETENESS_GATE");
  ck(p.includes("const inward5Of6=(q,c)=>div(getD(q,5)+c,10);")&&
    p.includes("const depth3Of6=(q,c)=>depth3Of5(q.slice(0,5),inward5Of6(q,c));"),"EXACT_SIX_TO_THREE_PORT_FORMULA");
  ck((p.match(/depth3Of6\\(node.prefix,eta\\)/g)||[]).length===3&&
    p.includes("const history=s===53?{z:gate.z,u:gate.u}:s<56?node.history:null;"),"SOURCE_HISTORY_RETAINED_THROUGH56");
  ck(p.indexOf("const gate=sourceGuard(node,eta)")<p.indexOf("const history=s===53"),"GUARD_CHECK_PRECEDES_HISTORY_FORGETTING");
  ck(p.includes("target.roots.add(rootId)")&&p.includes("for(const rootId of node.roots)")&&
    p.includes("parent_incidence_ids:root.context_ids.slice()"),"COMPLETE_ROOT_PROPAGATION_AND_EXPANSION");
  ck(!p.includes("4e2a5a14a72dd694708a6d5a467ea6b2b03fd925")&&!p.includes("first_inlet")&&
    bd.scope.backward_inlet_cuts===false,"NO_UNPROVED_SAVED_BACKWARD_INLET_CUT");
  ck(p.includes(':"UNKNOWN_PARTIAL"')&&p.includes('status:complete?"COMPLETE":"PARTIAL_UNRESOLVED"'),"BOUNDED_STOP_UNKNOWN_SAFETY");
  ck(p.includes("charge(1024)")&&p.includes("edgeBytes+(creates?1024:0)")&&p.includes("limits.max_output_bytes-4194304"),"OUTPUT_NODE_AND_RESERVE_ACCOUNTING");
  ck(b.bounds.value.finalization_reserve.total_conservative_unaccounted_upper<4194304,"STATIC_FINALIZATION_RESERVE");
  ck(d.includes("state.consumed===true")&&d.includes("state.driver_entered!==true")&&d.includes("state.original_calls=1"),"SINGLE_CONSUMED_ENTRY");
  ck(d.includes("pinEq(H.pin(payload.driver_text),release.driver)")&&
    d.includes("pinEq(H.pin(payload.program_text),boundary.program)")&&d.includes("pinEq(H.pin(payload.input_text),boundary.input)")&&
    d.includes("pinEq(H.pin(payload.cache_text),boundary.saved_cache)"),"EXACT_DRIVER_AND_PAYLOAD_RELEASE_BINDING");
  ck(d.includes("result_pin.bytes<=boundary.limits.output_utf8_bytes")&&
    d.includes("post_retention_checked:true")&&d.includes('adoption_status:"PROVISIONAL_BEFORE_FINAL_RETENTION"'),
    "FINALIZED_UTF8_AND_POST_RETENTION_ADOPTION");
  ck(d.includes("text:lastSnapshot?.text??null,result:lastSnapshot?.result??null")&&p.includes('stage:"PRE_SERIALIZATION"')&&
    p.includes('stage:"SERIALIZED_CANDIDATE"'),"AVAILABLE_VALUE_TEXT_RETENTION");
  ck(pinEq(bd.program,b.program.pin)&&pinEq(bd.input,b.input.pin)&&pinEq(bd.driver,b.driver.pin)&&pinEq(bd.saved_cache,b.cache.pin),
    "BOUNDARY_EXACT_CURRENT_ARTIFACTS");
  ck(bd.limits.total_wall_ms===45000&&bd.limits.max_nodes===30000&&bd.limits.max_physical_records===60000&&
    bd.limits.max_bit_obligations===60000&&bd.limits.output_utf8_bytes===134217728,"EXACT_PARENT_LIMITS");
  ck(bd.current_invocations.program===0&&bd.current_invocations.driver===0&&bd.current_invocations.Lean===0,"INERT_INVOCATION_STATUS");
  ck(!/\\b(?:fetch|XMLHttpRequest|execSync|spawn)\\s*\\(/.test(p+d),"NO_EXTERNAL_PROCESS_OR_NETWORK");
  return {schema:"p196-remaining7-depth6-preparation-static-comparison-v1",status:"PASS_SOURCE_INPUT_API_CONTROL_ONLY",
    checks,counts:{checks:checks.length,failed:0,roots:133,parent_incidences:1368,cache_records:0,lean_own:b.api.value.own.length,
      lean_called:b.api.value.called.length,whole_lean_texts:b.leanSources.length,complete_code_functions:41},
    operations:{query:0,physical_predicate:0,guard:0,native:0}};
}
