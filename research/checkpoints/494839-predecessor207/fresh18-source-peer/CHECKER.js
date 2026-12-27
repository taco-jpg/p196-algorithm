function reviewFresh18Direct(args) {
  "use strict";
  const {index,sources,result,api,H}=args;
  const checks=[],rows=[],parts=[],joins=[],calls=[];
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
  const byPin=new Map(sources.map(f=>[f.pin.git_blob,f]));
  const own=new Map(api.own.map(r=>[r.name.split(".").at(-1),r]));
  const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
  const parseList=name=>JSON.parse(own.get(name).body.trim());
  const parseTree=body=>{
    const token=body.match(/\.node|\.empty|\[[\d,\s]*\]|\(|\)/g)||[];
    if(token.join("").replace(/\s/g,"")!==body.replace(/\s/g,""))throw Error("non-literal tree token");
    let p=0;const go=()=>{
      if(token[p]===".empty"){p++;return [];}
      if(token[p++]!=="("||token[p++]!==".node")throw Error("tree node shape");
      const l=go(),q=JSON.parse(token[p++]),r=go();
      if(token[p++]!==")")throw Error("tree closing token");
      return [...l,q,...r];
    };
    const out=go();if(p!==token.length)throw Error("unconsumed tree tokens");return out;
  };
  ck("exact_subject_count",index.subjects.length===9);
  ck("exact_source_result_binding",same(index.original_result,H.pin(result.text)));
  ck("closed_saved_result",result.value.status==="COMPLETE"&&result.value.counts.physical_nodes===230);
  ck("source_only_status",index.subjects.every(s=>s.status==="NOT_INVOKED"));
  let prints=0;
  for(const s of index.subjects){
    const f=byPin.get(s.source.git_blob);
    ck("source_pin:"+s.module,!!f&&same(H.pin(f.text),s.source));
    const imports=[...f.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
    const actualPrints=[...f.text.matchAll(/^#print axioms (.+)$/gm)].map(m=>"W20ScalarT240.Terminal22Selected16Fresh18Through58."+m[1]);
    ck("imports:"+s.module,same(imports,s.imports));
    ck("prints:"+s.module,same(actualPrints,s.axiom_commands));
    ck("no_escape:"+s.module,!/\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b/.test(f.text.replace(/^#print axioms.*$/gm,"")));
    prints+=actualPrints.length;
  }
  ck("prints36",prints===36);ck("own72",api.own.length===72);
  for(const r of [...api.own,...api.called,...api.supporting_declarations]){
    const f=byPin.get(r.source.git_blob);
    ck("api_source:"+r.name,!!f&&same(f.pin,r.source));
    ck("api_reconstruct:"+r.name,r.type+r.separator+r.body===r.full);
    ck("api_full_pin:"+r.name,same(H.pin(r.full),r.full_pin));
    ck("api_type_pin:"+r.name,same(H.pin(r.type),r.type_pin));
    ck("api_body_pin:"+r.name,same(H.pin(r.body),r.body_pin));
    const fb=H.utf8(f.text),rb=H.utf8(r.full);
    ck("api_interval:"+r.name,r.end_utf8-r.start_utf8===rb.length&&rb.every((x,i)=>fb[r.start_utf8+i]===x));
  }
  const nodeById=new Map(result.value.nodes.map(n=>[n.id,n])),edgeGroups=new Map();
  for(const e of result.value.edges){if(!edgeGroups.has(e.source_id))edgeGroups.set(e.source_id,[]);edgeGroups.get(e.source_id).push(e);}
  const layerRows=new Map();
  for(let s=53;s<=58;s++){
    const data=parseList("fullAt"+s),nodes=result.value.nodes.filter(n=>n.phase===s).sort((a,b)=>cmp(a.prefix,b.prefix));
    layerRows.set(s,data);
    ck("saved_rows_exact:"+s,same(data,nodes.map(n=>n.prefix)));
    ck("row_uniqueness:"+s,new Set(data.map(q=>JSON.stringify(q))).size===data.length);
    ck("tree_inorder_exact:"+s,same(parseTree(own.get("fullTree"+s).body),data));
    ck("forest_leaf:"+s,own.get("fullForest"+s).body===".leaf fullTree"+s);
    ck("members_rfl:"+s,own.get("full_members"+s).full==="theorem full_members"+s+" : forestMembers fullForest"+s+"=fullAt"+s+" := by\n  rfl");
    for(let i=0;i<data.length;i++){
      const n=nodes[i],pair=edgeGroups.get(n.id)||[];
      ck("row_pin_join:"+s+":"+i,same(data[i],n.prefix));
      ck("both_saved_inlets:"+n.id,same(pair.map(e=>e.eta).sort(),[0,1]));
      rows.push({phase:s,literal_index:i,node_id:n.id,prefix:n.prefix,context_ids:n.context_ids,source:own.get("fullAt"+s).source});
      for(const e of pair){
        const carried=e.partial_edge.value&&e.target_guard.value,target=e.target_id===null?null:nodeById.get(e.target_id);
        ck("saved_edge_literal_join:"+e.id,same(e.source_context_ids,n.context_ids)&&(carried?!!target&&target.phase===s+1&&same(target.prefix,e.destination):e.target_id===null));
        joins.push({edge_id:e.id,source_id:n.id,phase:s,literal_index:i,eta:e.eta,stored_partial:e.partial_edge.value,stored_guard:e.target_guard.value,carried,target_id:e.target_id,destination:e.destination,record_origin:e.record_origin});
      }
    }
  }
  ck("empty58_literal",same(layerRows.get(58),[]));
  ck("empty58_statement",own.get("full_empty58").full==="theorem full_empty58 : fullAt58=[] := rfl");
  let partCount=0;
  for(let s=53;s<58;s++){
    const rs=layerRows.get(s),names=[],proofs=[];
    for(let i=0;i<rs.length;i+=16){
      const z=String(i/16).padStart(3,"0"),name="fullPart"+s+"_"+z,proof="fullPartStep"+s+"_"+z;
      names.push(name);proofs.push(proof);partCount++;
      const literal=parseList(name);
      ck("part_rows:"+name,same(literal,rs.slice(i,i+16)));
      ck("part_statement_body:"+proof,own.get(proof).full==="theorem "+proof+" :\n    forestStepClaim "+s+" "+name+" fullForest"+(s+1)+" (guard "+(s+1)+") := by\n  unfold forestStepClaim\n  decide +kernel");
      parts.push({phase:s,name,proof,range:[i,Math.min(i+16,rs.length)],rows:literal,bit_obligations:literal.length*2});
    }
    const cat=i=>i===names.length-1?names[i]:"("+names[i]+" ++ "+cat(i+1)+")";
    const compose=i=>i===names.length-1?proofs[i]:"(PrefixTreeForest.append_sources "+s+" "+names[i]+" "+cat(i+1)+" fullForest"+(s+1)+" (guard "+(s+1)+") "+proofs[i]+" "+compose(i+1)+")";
    const expected="theorem fullStep"+s+" :\n    forestStepClaim "+s+" fullAt"+s+" fullForest"+(s+1)+" (guard "+(s+1)+") := by\n  change forestStepClaim "+s+" "+cat(0)+" fullForest"+(s+1)+" (guard "+(s+1)+")\n  exact "+compose(0);
    ck("whole_append_proof:"+s,own.get("fullStep"+s).full===expected);
    ck("all_saved_pair_implications:"+s,joins.filter(e=>e.phase===s).length===2*rs.length);
    for(const e of joins.filter(e=>e.phase===s&&e.carried))ck("saved_target_in_next_literal:"+e.edge_id,layerRows.get(s+1).some(q=>same(q,e.destination)));
  }
  ck("parts17",partCount===17);ck("parts_cover460",parts.reduce((n,p)=>n+p.bit_obligations,0)===460);
  ck("all230_literal_joins",rows.length===230);ck("all460_pair_joins",joins.length===460);
  const get=(list,name)=>list.find(r=>r.name.endsWith("."+name)),claim=get(api.called,"forestStepClaim");
  ck("full_universal_predicate",claim.full.includes("∀ c : Fin 2,")&&claim.full.includes("partialEdgeB s q")&&claim.full.includes("guard ((partialRaw")&&claim.full.includes("forestContains"));
  ck("guard_is_late_head",own.get("guard").body==="LatePrefixTransport.headGuard");
  const actual=own.get("caps_phase53_excluded").full,schedule=[[53,5,5],[54,5,5],[55,5,5],[56,5,4],[57,4,4]];
  for(const [s,k,kn] of schedule){
    const h=s===53?"hentry":"h"+s;
    const fragment="LatePrefixTransport.caps_late_guarded_forward_mem width rows hc b hb\n        "+s+" (by decide) (by decide) "+k+" (by decide) (by omega)\n        fullAt"+s+" (forestMembers fullForest"+(s+1)+") (guard "+(s+1)+") "+h;
    ck("actual_same_row_call:"+s,actual.includes(fragment));
    ck("actual_guard:"+s,actual.includes("LatePrefixTransport.caps_late_head_guard width rows hc b hb\n            "+(s+1)+" (by decide) (by decide) "+kn+" (by decide)"));
    ck("actual_finite_call:"+s,actual.includes("forest_step_members\n          "+s+" fullAt"+s+" fullForest"+(s+1)+" (guard "+(s+1)+") fullStep"+s));
    calls.push({source_phase:s,target_phase:s+1,source_depth:k,target_depth:kn,source_premise:h,same_rows:"rows",same_base:"b",same_caps:"hc",inlet:"actual omitted-suffix norm at b+s, selected as Fin2 by LatePrefixTransport",guard:"headGuard "+(s+1)});
  }
  ck("actual_five_calls",(actual.match(/LatePrefixTransport\.caps_late_guarded_forward_mem/g)||[]).length===5);
  ck("actual_width5_boundary",actual.includes("(hw5 : 5≤width)")&&!actual.includes("6≤width"));
  ck("actual_empty_contradiction",actual.endsWith("simpa only [full_empty58,List.not_mem_nil] using h58"));
  const residual=JSON.parse(get(api.called,"residual53").body.trim());
  ck("exact18_context_equality",same(layerRows.get(53),residual));
  ck("context_equality_statement",own.get("phase53_rows_eq_residual").full==="theorem phase53_rows_eq_residual :\n    fullAt53=Terminal22Selected16Fresh43Through53.residual53 := by decide");
  const final=own.get("caps_residual24_excluded");
  ck("final_actual_code_preserved",final.type.includes("(code : Fin 8)")&&final.type.includes("(hremaining : code.val/2=1)")&&final.type.includes("highCarry (b+22)")&&final.type.includes("2*highCarry (b+23)")&&final.type.includes("4*highCarry (b+24)"));
  ck("final_width_guards_preserved",final.type.includes("(hw15 : 15≤width)")&&final.type.includes("(h27 :")&&final.type.includes("(h36 :"));
  ck("final_unchanged_entry_domain",final.type.includes("(hsrc : (rows.getD (b+24) []).take 15∈Terminal22Selected16FreshPhase23Code1Residual.residual24Rows)"));
  ck("final_whole_call",final.body==="by\n  have h53 := (Terminal22Selected16Fresh43Through53.caps_residual24_cover18\n    width rows hc b hb hw15 h27 h36 code hcode hremaining hsrc).2\n  exact caps_residual53_excluded width rows hc b hb (by omega) h53");
  for(const [name,callee] of [["caps_unmatched45_excluded","Terminal22Selected16Fresh43Through53.caps_unmatched45_cover18"],["caps_fresh45_excluded","Terminal22Selected16FreshPhase45Partition.caps_phase45_unmatched"],["caps_fresh36_excluded","Terminal22Selected16FreshResidual36Through45.caps_entry36_endpoint45"]])
    ck("context_same_arguments:"+name,own.get(name).body.includes(callee+"\n    width rows hc b hb hw15 h27 h36 hentry"));
  return {schema:"p196-fresh18-through58-independent-static-comparison-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",counts:{checks:checks.length,failed:checks.filter(c=>!c.pass).length,own:api.own.length,called:api.called.length,support:api.supporting_declarations.length,sources:sources.length,rows:rows.length,parts:parts.length,bit_joins:joins.length,prints},checks,literal_rows:rows,partitions:parts,saved_bit_joins:joins,actual_call_schedule:calls,qualification:"Static exact-source/API/literal/saved-record joins only. The prior 7545-check DAG audit is reused. No partialEdgeB, partialRaw, guard, transition, recurrence, generator, compiler, or native evaluator was called."};
}
