function inspectFresh51FiniteSources(sources,lineage,result,input,api){
 const checks=[],bindings=[];
 const ck=(id,ok,detail)=>checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const own=new Map(api.own.map(x=>[x.name,x])),sourceMap=new Map(sources.map(x=>[x.module,x]));
 const sorted=rs=>rs.slice().sort((a,b)=>{for(let j=0;j<a.length;j++)if(a[j]!==b[j])return a[j]-b[j];return a.length-b.length;});
 const readList=name=>JSON.parse(own.get(name).body.trim());
 const parseTree=name=>{
  const text=own.get(name).body.trim(),rx=/\.node|\.empty|\[|\]|\(|\)|,|\d+/g,ts=[...text.matchAll(rx)].map(m=>m[0]);
  ck("tree."+name+".token_grammar",text.replace(rx,"").trim()==="");
  let p=0;
  const list=()=>{if(ts[p++]!=="[")throw Error(name+" row");const a=[];while(ts[p]!=="]"){a.push(Number(ts[p++]));if(ts[p]===",")p++;else if(ts[p]!=="]")throw Error(name+" comma");}p++;return a;};
  const tree=()=>{if(ts[p]===".empty"){p++;return{rows:[],depth:0,count:0};}if(ts[p++]!=="("||ts[p++]!==".node")throw Error(name+" node");const l=tree(),r=list(),h=tree();if(ts[p++]!==")")throw Error(name+" close");return{rows:[...l.rows,r,...h.rows],depth:Math.max(l.depth,h.depth)+1,count:l.count+h.count+1};};
  const out=tree();ck("tree."+name+".complete_parse",p===ts.length);return out;
 };
 const nodeById=new Map(result.nodes.map(n=>[n.id,n])),nodeByRow=new Map(result.nodes.map(n=>[n.phase+"|"+JSON.stringify(n.prefix),n]));
 const edgeBySource=new Map();for(const e of result.edges){if(!edgeBySource.has(e.source_id))edgeBySource.set(e.source_id,[]);edgeBySource.get(e.source_id).push(e);}
 for(const s of sources){
  ck("source."+s.module+".native_none",!/\b(?:sorry|admit|unsafe|native_decide)\b/.test(s.text));
  ck("source."+s.module+".settings",s.text.includes("set_option maxHeartbeats 4000000")&&s.text.includes("set_option maxRecDepth 10000"));
  ck("source."+s.module+".print_identities",eq([...s.text.matchAll(/^#print axioms (\S+)/gm)].map(m=>"W20ScalarT240.Terminal22Selected16FreshResidual36Through45."+m[1]),s.prints));
  const imports=[...s.text.matchAll(/^import (\S+)/gm)].map(m=>m[1]);
  for(const im of imports)ck("import."+s.module+"."+im,sourceMap.has(im)||api.reference_texts.some(r=>r.module===im));
 }
 for(const layer of lineage.layers){
  const p=layer.phase;
  for(const kind of ["all","dead"]){
   const rn=(kind==="all"?"rows":"deadRows")+p,tn=(kind==="all"?"tree":"deadTree")+p,fn=(kind==="all"?"forest_rows":"forest_deadRows")+p;
   const rows=readList(rn),actualNodes=kind==="all"?result.nodes.filter(n=>n.phase===p):result.nodes.filter(n=>n.phase===p&&n.context_ids.some(c=>lineage.dead_root_ids.includes(c)));
   ck("literal."+rn+".original_rows",eq(rows,sorted(actualNodes.map(n=>n.prefix))));
   ck("literal."+rn+".lineage_rows",eq(rows,kind==="all"?layer.all_rows:layer.dead_rows));
   ck("literal."+rn+".unique",new Set(rows.map(JSON.stringify)).size===rows.length);
   const tr=parseTree(tn);ck("tree."+tn+".full_inorder",eq(tr.rows,rows)&&tr.count===rows.length);
   ck("tree."+tn+".balanced_depth",tr.depth<=Math.ceil(Math.log2(rows.length+1)));
   ck("tree."+fn+".exact_correspondence",own.get(fn).type.trim()==="theorem "+fn+" : forestMembers (.leaf "+tn+")="+rn&&own.get(fn).body.trim()==="by\n  rfl");
  }
 }
 for(const part of lineage.parts){
  const def=own.get(part.name),pr=own.get(part.name+"_ok"),rows=readList(part.name);
  ck("partition."+part.name+".exact_literal",eq(rows,part.rows)&&rows.length<=16&&rows.length>0);
  ck("partition."+part.name+".full_claim",pr.type.trim()==="theorem "+part.name+"_ok :\n    forestStepClaim "+part.phase+" "+part.name+" (.leaf "+part.target+") ("+part.guard+")");
  ck("partition."+part.name+".explicit_unfold_kernel",pr.body.trim()==="by\n  unfold forestStepClaim\n  decide +kernel");
  const targets=readList((part.kind==="all"?"rows":"deadRows")+(part.phase+1)),tkeys=new Set(targets.map(JSON.stringify));
  const entries=rows.map((q,j)=>{
   const n=nodeByRow.get(part.phase+"|"+JSON.stringify(q)),es=edgeBySource.get(n?.id)||[];
   ck("partition."+part.name+".row"+j+".both_saved_bits",!!n&&eq(es.map(e=>e.eta).sort(),[0,1]));
   for(const e of es)if(e.target_id!==null)ck("partition."+part.name+".edge"+e.id+".target_literal",tkeys.has(JSON.stringify(nodeById.get(e.target_id).prefix)));
   return{row_index:j,node_id:n?.id,prefix:q,context_ids:n?.context_ids,bit_record_ids:es.map(e=>e.id),accepted_target_ids:es.filter(e=>e.target_id!==null).map(e=>e.target_id)};
  });
  bindings.push({phase:part.phase,kind:part.kind,part:part.name,target:part.target,guard:part.guard,entries});
 }
 for(let p=36;p<=44;p++)for(const kind of["all","dead"]){
  const ps=lineage.parts.filter(x=>x.phase===p&&x.kind===kind),rn=(kind==="all"?"rows":"deadRows")+p,flat=ps.flatMap(x=>x.rows);
  ck("partition_coverage."+kind+"."+p,eq(flat,readList(rn)));
  const assoc=j=>j===ps.length-1?ps[j].name:ps[j].name+" ++ ("+assoc(j+1)+")",sn=(kind==="all"?"source_rows":"source_deadRows")+p,step=(kind==="all"?"step":"deadStep")+p,target=(kind==="all"?"tree":"deadTree")+(p+1);
  ck("append."+sn+".explicit_association",own.get(sn).type.trim()==="theorem "+sn+" : "+rn+"="+assoc(0)&&own.get(sn).body.trim()==="by\n  rfl");
  ck("step."+step+".type",own.get(step).type.trim()==="theorem "+step+" :\n    forestStepClaim "+p+" "+rn+" (.leaf "+target+") (lateOneGuard "+(p+1)+")");
  ck("step."+step+".part_uses",ps.every(x=>own.get(step).body.includes(x.name+"_ok"))&&!own.get(step).body.includes("decide"));
 }
 ck("seed_rows.definitional_identity",eq(input.roots.map(r=>r.prefix),readList("rows36"))&&own.get("seed_rows").body.trim()==="by\n  rfl");
 ck("live_rows.exact",eq(readList("liveRows36"),sorted(lineage.live_root_ids.map(id=>input.roots[id].prefix))));
 ck("live_ids.exact",eq(readList("liveRootIds"),lineage.live_root_ids)&&eq(readList("liveOriginal55Ids"),lineage.live_root_ids.map(id=>input.roots[id].original_query_index))&&eq(readList("liveOriginalNodeIds"),lineage.live_root_ids.map(id=>input.roots[id].original_node_id))&&eq(readList("livePhase27ContextIds"),lineage.live_root_ids.map(id=>input.roots[id].original_context_ids)));
 ck("dead_ids.exact",eq(readList("deadRootIds"),lineage.dead_root_ids));
 ck("partition_semantics",readList("rows36").every(q=>readList("deadRows36").some(x=>eq(x,q))||readList("liveRows36").some(x=>eq(x,q)))&&readList("deadRows36").every(q=>!readList("liveRows36").some(x=>eq(x,q))));
 ck("dead_endpoint.empty",eq(readList("deadRows45"),[])&&own.get("dead_empty45").body.trim()==="by\n  rfl");
 const actual=sources.find(s=>s.module.endsWith("Actual")).text,dead=own.get("caps_dead_entry36_excluded").full;
 const depths=[10,9,9,9,9,8,8,8,8,7];
 for(let p=36;p<=44;p++){
  ck("actual.dead."+p+".same_transport",dead.includes("exact caps_forest_forward_mem width rows hc b hb\n      "+p+" (by decide) "+depths[p-36]+" (by decide) (by omega)")&&dead.includes("at"+p+" hg"+(p+1)+" (dead_steps "+p+" (by decide) (by decide))"));
  ck("actual.dead."+p+".same_target_guard",dead.includes("lateOneGuard "+(p+1)+" ((rows.getD (b+"+(p+1)+") []).take "+depths[p+1-36]+")=true")&&dead.includes("rw [← oneGuard_late_eq "+(p+1)+" (by decide) (by decide)]"));
 }
 ck("actual.dead.empty_endpoint",dead.includes("simpa only [dead_empty45,List.not_mem_nil] using at45"));
 for(const name of["caps_dead_entry36_excluded","caps_entry36_live","caps_entry36_endpoint45","caps_residual24_live36","caps_residual24_endpoint45","caps_residual24_live36_and_endpoint45"]){
  const d=own.get(name);ck("actual."+name+".physical_premises",d.type.includes("(hc : capsB width rows=true)")&&d.type.includes("(hb : b=0 ∨ b=80 ∨ b=160)")&&d.type.includes("(hw15 : 15≤width)")&&d.type.includes("(h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])")&&d.type.includes("(h36 : (rows.getD (b+36) []).getD 4 0=13)"));
 }
 for(const name of["caps_residual24_live36","caps_residual24_endpoint45","caps_residual24_live36_and_endpoint45"]){
  const d=own.get(name);ck("actual."+name+".packed_context",d.type.includes("(code : Fin 8)")&&d.type.includes("highCarry (b+22) (rows.getD (b+22) []) 12+")&&d.type.includes("2*highCarry (b+23) (rows.getD (b+23) []) 12+")&&d.type.includes("4*highCarry (b+24) (rows.getD (b+24) []) 12)")&&d.type.includes("(hremaining : code.val/2=1)")&&d.type.includes("Terminal22Selected16FreshPhase23Code1Residual.residual24Rows"));
 }
 ck("conditional_certificate_reuse",own.get("caps_entry36_endpoint45").body.includes("caps_certificate_endpoint savedCertificate")&&own.get("caps_residual24_endpoint45").body.includes("caps_residual24_certificate_endpoint savedCertificate"));
 ck("no_false_global_exclusion",own.get("caps_residual24_live36_and_endpoint45").type.includes("∈liveRows36 ∧")&&own.get("caps_residual24_live36_and_endpoint45").type.includes("∈rows45")&&!own.get("caps_residual24_live36_and_endpoint45").type.includes(": False"));
 return{checks,bindings,counts:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,new_sources:sources.length,own_declarations:api.own.length,called_declarations:api.called.length,partitions:lineage.parts.length,represented_both_bit_implications:lineage.parts.reduce((n,p)=>n+2*p.rows.length,0),prints:sources.reduce((n,s)=>n+s.prints.length,0)},status:checks.every(x=>x.pass)?"AUTHOR_SOURCE_LITERAL_API_CHECKS_PASS_NATIVE_PENDING":"BLOCKED",predicate_replays:0,native_invocations:0};
}
