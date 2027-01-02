function reviewObservationCache(A,H,extract){
 const rows=[],failures=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(topic,name,ok)=>{rows.push({topic,name,pass:!!ok});if(!ok)failures.push({topic,name});};
 const orig=A.complete_originals, old=orig.failed_Part03.text, cur=A.current[3].source_text;
 for(const [n,x] of Object.entries(orig))ck("original_identities",n,eq(H.ident(x.text),x.identity));
 for(const [n,x] of Object.entries({generator:A.generator,numeric:A.numeric_diagnostic_generator,delta:A.exact_delta,author:A.author_checks}))ck("metadata_identities",n,eq(H.ident(x.text),x.identity));
 for(const x of A.Std_owners)ck("standard_owners",x.path,eq(H.ident(x.text),x.identity));
 for(const c of A.Std_captures){const o=A.Std_owners.find(x=>x.path===c.path);ck("standard_contracts",c.name,!!o&&eq(o.identity,c.owner_identity)&&o.text.slice(c.start,c.start+c.text.length)===c.text);}
 const modules=A.current.map(x=>x.module);
 for(let i=0;i<4;i++){
  const x=A.current[i],parent=i?modules[i-1]:"P196.VerticalStack.PrebadgeFixedObservationPart02";
  ck("selected_sources",x.module+":identity",eq(H.ident(x.source_text),x.source));
  ck("selected_sources",x.module+":driver",eq(H.ident(x.driver_text),x.driver));
  ck("selected_sources",x.module+":direct_import",eq(x.source_text.match(/^import .+$/gm),["import "+parent]));
  ck("selected_sources",x.module+":safe_terms",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(x.source_text.replace(/#print axioms \S+/g,"")));
  ck("selected_sources",x.module+":caps",x.source_text.includes("set_option maxHeartbeats 8000000")&&x.source_text.includes("set_option maxRecDepth 20000"));
  ck("typed_drivers",x.module+":count",(x.driver_text.match(/^example /gm)||[]).length===x.full_type_count&&x.full_type_bindings.length===x.full_type_count);
  ck("typed_drivers",x.module+":audit_count",(x.driver_text.match(/^#print axioms /gm)||[]).length===x.audits.length);
  for(const b of x.full_type_bindings){
   const name=b.name||b.qualified_name,cmd=b.command||("example : "+b.type+" :=\n  @"+name);
   ck("typed_bindings",name,x.driver_text.includes(cmd));
  }
 }
 ck("typed_drivers","total496",A.current.reduce((n,x)=>n+x.full_type_count,0)===496);
 ck("typed_drivers","exact4audits",A.current.flatMap(x=>x.audits).length===4);
 const D=eval("("+A.numeric_diagnostic_generator.text+")")(old,orig.FixedGeometry.text,orig.accepted_Part01.text);
 ck("diagnostic","exact_saved_identity",eq(H.ident(JSON.stringify(D)+"\n"),A.diagnostic));
 ck("diagnostic","2248_inputs_65_cutstates",D.pending_inputs===2248&&D.layer_sets[5].length===65&&D.unknown.length===0);
 const B=eval("("+A.generator.text+")")(D,old);
 for(let i=0;i<4;i++)ck("regeneration",modules[i],B.modules[i].source===A.current[i].source_text);
 const delta=JSON.parse(A.exact_delta.text);
 ck("inverse","39_spans",delta.spans.length===39&&eq(delta.spans,B.exact_repaired_source_spans));
 let back=cur;
 for(let i=delta.spans.length-1;i>=0;i--){const s=delta.spans[i];ck("inverse","unique"+i,back.split(s.after).length===2);back=back.replace(s.after,s.before);}
 ck("inverse","whole_old_source",back===old);
 for(let i=36;i<72;i++)ck("preservation","inputChunk_2_"+i,extract(old,"inputChunk_2_"+i)===extract(cur,"inputChunk_2_"+i));
 for(const n of ["input_split_2","prefix_coverage_2"])ck("preservation",n,extract(old,n)===extract(cur,n));
 const parseViews=line=>{
  const re=/\(\.full \[([^\]]*)\] (none|\(some ([0-9]+)\))\)|\(\.truncated \[([^\]]*)\]\)/g,out=[];let m;
  while((m=re.exec(line))!==null){const xs=(m[4]===undefined?m[1]:m[4]).trim();out.push({v:{kind:m[4]===undefined?"full":"truncated",xs:xs?xs.split(",").map(Number):[],...(m[4]===undefined?{c:m[2]==="none"?null:Number(m[3])}:{})},end:re.lastIndex});}
  return out;
 };
 const key=v=>JSON.stringify(v);
 function portStep(s,p){
  const k=p-4,g=p<4?0:1,lo=p<4?Math.floor(p/2):Math.floor(k/20),hi=p<4?p%2:Math.floor(k/10)%2,delay=p<4?0:k%10;
  if(s<11){const center=s===0?null:2*(s-1);if((center===null?lo:Math.floor((center+lo)/10))!==hi)return[];
   if(g===1)return[[center===null?1+delay:11+(center+lo)%10+delay,null]];
   return[[center===null?0:1+(center+lo)%10,null]];
  }
  const q=s-11,out=[];
  for(let b=0;b<2;b++)if(Math.floor((q+b)/10)===hi){const v=Math.floor((q+lo)/10),y=(q+lo)%10+(g===1?delay:(q+b)%10),e=g===1?4+20*v+10*b+(q+b)%10:2*v+b;out.push([11+y,e]);}
  return out;
 }
 function pair(p,xs){if(xs.length===0)return[[p,[]]];const out=[];for(const [s,o] of portStep(11+xs[0],p))if(o!==null)for(const [t,ys] of pair(o,xs.slice(1)))out.push([t,[s-11,...ys]]);return out;}
 function next(p,v){
  if(v.kind==="truncated")return pair(p,v.xs).map(x=>({kind:"truncated",xs:x[1]}));
  const out=[];
  for(const [r,zs] of pair(p,v.xs))for(const [t,o] of portStep(v.c===null?0:1+Math.floor(v.c/2),r))if(o===null){
   const ys=t>=11?[...zs,t-11]:zs,center=t===0||t>=11?null:2*(t-1);
   out.push(ys.length<=2?{kind:"full",xs:ys,c:center}:{kind:"truncated",xs:ys.slice(0,2)});
  }
  return out;
 }
 function advance(p,vs){const raw=vs.flatMap(v=>next(p,v)),last=new Map();raw.forEach((v,i)=>last.set(key(v),i));return raw.filter((v,i)=>last.get(key(v))===i);}
 const states=new Map(),tailEnd=new Map();
 for(const x of A.current.slice(0,3)){
  for(const m of x.source_text.matchAll(/^def (s(\d+)_(\d+)) : List CausalView := ([^\n]*)$/gm))states.set(m[1],parseViews(m[4]).map(x=>x.v));
  for(const m of x.source_text.matchAll(/^theorem (s\d+_\d+)_tail : runViews 2 \(commonPrefix.drop (\d+)\) (s\d+_\d+) = (s18_\d+) := by$/gm)){
   ck("node_types",m[1]+":same_source",m[1]===m[3]&&m[1].startsWith("s"+m[2]+"_"));tailEnd.set(m[1],m[4]);
  }
 }
 ck("nodes","243_literal_nodes",states.size===243&&tailEnd.size===243);
 let edgeCount=0;
 for(const x of A.current.slice(0,3))for(const m of x.source_text.matchAll(/  have hs : runViews 2 \[(\d+)\] (s(\d+)_\d+) = (s(\d+)_\d+) := by decide/g)){
  const p=Number(m[1]),from=m[2],to=m[4],layer=Number(m[3]);edgeCount++;
  ck("one_port",from+":literal_equality",states.has(from)&&states.has(to)&&eq(advance(p,states.get(from)),states.get(to)));
  ck("one_port",from+":correct_port_layer",D.prefix[layer]===p&&Number(m[5])===layer+1);
  ck("one_port",from+":same_final_tail",tailEnd.get(from)===tailEnd.get(to)&&x.source_text.includes("exact "+to+"_tail"));
 }
 ck("one_port","240_closed_checks",edgeCount===240);
 const sameViews=(a,b)=>a.every(x=>b.some(y=>key(x)===key(y)))&&b.every(x=>a.some(y=>key(x)===key(y)));
 for(let i=0;i<3;i++)ck("terminal","s18_"+i,D.groups.some(g=>sameViews(states.get("s18_"+i),g)));
 const start=A.current[2].source_text,cache=extract(start,"cacheAt"),cov=extract(start,"cacheAt_covered");
 for(let i=0;i<65;i++){
  ck("cacheAt","case"+i,cache.includes("  | "+i+" => s5_"+i+"\n")||cache.endsWith("  | "+i+" => s5_"+i));
  ck("cacheAt","covered"+i,cov.includes("rw [s5_"+i+"_tail]\n    exact "+tailEnd.get("s5_"+i)+"_covered"));
 }
 ck("cacheAt","fallback_empty",cache.endsWith("  | _ => []"));
 const fallback=cov.slice(cov.lastIndexOf("  | Nat.succ"));
 ck("cacheAt","fallback65_successors",(fallback.match(/Nat.succ/g)||[]).length===65&&fallback.includes("commonPrefix.drop 5) []"));
 ck("cacheAt","empty_is_covered",D.groups.some(g=>g.length===0));
 ck("composition","same_head_cache",extract(start,"prefixCovered_of_headMatch").includes("runViews 2 (commonPrefix.take 5) [r.1] = cacheAt r.2"));
 ck("composition","take_drop_then_append",extract(start,"prefixCovered_of_headMatch").includes("((commonPrefix.take 5) ++ (commonPrefix.drop 5)) [r.1]")&&extract(start,"prefixCovered_of_headMatch").includes("rw [runViews_append, hh]"));
 ck("composition","rows_map_same_fst",extract(start,"rows_cover").includes("obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv")&&extract(start,"rows_cover").includes("prefixCovered_of_headMatch r ((List.all_eq_true.mp h) r hr)"));
 let rowCount=0;
 for(let chunk=36;chunk<72;chunk++){
  const txt=extract(cur,"inputRows_2_"+chunk),oldViews=parseViews(extract(old,"inputChunk_2_"+chunk)).map(x=>x.v),rs=parseViews(txt);
  ck("input_projection","chunk"+chunk,eq(rs.map(x=>x.v),oldViews));
  for(let j=0;j<rs.length;j++){
   const r=rs[j],m=/^,(\d+)\)/.exec(txt.slice(r.end)),idx=m?Number(m[1]):-1;let now=[r.v];
   for(const p of D.prefix.slice(0,5))now=advance(p,now);
   ck("five_port_rows",chunk+"/"+j,idx>=0&&idx<65&&eq(now,states.get("s5_"+idx)));rowCount++;
  }
 }
 ck("input_projection","2248_same_rows",rowCount===2248);
 const R=JSON.parse(orig.original_failed_receipt.text),O=JSON.parse(orig.original_root_outcome.text);
 ck("qualification","old_once_OOM",R.invocations===1&&R.source.git_blob===orig.failed_Part03.identity.git_blob&&R.stages.compile.exit_code===1&&R.stages.compile.wall_timeout===false&&R.stages.compile.stderr.includes("out of memory"));
 ck("qualification","no_old_object",!R.object&&!R.stages.official_checker);
 for(let i=0;i<2;i++){const q=O.accepted[i];ck("qualification","accepted_parent"+i,q.source.git_blob===orig["accepted_Part0"+(i+1)].identity.git_blob&&q.receipt.git_blob===A.parent_qualification.accepted_parts_01_02[i]);}
 return{schema:"B581_OBSERVATION_CACHE_REPAIR_PEER_CHECKS_V1",status:failures.length?"FAIL":"SOURCE_REVIEW_PASS_NATIVE_PENDING",comparisons:rows.length,topics:[...new Set(rows.map(x=>x.topic))],rows,failures,counts:{nodes:states.size,one_port_checks:edgeCount,input_rows:rowCount,typed_bindings:496,aggregate_audits:4},qualification:"Only the supplied finite data and ordinary Lean proof composition are reviewed. No native run, accepted replay, new search, or all-time safety claim."};
}
