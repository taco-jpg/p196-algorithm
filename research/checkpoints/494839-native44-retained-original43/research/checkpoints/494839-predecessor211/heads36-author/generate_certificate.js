function renderTwelveHeadCertificate(rawText,H) {
 "use strict";
 const started=Date.now(),expected={git_blob:"41cea5fdc9baed2166ab2be9e86d0e75a9e7ddcb",bytes:961457,sha256:"4b5f0c06d6615fd2baae72108d4f4e83cc9539bb11e3022cceaee5da1693e8ba"};
 function require(ok,label){if(!ok)throw Error(label);}
 const observed=H.pin(rawText);require(JSON.stringify(observed)===JSON.stringify(expected),"exact retained result");
 const R=JSON.parse(rawText);
 require(R.schema==="p196-twelve-heads25-through36-result-v1"&&R.status==="COMPLETE","complete fixed result");
 require(R.nodes.length===1030&&R.edges.length===1484&&R.root_ids.length===12,"fixed saved counts");
 require(R.counts.terminals===288&&R.counts.live_roots===12&&R.counts.dead_roots===0,"fixed outcome qualification");
 const stem="Terminal22Selected16Forced24HeadsThrough36",ns="W20ScalarT240."+stem,prefix="P196.W20ScalarT240.";
 const rowsByPhase={},recordsByPhase={},files=[],bindings=[],checks=[];
 function check(id,pass,evidence){checks.push({id,pass:!!pass,evidence});require(pass,id);}
 function cmp(a,b){for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;}
 const row=q=>"["+q.join(",")+"]";
 const rowList=qs=>"["+qs.map(row).join(",")+"]";
 function tree(qs){if(qs.length===0)return ".empty";const m=Math.floor(qs.length/2);return "(.node "+tree(qs.slice(0,m))+" "+row(qs[m])+" "+tree(qs.slice(m+1))+")";}
 function header(imports){return imports.map(x=>"import "+prefix+x).join("\n")+"\n\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixTreeMembership PrefixTreeForest Terminal22Preimage171Earlier\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n";}
 function file(suffix,imports,body){const module=stem+suffix,text=header(imports)+body+"\nend "+ns+"\n";require(H.utf8(text).length<=262144,"individual source bound");files.push({path:"source/P196/W20ScalarT240/"+module+".lean.txt",module:prefix+module,text,pin:H.pin(text),imports:imports.map(x=>prefix+x),prints:[...text.matchAll(/^#print axioms (\S+)/gm)].map(m=>ns+"."+m[1]),status:"NOT_INVOKED"});}
 const edgesBySource=new Map();
 for(const e of R.edges){if(!edgesBySource.has(e.source_id))edgesBySource.set(e.source_id,[]);edgesBySource.get(e.source_id).push(e);}
 const seenIds=new Set(),seenKeys=new Set();
 for(const layer of R.layers){
  const s=layer.phase;check("phase_range:"+s,s>=25&&s<=36,{phase:s});
  const records=layer.node_ids.map(id=>R.nodes[id]);
  for(const n of records){
   check("node_identity:"+n.id,n.id>=0&&R.nodes[n.id]===n&&n.phase===s&&!seenIds.has(n.id),{id:n.id,phase:s});seenIds.add(n.id);
   const k=s+"|"+n.prefix.join(",");check("node_unique:"+n.id,!seenKeys.has(k),{key:k});seenKeys.add(k);
   check("node_domain:"+n.id,n.prefix.length===R.scope.widths[s-25]&&n.prefix.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18),{depth:n.prefix.length});
   if(s<36){const es=(edgesBySource.get(n.id)||[]).slice().sort((a,b)=>a.inward-b.inward);check("both_saved_bits:"+n.id,es.length===2&&es[0].inward===0&&es[1].inward===1,{edge_ids:es.map(e=>e.id)});}
  }
  records.sort((a,b)=>cmp(a.prefix,b.prefix));
  recordsByPhase[s]=records;rowsByPhase[s]=records.map(n=>n.prefix.slice());
 }
 check("all_nodes_partitioned",seenIds.size===1030,{seen:seenIds.size});
 for(const e of R.edges){
  const a=R.nodes[e.source_id],b=R.nodes[e.target_id];
  check("saved_edge_identity:"+e.id,R.edges[e.id]===e&&a&&e.phase===a.phase&&(e.inward===0||e.inward===1),{id:e.id});
  check("saved_edge_join:"+e.id,e.accepted===true&&e.partial_edge.value===true&&e.target_guard.value===true&&b&&b.phase===a.phase+1&&JSON.stringify(b.prefix)===JSON.stringify(e.destination),{source_id:a.id,target_id:e.target_id});
  check("saved_context_propagation:"+e.id,JSON.stringify(e.source_context_ids)===JSON.stringify(a.context_ids)&&a.context_ids.every(r=>b.context_ids.includes(r)),{source_id:a.id,target_id:e.target_id});
 }
 let data="/- Literal-only rendering of retained result "+expected.git_blob+".\nNo physical, guard, classifier, search or native evaluation occurs in this renderer. -/\n\n";
 for(let s=25;s<=36;s++){
  data+="def tree"+s+" : PrefixTree :=\n  "+tree(rowsByPhase[s])+"\n\n";
  data+="def forest"+s+" : Forest := .leaf tree"+s+"\n\n";
  data+="abbrev at"+s+" : List (List Nat) := forestMembers forest"+s+"\n\n";
  bindings.push({phase:s,tree:"tree"+s,forest:"forest"+s,at:"at"+s,count:rowsByPhase[s].length,rows:recordsByPhase[s].map((n,position)=>({position,node_id:n.id,prefix:n.prefix,context_ids:n.context_ids,edge_ids:(edgesBySource.get(n.id)||[]).map(e=>e.id)}))});
 }
 file("Data",[stem+"Defs"],data);
 const partBindings=[];
 function joinExpr(names){return names.length===1?names[0]:"("+names[0]+" ++ "+joinExpr(names.slice(1))+")";}
 function joinProof(s,names,proofs){return names.length===1?proofs[0]:"(append_sources "+s+" "+names[0]+" "+joinExpr(names.slice(1))+" forest"+(s+1)+" (oneGuard "+(s+1)+") "+proofs[0]+" "+joinProof(s,names.slice(1),proofs.slice(1))+")";}
 for(let s=25;s<=35;s++){
  const qs=rowsByPhase[s],names=[],proofs=[];let body="";
  for(let offset=0,part=0;offset<qs.length;offset+=32,part++){
   const label=String(part).padStart(3,"0"),name="partRows"+s+"_"+label,proof="partStep"+s+"_"+label,chunk=qs.slice(offset,offset+32);
   names.push(name);proofs.push(proof);
   body+="def "+name+" : List (List Nat) := "+rowList(chunk)+"\n\n";
   body+="theorem "+proof+" :\n    forestStepClaim "+s+" "+name+" forest"+(s+1)+" (oneGuard "+(s+1)+") := by\n  unfold forestStepClaim\n  decide +kernel\n\n";
   partBindings.push({phase:s,part,rows_name:name,theorem:proof,row_count:chunk.length,sorted_offset:offset,node_ids:recordsByPhase[s].slice(offset,offset+32).map(n=>n.id),edge_ids:recordsByPhase[s].slice(offset,offset+32).flatMap(n=>(edgesBySource.get(n.id)||[]).map(e=>e.id))});
  }
  body+="theorem step"+s+" : forestStepClaim "+s+" at"+s+" forest"+(s+1)+" (oneGuard "+(s+1)+") := by\n";
  if(names.length===0)body+="  unfold forestStepClaim\n  decide +kernel\n\n";
  else body+="  change forestStepClaim "+s+" "+joinExpr(names)+" forest"+(s+1)+" (oneGuard "+(s+1)+")\n  exact "+joinProof(s,names,proofs)+"\n\n";
  body+=proofs.concat(["step"+s]).map(x=>"#print axioms "+x).join("\n")+"\n";
  file("Step"+s,[stem+"Data"],body);
 }
 let finite="def finiteForest (s : Nat) : Forest :=\n  match s with\n";
 for(let s=25;s<=36;s++)finite+="  | "+s+" => forest"+s+"\n";
 finite+="  | _ => .leaf .empty\n\n";
 finite+="theorem seed_contains25 :\n    seedRows.all (fun q => forestContains q forest25)=true := by decide +kernel\n\n";
 finite+="theorem seed_cover25 (q : List Nat) (hq : q∈seedRows) : q∈at25 := by\n  exact forest_contains_mem q forest25 (List.all_eq_true.mp seed_contains25 q hq)\n\n";
 finite+="def certificate : Certificate where\n  forest := finiteForest\n  seed_cover := by\n    intro q hq\n    exact seed_cover25 q hq\n  steps := by\n    intro s hlo hhi\n    have phases : "+Array.from({length:11},(_,i)=>"s="+(25+i)).join(" ∨ ")+" := by omega\n    rcases phases with "+Array(11).fill("rfl").join(" | ")+"\n";
 for(let s=25;s<=35;s++)finite+="    · exact step"+s+"\n";
 finite+="\ntheorem terminal_count : at36.length=288 := by decide +kernel\n\n";
 finite+=["seed_contains25","seed_cover25","certificate","terminal_count"].map(x=>"#print axioms "+x).join("\n")+"\n";
 file("Finite",Array.from({length:11},(_,i)=>stem+"Step"+(25+i)),finite);
 const actual="/-- The SAME actual rows reach one of all288 retained phase36 prefixes.\nAll twelve roots survive in the saved relaxed graph; no actual existence or exclusion is claimed. -/\n"+
 "theorem caps_endpoint36\n"+
 "    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n"+
 "    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)\n"+
 "    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])\n"+
 "    (h36 : (rows.getD (b+36) []).getD 4 0=13)\n"+
 "    (hentry : (rows.getD (b+25) []).take 12∈seedRows) :\n"+
 "    (rows.getD (b+36) []).take 10∈at36 := by\n"+
 "  exact caps_certificate_endpoint certificate width rows hc b hb hw15 h27 h36 hentry\n\n"+
 "#print axioms caps_endpoint36\n";
 file("Actual",[stem+"Finite",stem+"Consumer"],actual);
 check("fixed_part_count",partBindings.length===29,{parts:partBindings.length});
 check("fixed_module_count",files.length===14,{modules:files.length});
 check("source_total_bound",files.reduce((n,f)=>n+f.pin.bytes,0)<=1048576,{source_bytes:files.reduce((n,f)=>n+f.pin.bytes,0)});
 check("render_wall_bound",Date.now()-started<=15000,{elapsed_ms:Date.now()-started});
 return {schema:"p196-twelve-head-through36-literal-certificate-author-v1",status:"SOURCE_GENERATED_NATIVE_NOT_INVOKED",input:expected,files,bindings,part_bindings:partBindings,checks,counts:{modules:files.length,parts:partBindings.length,rows:1030,bit_obligations:1484,roots:12,terminals:288,prints:files.reduce((n,f)=>n+f.prints.length,0)},elapsed_ms:Date.now()-started,qualifications:{source_only:true,new_query_calls:0,old_query_replays:0,physical_guard_evaluations:0,finite_proof_evaluations:0,native_calls:0,actual_realization_claimed:false,root_exclusion_claimed:false}};
}
