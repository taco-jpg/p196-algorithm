function checkRemaining87Sources(out,api,index,generatorApi,docs,renderer,H) {
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinEq=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 function check(id,pass,evidence={}){checks.push({id,pass:!!pass,evidence});}
 function bytesEq(a,b){return a.length===b.length&&a.every((x,i)=>x===b[i]);}
 function cmp(a,b){for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;}
 function parseTree(body){
  const ts=[];let pos=0;
  while(pos<body.length){const w=/^\s+/.exec(body.slice(pos));if(w){pos+=w[0].length;continue;}const m=/^(?:\.node|\.empty|\(|\)|\[[0-9,\s]*\])/.exec(body.slice(pos));if(!m)throw Error("nonliteral tree");ts.push(m[0]);pos+=m[0].length;}
  let i=0;function node(){const t=ts[i++];if(t===".empty")return [];if(t==="("){const r=node();if(ts[i++]!==")")throw Error("close");return r;}if(t!==".node")throw Error("node");const l=node(),q=JSON.parse(ts[i++]),r=node();return l.concat([q],r);}
  const rows=node();if(i!==ts.length)throw Error("trailing tree");return rows;
 }
 const ns="W20ScalarT240.Terminal22Selected16Forced24HeadsRemainingThrough53",own=new Map(api.own.map(r=>[r.name,r]));
 check("counts",api.own.length===176&&api.called.length===70&&out.files.length===11&&out.part_bindings.length===66);
 check("source_map_unique",new Set(api.source_map.map(r=>r.path)).size===32&&new Set(api.source_map.map(r=>r.module)).size===32);
 for(const m of api.source_map){const d=docs[m.path];if(!d)throw Error("missing "+m.path);const observed=H.pin(d.text);check("source:"+m.path,pinEq(observed,m)&&pinEq(observed,d.pin),{expected:m,observed});}
 for(const [kind,rs] of [["own",api.own],["called",api.called]])for(const r of rs){
  const d=docs[r.source_file],span=r.span??{start_byte:r.start_byte,end_byte:r.end_byte},bs=H.utf8(d.text);
  check(kind+":source:"+r.qualified_name,pinEq(r.source,d.pin));
  check(kind+":split:"+r.qualified_name,r.type+r.separator+r.body===r.full);
  check(kind+":span:"+r.qualified_name,span.start_byte>=0&&span.end_byte<=bs.length&&bytesEq(bs.slice(span.start_byte,span.end_byte),H.utf8(r.full)),{span});
  for(const f of ["full","type","body"])check(kind+":"+f+"_pin:"+r.qualified_name,pinEq(H.pin(r[f]),r[f+"_pin"]));
  if(kind==="own")check("own:namespace:"+r.name,r.qualified_name===ns+"."+r.name&&r.module===index.files.find(f=>f.path===r.source_file)?.module);
 }
 const allPrints=[];
 for(const f of out.files){
  const idx=index.files.find(x=>x.path===f.path),imports=[...f.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),prints=[...f.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
  check("file:metadata:"+f.module,pinEq(H.pin(f.text),f.pin)&&idx&&pinEq(idx,f.pin)&&eq(imports,f.imports)&&eq(idx.imports,imports)&&eq(prints.map(x=>ns+"."+x),f.prints)&&eq(idx.prints,prints.map(x=>ns+"."+x)));
  check("file:scope:"+f.module,f.text.includes("namespace "+ns+"\n")&&f.text.endsWith("end "+ns+"\n")&&!/\b(?:sorry|admit|native_decide)\b/.test(f.text)&&!/^axiom\b/m.test(f.text)&&f.status==="NOT_INVOKED");
  check("file:options:"+f.module,f.text.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n"));
  check("file:no_unavailable_namespace:"+f.module,!/open[^\n]*JointChargeSupport/.test(f.text));
  const projection=r=>({name:r.name,qualified_name:r.qualified_name,kind:r.kind,span:r.span,full_pin:r.full_pin,type:r.type,type_pin:r.type_pin,body_pin:r.body_pin});
  check("file:declarations:"+f.module,eq(idx.declarations.map(projection),api.own.filter(r=>r.source_file===f.path).map(projection)));
  check("file:prints:"+f.module,prints.every(x=>own.has(x)));allPrints.push(...prints);
 }
 check("print_total",allPrints.length===81&&new Set(allPrints).size===81,{prints:allPrints});
 const byPhase={};
 for(const layer of out.bindings){
  const s=layer.phase,rows=parseTree(own.get("tree"+s).body);byPhase[s]=rows;
  check("tree:literal:"+s,eq(rows,layer.rows.map(r=>r.prefix)),{count:rows.length,pin:H.pin(JSON.stringify(rows))});
  check("tree:ordered_depth:"+s,rows.every((q,i)=>q.length===rows[0].length&&q.every(x=>Number.isInteger(x)&&x>=0&&x<=18)&&(i===0||cmp(rows[i-1],q)<0)),{depth:rows[0].length});
  check("forest:leaf:"+s,own.get("forest"+s).body.trim()===".leaf tree"+s);
  check("forest:members:"+s,own.get("at"+s).body.trim()==="forestMembers forest"+s);
 }
 check("entry_exact",eq(JSON.parse(own.get("entryRows45").body),out.bindings[0].rows.map(r=>r.prefix))&&byPhase[45].length===87);
 check("terminal_full",byPhase[53].length===214&&eq(byPhase[53],out.bindings[8].rows.map(r=>r.prefix)),{provider_filtering:false});
 for(let s=45;s<=52;s++){
  const parts=out.part_bindings.filter(p=>p.phase===s),flat=[],names=[],proofs=[];
  for(const p of parts){
   const r=own.get(p.rows_name),t=own.get(p.theorem),rows=JSON.parse(r.body),expected=out.bindings.find(x=>x.phase===s).rows.slice(p.sorted_offset,p.sorted_offset+p.row_count);
   flat.push(...rows);names.push(p.rows_name);proofs.push(p.theorem);
   check("part:rows:"+p.rows_name,rows.length===p.row_count&&rows.length>0&&rows.length<=32&&eq(rows,expected.map(x=>x.prefix))&&eq(p.node_ids,expected.map(x=>x.node_id))&&eq(p.edge_ids,expected.flatMap(x=>x.edge_ids)),{count:rows.length,offset:p.sorted_offset,pin:H.pin(JSON.stringify(rows))});
   check("part:premises:"+p.theorem,t.type==="theorem "+p.theorem+" :\n    forestStepClaim "+s+" "+p.rows_name+" forest"+(s+1)+" (guard "+(s+1)+") "&&t.body===" by\n  unfold forestStepClaim\n  decide +kernel");
  }
  check("parts:layer:"+s,eq(flat,byPhase[s]));
  const append=xs=>xs.length===1?xs[0]:"("+xs[0]+" ++ "+append(xs.slice(1))+")";
  const proof=(xs,ps)=>xs.length===1?ps[0]:"(append_sources "+s+" "+xs[0]+" "+append(xs.slice(1))+" forest"+(s+1)+" (guard "+(s+1)+") "+ps[0]+" "+proof(xs.slice(1),ps.slice(1))+")";
  const expected="theorem step"+s+" : forestStepClaim "+s+" at"+s+" forest"+(s+1)+" (guard "+(s+1)+") := by\n  change forestStepClaim "+s+" "+append(names)+" forest"+(s+1)+" (guard "+(s+1)+")\n  exact "+proof(names,proofs);
  check("step:explicit_append:"+s,own.get("step"+s).full===expected,{parts:parts.length});
 }
 const claim=api.called.find(r=>r.qualified_name==="W20ScalarT240.PrefixTreeForest.forestStepClaim");
 check("claim:full_premises",!!claim&&claim.full.includes("∀ c : Fin 2")&&claim.full.includes("partialEdgeB s q")&&claim.full.includes("guard ((partialRaw s q c.val).drop (advance s)) = true →")&&claim.full.includes("forestContains ((partialRaw s q c.val).drop (advance s)) dst = true"));
 const cert=own.get("certificate"),end=own.get("caps_endpoint53"),supplier=api.called.find(r=>r.name==="caps_certificate_endpoint");
 check("actual:entry_identity",own.get("entry_eq_seedRows").full==="theorem entry_eq_seedRows : entryRows45=seedRows := by rfl");
 check("actual:certificate",cert.full.includes("forest := finiteForest")&&cert.full.includes("seed_cover := by\n    intro q hq\n    apply entry_cover45 q\n    simpa only [entry_eq_seedRows] using hq")&&cert.full.includes("steps := finite_steps"));
 check("actual:supplier",!!supplier&&end.body.trim()==="by\n  exact caps_certificate_endpoint certificate width rows hc b hb hw15 h27 h36 hentry");
 check("actual:same_row_premises",["(hc : capsB width rows=true)","(hb : b=0 ∨ b=80 ∨ b=160)","(hw15 : 15≤width)","(h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])","(h36 : (rows.getD (b+36) []).getD 4 0=13)","(hentry : (rows.getD (b+45) []).take 7∈seedRows)","(rows.getD (b+53) []).take 5∈at53"].every(x=>end.type.includes(x)));
 check("finite:range",own.get("finite_steps").type.includes("(hlo : 45≤s) (hhi : s≤52)")&&own.get("finite_steps").body.includes("s=45 ∨ s=46 ∨ s=47 ∨ s=48 ∨ s=49 ∨ s=50 ∨ s=51 ∨ s=52")&&own.get("terminal_count").full==="theorem terminal_count : at53.length=214 := by decide +kernel");
 for(const b of generatorApi.blocks)check("generator:block:"+b.name,pinEq(H.pin(b.full),b.full_pin)&&bytesEq(H.utf8(renderer).slice(b.span.start_byte,b.span.end_byte),H.utf8(b.full)),{span:b.span,full_pin:b.full_pin});
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-new87-finite-source-author-comparison-v1",status:failures.length?"FAILED":"PASS",counts:{checks:checks.length,failures:failures.length,own:api.own.length,called:api.called.length,files:out.files.length,parts:out.part_bindings.length,prints:allPrints.length},checks,failures,qualification:"Source/literal/API comparison only; no physical predicate, guard, cache evaluator, finite Lean proof, query, or native invocation."};
}
