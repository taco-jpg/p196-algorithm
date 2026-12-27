function auditQ24Sources(input,H) {
  const checks=[],sourceRecords=[],declarationRecords=[],treeRecords=[],partRecords=[],edgeRecords=[],transportRecords=[],graphRecords=[];
  const files=input.files,byPath=new Map(files.map(x=>[x.path,x]));
  const stable=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]))):x;
  const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
  function check(id,condition){checks.push({id,pass:!!condition});if(!condition)throw Object.assign(Error(id),{checks});}
  const json=path=>JSON.parse(byPath.get(path).text);
  const src=json("SOURCE_INDEX.json"),oldApi=json("COMPLETE_API.json"),api=input.currentApi;
  const parts=json("PARTITIONS.json"),trees=json("TREES.json"),selection=json("reference/SAVED_BRANCH.json"),parent=input.parent;
  const graph=json("IMPORTS_AND_QUALIFICATIONS.json"),cover=json("reference/COVER_GRAPH.json"),native=json("reference/NATIVE195_RESTORATION_HISTORY.json");
  const ns="W20ScalarT240.Terminal24Selected220CarryCodeCut";
  const oldPath="reference/LowCoreSupport.lean.txt",newPath="reference/Terminal20ThreeFiveFourteenLowCoreSupport.lean.txt";
  check("api.only_path_forward",eq({...oldApi,retained_accessor:{...oldApi.retained_accessor,source_file:newPath}},api));
  check("api.only_path_reverse",eq({...api,retained_accessor:{...api.retained_accessor,source_file:oldPath}},oldApi));
  check("source_count",src.sources.length===47);
  const ownByModule=new Map();
  for(const a of api.own){if(!ownByModule.has(a.module))ownByModule.set(a.module,[]);ownByModule.get(a.module).push(a);}
  const own=new Map(api.own.map(x=>[x.name,x]));
  check("own_declaration_count",api.own.length===164&&own.size===164);
  check("called_declaration_count",api.called.length===45);
  for(const file of files)check("file."+file.path,eq(H.pin(file.text),file.pin));
  let prints=0;
  for(const rec of src.sources){
    const f=byPath.get(rec.path);check("source.exists."+rec.module,!!f);
    check("source.pin."+rec.module,eq(f.pin,{git_blob:rec.git_blob,bytes:rec.bytes,sha256:rec.sha256}));
    const imports=[...f.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
    const commands=[...f.text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[0]);
    const headers=[...f.text.matchAll(/^(?:private )?(?:def|theorem|abbrev|structure|inductive) ([A-Za-z_][A-Za-z0-9_'!?]*)/gm)].map(m=>m[1]);
    check("source.imports."+rec.module,eq(imports,rec.imports));
    check("source.prints."+rec.module,eq(commands,rec.source_print_commands)&&eq(commands.map(s=>ns+"."+s.slice(14)),rec.axiom_commands));
    check("source.namespace."+rec.module,f.text.includes("namespace "+ns+"\n")&&f.text.endsWith("end "+ns+"\n"));
    check("source.declarations_complete."+rec.module,eq(headers,ownByModule.get(rec.module).map(a=>a.name)));
    check("source.status."+rec.module,rec.status==="NOT_INVOKED");
    check("source.no_unproved_escape."+rec.module,!/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom |skipKernelTC/m.test(f.text));
    check("source.options."+rec.module,f.text.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 100000"));
    check("source.carry_namespace."+rec.module,f.text.includes("JointChargeSupport"));
    prints+=commands.length;sourceRecords.push({module:rec.module,path:rec.path,pin:f.pin,imports,commands,declarations:headers,status:rec.status});
  }
  check("print_total",prints===80&&src.print_count===80);
  check("source_build_order",eq(src.build_order,src.sources.map(x=>x.module)));
  const position=new Map(src.build_order.map((m,i)=>[m,i]));
  for(const r of src.sources)for(const d of r.imports)if(position.has(d))check("order."+r.module+"."+d,position.get(d)<position.get(r.module));
  for(const a of [...api.own,...api.called]){
    const f=byPath.get(a.source_file);check("api.path."+a.qualified_name,!!f);
    check("api.source."+a.qualified_name,eq(a.source,f.pin));
    const at=f.text.indexOf(a.full),byteAt=at<0?-1:H.utf8(f.text.slice(0,at)).length;
    check("api.interval."+a.qualified_name,at>=0&&byteAt===a.start_byte&&byteAt+H.utf8(a.full).length===a.end_byte);
    check("api.complete_reconstruction."+a.qualified_name,a.type+a.separator+a.body===a.full);
    for(const p of ["full","type","body"])check("api."+p+"_pin."+a.qualified_name,eq(H.pin(a[p]),a[p+"_pin"]));
    declarationRecords.push({...a,verified_exact_source_interval:true});
  }
  const accessor=api.retained_accessor,af=byPath.get(accessor.source_file);
  check("accessor.actual_path",!!af&&eq(af.pin,accessor.source));
  check("accessor.complete_body",af.text.includes(accessor.full)&&eq(H.pin(accessor.full),accessor.full_pin));
  check("accessor.environment_check",accessor.full.includes("unless (← Lean.getEnv).contains name")&&accessor.full.includes("throwError"));
  check("norm.signature",api.called.find(a=>a.name==="norm").type==="def norm : List Nat → Nat → List Nat × Nat");
  function parseTree(body){
    const toks=[];const re=/\.node|\.empty|\(|\)|\[[0-9,\s]*\]/g;let last=0,m;
    while((m=re.exec(body))){if(body.slice(last,m.index).trim()!=="")throw Error("tree token gap");toks.push(m[0]);last=re.lastIndex;}
    if(body.slice(last).trim()!=="")throw Error("tree suffix");
    let at=0;
    function rec(){
      if(toks[at]===".empty"){at++;return{rows:[],node:null};}
      if(toks[at++]!=="("||toks[at++]!==".node")throw Error("tree node");
      const l=rec(),q=JSON.parse(toks[at++]),r=rec();if(toks[at++]!==")")throw Error("tree close");
      return{rows:[...l.rows,q,...r.rows],node:{left:l.node,value:q,right:r.node}};
    }
    const out=rec();if(at!==toks.length)throw Error("tree trailing tokens");return out;
  }
  const lexKey=q=>q.reduce((a,x)=>19n*a+BigInt(x),0n);
  const selectedByPhase=new Map(selection.levels.map(x=>[x.phase,x]));
  const originalByPhase=new Map(parent.source_stages.map(x=>[x.phase,x]));
  check("parent.full_pin",eq(input.parentPin,selection.parent));
  check("selection.phase_range",eq(selection.levels.map(x=>x.phase),Array.from({length:22},(_,i)=>i+24)));
  check("seed.original_index",selection.seed_saved_index===707&&selection.seed_phase===24&&eq(selection.seed,[14,3,18,1,4,7,12,15,7,18,3,0]));
  const parsedByPhase=new Map();
  for(const tr of trees.records){
    const s=tr.phase,d=own.get("pTree"+s),a=own.get("pAt"+s),parsed=parseTree(d.body);
    const sel=selectedByPhase.get(s),orig=originalByPhase.get(s);
    check("tree.type."+s,d.type===("def pTree"+s+" : PrefixTree "));
    check("tree.at."+s,a.full===("def pAt"+s+" : List (List Nat) := members pTree"+s+"\n"));
    check("tree.members."+s,eq(parsed.rows,tr.rows));
    check("tree.saved_order."+s,eq(tr.original_selected_order,sel.rows));
    check("tree.complete_literal_set."+s,eq([...parsed.rows].sort((a,b)=>lexKey(a)<lexKey(b)?-1:lexKey(a)>lexKey(b)?1:0),[...sel.rows].sort((a,b)=>lexKey(a)<lexKey(b)?-1:lexKey(a)>lexKey(b)?1:0)));
    check("tree.strict_keys."+s,parsed.rows.every((q,i)=>i===0||lexKey(parsed.rows[i-1])<lexKey(q)));
    check("tree.counts."+s,sel.rows.length===sel.source_indices.length&&new Set(sel.source_indices).size===sel.source_indices.length);
    for(let i=0;i<sel.rows.length;i++){
      check("row.origin."+s+"."+i,eq(sel.rows[i],orig.states[sel.source_indices[i]]));
      check("row.depth_bounds."+s+"."+i,sel.rows[i].length===tr.depth&&sel.rows[i].every(x=>Number.isInteger(x)&&x>=0&&x<=18));
    }
    parsedByPhase.set(s,parsed.rows);treeRecords.push({phase:s,depth:tr.depth,source:d.source,full_tree:d.full,full_at:a.full,rows:parsed.rows,selected_source_indices:sel.source_indices});
  }
  check("tree_count",trees.records.length===22);
  check("first_empty",selection.levels.every(l=>l.phase===45?l.rows.length===0:l.rows.length>0));
  let totalEdges=0,totalRows=0;
  for(let k=1;k<selection.levels.length;k++){
    const a=selection.levels[k-1],b=selection.levels[k],orig=originalByPhase.get(b.phase);
    const included=new Set(a.source_indices);
    const expected=orig.edges.map((e,i)=>({e,i})).filter(x=>included.has(x.e[0]));
    check("saved_edge.complete_selection."+b.phase,expected.length===b.incoming_edges.length);
    for(let j=0;j<expected.length;j++){
      const r=b.incoming_edges[j],x=expected[j],e=x.e;
      check("saved_edge.original."+b.phase+"."+j,r.saved_edge_index===x.i&&r.source===e[0]&&r.carry===e[1]&&r.target===e[2]);
      check("saved_edge.local_join."+b.phase+"."+j,a.source_indices[r.selected_source]===r.source&&b.source_indices[r.selected_target]===r.target);
      check("saved_edge.bit."+b.phase+"."+j,r.carry===0||r.carry===1);
      edgeRecords.push({phase:a.phase,original_edge_index:x.i,original:e,selected_source:r.selected_source,selected_target:r.selected_target,source_prefix:a.rows[r.selected_source],target_prefix:b.rows[r.selected_target]});
    }
    check("saved_edge.target_set."+b.phase,eq([...new Set(expected.map(x=>x.e[2]))].sort((a,b)=>a-b),[...b.source_indices].sort((a,b)=>a-b)));
    totalEdges+=expected.length;
  }
  function appendExpr(s,i,n){return i===n-1?"partRows"+s+"_"+i:"partRows"+s+"_"+i+" ++ ("+appendExpr(s,i+1,n)+")";}
  function appendProof(s,i,n){return i===n-1?"partStep"+s+"_"+i:"appendStep "+s+" partRows"+s+"_"+i+" ("+appendExpr(s,i+1,n)+") pTree"+(s+1)+" (targetGuard "+(s+1)+")\n    (partStep"+s+"_"+i+") ("+appendProof(s,i+1,n)+")";}
  for(let s=24;s<45;s++){
    const ps=parts.parts.filter(p=>p.phase===s).sort((a,b)=>a.part-b.part),rows=parsedByPhase.get(s),concat=[];
    check("part_count."+s,ps.length===Math.ceil(rows.length/32));
    for(let j=0;j<ps.length;j++){
      const p=ps[j],r=own.get("partRows"+s+"_"+j),d=own.get("partStep"+s+"_"+j),parsed=JSON.parse(r.body);
      check("part.exact_rows."+s+"."+j,eq(parsed,p.rows)&&eq(parsed,rows.slice(32*j,32*(j+1))));
      check("part.size."+s+"."+j,p.part===j&&p.count===parsed.length&&p.count>0&&p.count<=32);
      check("part.full_predicate."+s+"."+j,d.full==="theorem partStep"+s+"_"+j+" : treeStepClaim "+s+" partRows"+s+"_"+j+" pTree"+(s+1)+" (targetGuard "+(s+1)+") := by\n  unfold treeStepClaim\n  decide +kernel\n");
      check("part.source_block."+s+"."+j,byPath.get(r.source_file).text.includes(p.full_source_block)&&eq(H.pin(p.full_source_block),p.block_pin));
      concat.push(...parsed);partRecords.push({phase:s,part:j,rows:parsed,full_rows_declaration:r.full,full_closed_claim:d.full,full_source_block:p.full_source_block,bit_obligations:parsed.flatMap((q,i)=>[0,1].map(c=>({row:32*j+i,carry:c,predicate:"partialEdgeB -> targetGuard -> contains",kernel_status:"NOT_INVOKED"})))});
    }
    check("partition.full_rows."+s,eq(concat,rows));
    check("partition.full_type_body."+s,own.get("partition"+s).full==="theorem partition"+s+" : pAt"+s+"="+appendExpr(s,0,ps.length)+" := by\n  decide +kernel\n");
    check("assembly.full_type_body."+s,own.get("step"+s).full==="theorem step"+s+" : treeStepClaim "+s+" pAt"+s+" pTree"+(s+1)+" (targetGuard "+(s+1)+") := by\n  rewrite [partition"+s+"]\n  exact "+appendProof(s,0,ps.length)+"\n");
    totalRows+=rows.length;
  }
  check("finite.counts",parts.parts.length===27&&totalRows===340&&totalEdges===472&&2*totalRows===680);
  check("finite.empty45",own.get("empty45").full==="theorem empty45 : pAt45=[] := by\n  rfl\n");
  check("finite.seed_mem",own.get("seed24_mem").full==="theorem seed24_mem : seed24∈pAt24 := by\n  decide +kernel\n");
  check("finite.seed_literal",eq(JSON.parse(own.get("seed24").body),selection.seed));
  return{checks,sourceRecords,declarationRecords,treeRecords,partRecords,edgeRecords,transportRecords,graphRecords,counts:{sources:47,own:164,called:45,prints,trees:22,parts:27,rows:totalRows,saved_edges:totalEdges,both_bit_statements:2*totalRows},scope:"Static full source/API/row/edge-identity comparison only; no transition predicate, finite proof, query or native invocation."};
}