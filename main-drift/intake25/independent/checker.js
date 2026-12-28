
return function(H, treeHash, D){
 const checks=[],ck=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});if(!pass)throw Object.assign(new Error(name),{checks});};
 const canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
 const eq=(a,b)=>canonical(a)===canonical(b);
 const tuple=e=>e?{mode:e.mode,type:e.type,sha:e.sha??e.git_blob,size:e.type==="tree"?null:e.size??e.bytes}:null;
 const entry=e=>({path:e.path,...tuple(e)});
 const sorted=es=>es.map(entry).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const dirname=p=>p.includes("/")?p.slice(0,p.lastIndexOf("/")):"",basename=p=>p.slice(p.lastIndexOf("/")+1),depth=p=>p?p.split("/").length:0;
 const O=D.overlay, pairs=new Map(O.complete_raw_node_pairs.map(p=>[p.path,p])),raw=new Map(D.raw.map(t=>[t.sha,t]));
 const pin=H.pin;
 ck("identity/source-index",eq(pin(D.indexText),D.indexPin));
 ck("identity/overlay",eq(pin(D.overlayText),D.overlayPin));
 ck("identity/root-source-review",eq(pin(D.sourceReviewText),D.sourceReviewPin));
 ck("identity/root-actual-receipt",eq(pin(D.rootReceiptText),D.rootReceiptPin));
 ck("identity/root-actual-evidence",eq(pin(D.rootEvidenceText),D.rootEvidencePin));
 ck("join/source-index",eq(D.sourceReview.index,D.indexPin)&&eq(D.rootReceipt.index,D.indexPin));
 ck("join/source",eq(D.sourceReview.source,D.index.source)&&eq(D.rootReceipt.source,D.index.source));
 ck("join/overlay",eq(D.index.current_selections.overlay,D.overlayPin)&&eq(D.rootReceipt.overlay,D.overlayPin)&&eq(D.rootEvidence.expected_overlay,D.overlayPin));
 ck("join/source-acceptance",D.sourceReview.status==="PASS"&&D.sourceReview.reviewer==="/root"&&D.sourceReview.author==="/root/union_lean_inputs");
 ck("join/expected-tree",O.computed_prospective_tree===D.sourceReview.expected_tree&&O.computed_prospective_tree===D.index.expected_tree);
 ck("commit/exact-actual",D.commit.sha==="4484a6335a61317435be771e4fcc3ce866cb22dc"&&D.commit.tree.sha===O.computed_prospective_tree);
 ck("commit/ordered-parents",eq(D.commit.parents.map(x=>x.sha),O.required_ordered_parents)&&eq(O.required_ordered_parents,D.sourceReview.required_ordered_parents));
 ck("commit/canonical-base",D.parents[0].sha===O.canonical_base.commit&&D.parents[0].tree.sha===O.canonical_base.tree);
 ck("commit/source-preservation-parent",D.parents[1].sha===D.index.original_tip&&D.parents[1].tree.sha==="3514ea30b0bc015ee5bb26f223b498fba28c01d4");
 ck("scope/unique-raw-nodes",raw.size===D.raw.length&&raw.size===118);
 ck("scope/unique-pair-paths",pairs.size===102&&pairs.size===O.complete_raw_node_pairs.length);
 for(const n of D.raw){
  const doc=JSON.parse(n.complete_provider_json);
  ck("raw/"+n.sha+"/provider-pin",eq(pin(n.complete_provider_json),n.provider_identity));
  ck("raw/"+n.sha+"/complete-provider",doc.sha===n.sha&&doc.truncated===false&&eq(sorted(doc.tree),sorted(n.entries)));
  ck("raw/"+n.sha+"/Git",treeHash(n.entries)===n.sha);
  ck("raw/"+n.sha+"/unique-entries",new Set(n.entries.map(e=>e.path)).size===n.entries.length);
 }
 for(const p of pairs.values()){
  ck("pair/"+p.path+"/after",raw.has(p.after_sha)&&eq(sorted(raw.get(p.after_sha).entries),sorted(p.after_entries)));
  if(p.before_sha){ck("pair/"+p.path+"/before",raw.has(p.before_sha)&&eq(sorted(raw.get(p.before_sha).entries),sorted(p.before_entries)));}
  else ck("pair/"+p.path+"/absent-before",p.before_entries.length===0);
 }
 const proofs=[],resolve=(root,path,label)=>{
  let sha=root;const seg=path.split("/"),chain=[];
  for(let i=0;i<seg.length;i++){
   const node=raw.get(sha);ck(label+"/directory/"+i,!!node);
   const e=node.entries.find(e=>e.path===seg[i]);ck(label+"/entry/"+i,!!e);
   chain.push({directory:seg.slice(0,i).join("/"),tree:sha,entry:entry(e)});
   if(i<seg.length-1)ck(label+"/directory-type/"+i,e.type==="tree"&&e.mode==="040000");
   sha=e.sha;
  }
  const e=chain[chain.length-1].entry;const proof={root,path,chain,entry:e};proofs.push(proof);return e;
 };
 const observed=[],walk=(a,b,p)=>{
  const be=a?raw.get(a):null,ae=b?raw.get(b):null;
  if(a)ck("delta/"+p+"/before-node",!!be);
  if(b)ck("delta/"+p+"/after-node",!!ae);
  const bm=new Map((be?.entries??[]).map(e=>[e.path,e])),am=new Map((ae?.entries??[]).map(e=>[e.path,e]));
  for(const name of [...new Set([...bm.keys(),...am.keys()])].sort()){
   const x=bm.get(name)??null,y=am.get(name)??null,path=p?p+"/"+name:name;
   if(eq(tuple(x),tuple(y)))continue;
   if((x===null||x.type==="tree")&&(y===null||y.type==="tree"))walk(x?.sha??null,y?.sha??null,path);
   else{
    ck("delta/"+path+"/blob-only",(x===null||x.type==="blob")&&(y===null||y.type==="blob"));
    observed.push({path,operation:x===null?"ADD":y===null?"DELETE":"MODIFY",before:tuple(x),after:tuple(y)});
   }
  }
 };
 walk(O.canonical_base.tree,O.computed_prospective_tree,"");
 const planned=O.operations.map(x=>({path:x.path,operation:x.operation,before:tuple(x.before),after:tuple(x.after)})).sort((a,b)=>a.path.localeCompare(b.path));
 observed.sort((a,b)=>a.path.localeCompare(b.path));
 ck("delta/exact-complete-operations",eq(observed,planned));
 ck("delta/unique-paths",new Set(planned.map(x=>x.path)).size===302);
 ck("delta/counts",observed.filter(x=>x.operation==="ADD").length===301&&observed.filter(x=>x.operation==="MODIFY").length===1&&observed.every(x=>x.operation!=="DELETE"));
 for(const op of O.operations){
  ck("scope/"+op.path+"/research-only",op.path.startsWith("research/")&&!op.path.endsWith(".lean"));
  ck("actual/"+op.path+"/typed-leaf",eq(tuple(resolve(O.computed_prospective_tree,op.path,"actual/"+op.path)),tuple(op.after)));
  if(op.scope==="unchanged original literal")ck("literal/"+op.path+"/original-tuple",D.index.required_original_payload_domain.selected_original_contexts.includes(op.origin.commit)&&op.origin.git_blob===op.after.git_blob&&op.origin.bytes===op.after.bytes&&op.origin.mode===op.after.mode);
 }
 for(const b of O.unchanged_boundaries)ck("boundary/"+b.path+"/actual",eq(tuple(resolve(O.computed_prospective_tree,b.path,"boundary/"+b.path)),tuple(b.entry)));
 for(const r of O.exact_existing_reuses)ck("reuse/"+r.canonical_path+"/actual",eq(tuple(resolve(O.computed_prospective_tree,r.canonical_path,"reuse/"+r.canonical_path)),{mode:r.mode,type:"blob",sha:r.identity.git_blob,size:r.identity.bytes}));
 ck("scope/proofs",proofs.length===367&&O.unchanged_boundaries.length===59&&O.exact_existing_reuses.length===6);
 const forwards=new Map(),restored=new Map(),descending=[...pairs.values()].sort((a,b)=>depth(b.path)-depth(a.path)||b.path.localeCompare(a.path));
 for(const p of descending){
  const fm=new Map(p.before_entries.map(e=>[e.path,entry(e)]));
  for(const op of O.operations.filter(x=>dirname(x.path)===p.path)){
   ck("forward/"+op.path+"/preimage",eq(tuple(fm.get(basename(op.path))??null),tuple(op.before)));
   if(op.after)fm.set(basename(op.path),{path:basename(op.path),...tuple(op.after)});else fm.delete(basename(op.path));
  }
  for(const child of descending.filter(x=>x.path&&dirname(x.path)===p.path)){
   const prior=fm.get(basename(child.path))??null;
   ck("forward/"+child.path+"/directory-preimage",child.before_sha===null?prior===null:prior?.type==="tree"&&prior.sha===child.before_sha);
   ck("forward/"+child.path+"/computed-child",forwards.has(child.path));
   fm.set(basename(child.path),{path:basename(child.path),mode:"040000",type:"tree",sha:forwards.get(child.path),size:null});
  }
  const fe=[...fm.values()];ck("forward/"+p.path+"/whole",eq(sorted(fe),sorted(raw.get(p.after_sha).entries)));
  const fs=treeHash(fe);ck("forward/"+p.path+"/Git",fs===p.after_sha);forwards.set(p.path,fs);
  const im=new Map(raw.get(p.after_sha).entries.map(e=>[e.path,entry(e)]));
  for(const op of O.inverse_operations.filter(x=>dirname(x.path)===p.path)){
   ck("inverse/"+op.path+"/preimage",eq(tuple(im.get(basename(op.path))??null),tuple(op.before)));
   if(op.after)im.set(basename(op.path),{path:basename(op.path),...tuple(op.after)});else im.delete(basename(op.path));
  }
  for(const child of descending.filter(x=>x.path&&dirname(x.path)===p.path)){
   ck("inverse/"+child.path+"/computed-child",restored.has(child.path));
   const sha=restored.get(child.path);if(sha===null)im.delete(basename(child.path));else im.set(basename(child.path),{path:basename(child.path),mode:"040000",type:"tree",sha,size:null});
  }
  const ie=[...im.values()];ck("inverse/"+p.path+"/whole",eq(sorted(ie),sorted(p.before_entries)));
  const inv=O.inverse_raw_nodes.find(x=>x.path===p.path);
  ck("inverse/"+p.path+"/source-inverse",!!inv&&inv.sha===p.before_sha&&eq(sorted(inv.entries),sorted(ie)));
  const is=p.before_sha===null?(ie.length===0?null:"INVALID"):treeHash(ie);
  ck("inverse/"+p.path+"/Git",is===p.before_sha);restored.set(p.path,is);
 }
 ck("forward/actual-root",forwards.get("")===D.commit.tree.sha);
 ck("inverse/exact-canonical-root",restored.get("")===O.canonical_base.tree);
 const baseRoot=raw.get(O.canonical_base.tree).entries,actualRoot=raw.get(O.computed_prospective_tree).entries;
 const unchangedRoots=baseRoot.filter(e=>e.path!=="research");
 ck("scope/twelve-unchanged-roots",unchangedRoots.length===12);
 for(const e of unchangedRoots)ck("root/"+e.path+"/literal",eq(tuple(actualRoot.find(x=>x.path===e.path)),tuple(e)));
 const originalCount=O.operations.filter(x=>x.scope==="unchanged original literal").length;
 ck("scope/literal-originals",originalCount===299);
 ck("scope/derived-file-count",O.counts.base_files_derived===37112&&O.counts.after_files_derived===37413&&37112+301===37413);
 ck("scope/derived-byte-count",O.operations.filter(x=>x.operation==="ADD").reduce((n,x)=>n+x.after.bytes,0)===45476596&&O.operations.reduce((n,x)=>n+x.after.bytes-(x.before?.bytes??0),0)===45477188);
 for(const body of D.derived){ck("whole/"+body.identity.git_blob,eq(pin(body.text),body.identity));const op=O.operations.find(x=>x.after.git_blob===body.identity.git_blob);ck("whole/"+body.identity.git_blob+"/selected",!!op&&eq(tuple({...body.identity,type:"blob",mode:op.after.mode}),tuple(op.after)));}
 for(const p of D.correspondence.pairs){
  ck("text/"+p.path+"/before-pin",eq(pin(p.before.complete_utf8),p.before.identity)&&p.before.complete_utf8===D.modifiedBefore.text);
  ck("text/"+p.path+"/after-pin",eq(pin(p.after.complete_utf8),p.after.identity)&&D.derived.some(x=>x.text===p.after.complete_utf8));
  for(const [direction,old,target] of [["forward",p.before.complete_utf8,p.after.complete_utf8],["inverse",p.after.complete_utf8,p.before.complete_utf8]]){
   let bytes=Array.from(H.utf8(old));
   for(const span of p[direction].spans){
    const del=Array.from(H.utf8(span.delete_utf8)),ins=Array.from(H.utf8(span.insert_utf8));
    ck("text/"+p.path+"/"+direction+"/span-preimage",eq(bytes.slice(span.offset_utf8,span.offset_utf8+del.length),del));
    bytes=[...bytes.slice(0,span.offset_utf8),...ins,...bytes.slice(span.offset_utf8+del.length)];
   }
   ck("text/"+p.path+"/"+direction+"/whole",eq(bytes,Array.from(H.utf8(target))));
  }
 }
 return {status:"PASS_ACTUAL_PHYSICAL_PRESERVATION",checks,count:checks.length,observed_operations:observed,rooted_path_proofs:proofs,forward_root:forwards.get(""),inverse_root:restored.get(""),counts:{fresh_raw_directories:raw.size,actual_raw_directories:112,changed_directories:pairs.size,additional_fresh_base_directories:6,actual_operations:302,additions:301,modifications:1,deletions:0,unchanged_boundaries:59,existing_reuses:6,rooted_paths:proofs.length,unchanged_nonresearch_roots:12,derived_files:37413,fresh_derived_body_reads:D.derived.length,fresh_modified_preimage_reads:1,fresh_census:false}};
};