return function check(H,X){
 const checks=[],ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Object.assign(new Error(name),{checks});},J=JSON.stringify,eq=(a,b)=>J(a)===J(b),pinEq=(a,b)=>!!a&&!!b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const P=JSON.parse(X.plan),D=JSON.parse(X.DATA),C=JSON.parse(X.component),F=JSON.parse(X.fit),O=JSON.parse(X.overlay),R=JSON.parse(X.routing),N=JSON.parse(X.navigation),K=JSON.parse(X.contexts),BP=JSON.parse(X.baselinePlan),BD=JSON.parse(X.baselineDATA),count=JSON.parse(X.countProof),obs=JSON.parse(X.selector),hist=JSON.parse(X.history),S=JSON.parse(X.sourceCut),oldC=JSON.parse(X.previousComponent);
 const B=new Set(S.files.map(x=>x.path)),ops=O.operations,rows=C.components[0].entries,route=new Map(R.rows.map(x=>[x.canonical_path,x])),parents=obs.provider.parsed.parents.map(x=>x.sha);
 ck("fixed actual selector",P.candidate.commit==="b3abd19b1bfc7feceda2fcdf5bc63a598e6e3325"&&P.candidate.tree==="bbc008045d79104b3462f70537687f0f1758399d"&&eq(P.candidate,D.candidate));
 ck("fresh observed commit provider",obs.provider.parsed.sha===P.candidate.commit&&obs.provider.parsed.tree.sha===P.candidate.tree&&eq(parents,["4b98d64a776f183dc4d5737efcc03f1ccb3879ac","7f5b07e918a796f320152df49987aa22bf8cdeca"]));
 ck("exact accepted base",BP.candidate.commit===parents[0]&&BP.candidate.tree===O.before_tree&&O.after_tree===P.candidate.tree);
 ck("source-cut inventory",pinEq(H.pin(X.sourceCut),count.source_cut_inventory)&&S.files.length===18886&&B.size===18886);
 ck("single component and exact source",C.slot===51&&C.components.length===1&&pinEq(C.components[0].source,H.pin(X.overlay)));
 ck("611 unique operation domains",ops.length===611&&rows.length===611&&new Set(rows.map(x=>x.path)).size===611);
 let adds=0,mods=0,literal=0,authored=0,implicit=0,bytes=0;const contexts=new Map(),originKeys=new Set();
 for(let i=0;i<rows.length;i++){
  const e=rows[i],o=ops[i];
  ck("entry "+i+" exact whole before/after",e.path===o.path&&eq(e.before,o.before)&&eq(e.after,o.after)&&e.source_pointer==="/operations/"+i);
  ck("entry "+i+" original source-cut absent",!B.has(e.path));
  ck("entry "+i+" unchanged mode",e.after.mode==="100644"&&(!e.before||e.before.mode===e.after.mode));
  bytes+=e.after.bytes;if(o.kind==="ADD")adds++;else if(o.kind==="MODIFY")mods++;else ck("unsupported operation",false);
  if(o.origin){
   literal++;const r=route.get(e.path),x=o.origin;const key=J([x.commit,x.path]);
   ck("entry "+i+" historical immutable policy",e.policy==="historical"&&e.immutable===true&&Array.isArray(e.source_to_current)&&e.source_to_current.length===0);
   ck("entry "+i+" complete literal provenance",e.origin.commit===x.commit&&e.origin.tree===x.tree&&e.origin.path===x.path&&e.origin.identity.mode===x.mode&&pinEq(e.origin.identity,e.after)&&pinEq(e.origin.identity,x.identity));
   ck("entry "+i+" distinct original",!originKeys.has(key));originKeys.add(key);contexts.set(x.commit,x.tree);
   ck("entry "+i+" routing byte identity",!!r&&!r.reuse&&pinEq(r.identity,e.after)&&eq(r.selected_origin,{commit:x.commit,tree:x.tree,path:x.path}));
  }else{
   authored++;ck("entry "+i+" current authored policy",e.policy==="live"&&e.immutable===false);
   if(o.kind==="ADD")ck("entry "+i+" authored addition null origin",e.origin===null&&eq(e.source_to_current,[]));
   else ck("entry "+i+" current navigation origin",e.path===N.path&&e.origin.commit===parents[0]&&e.origin.tree===O.before_tree&&e.origin.path===N.path&&pinEq(e.origin.identity,N.before.identity)&&eq(e.source_to_current,N.forward_spans.map(h=>({offset:h.start_byte,old:h.delete_utf8,new:h.insert_utf8}))));
  }
  if(e.origin&&e.origin.identity.git_blob!==e.after.git_blob&&e.source_to_current==null)implicit++;
 }
 ck("operation and literal totals",adds===610&&mods===1&&literal===608&&authored===3&&implicit===0&&bytes===50788790);
 ck("original reuse split",R.rows.length===611&&R.rows.filter(x=>x.reuse).length===3&&R.rows.filter(x=>!x.reuse).length===608);
 const navOld=oldC.components.flatMap(x=>x.entries).find(x=>x.path===N.path);
 ck("navigation prior endpoint exact",!!navOld&&pinEq(navOld.after,N.before.identity));
 const historyTrees=new Map(hist.commits.map(x=>[x.commit,x.tree]));
 ck("twelve original contexts",contexts.size===12&&K.Main34_original_contexts.length===12);
 for(const x of K.Main34_original_contexts)ck("context "+x.commit,contexts.get(x.commit)===x.tree&&historyTrees.get(x.commit)===x.tree);
 const tupleKeys=K.inherited_selected_implicit_tuples.map(x=>J([x.commit,x.path,x.identity.git_blob]));
 ck("inherited exact222 preserved",tupleKeys.length===222&&new Set(tupleKeys).size===222&&eq(K.inherited_selected_implicit_tuples,JSON.parse(X.historicalTupleEvidence).selected_original_tuples));
 const sidecar=JSON.parse(X.sidecar),fixed=[...new Set([...K.inherited_selected_implicit_tuples.map(x=>x.commit),...sidecar.contexts.map(x=>x.commit),"517b895d18591aaa1fb7730d1e016de89cc23153","0103aef8bfa7f5d153a4650076caad8e4dd0421c"])].sort();
 ck("24 fixed bootstrap contexts",fixed.length===24&&eq(fixed,K.current_bootstrap_fixed_commits));
 ck("selected bootstrap25 under unchanged40",new Set([...fixed,P.candidate.commit]).size===25&&eq(K.bootstrap_candidate,P.candidate)&&F.bootstrap_context_limit===40);
 ck("new origin contexts are not implicit fetches",K.new_implicit_fallback_tuple_count===0&&eq(K.new_implicit_fallback_tuples,[])&&implicit===0);
 ck("later full history remains unbound",K.checkpoint_history.canonical_complete_list===null&&K.checkpoint_history.canonical_complete_count===null&&K.checkpoint_history.limit===256&&F.checkpoint_history_complete_domain===null);
 const currentParts=P.parts,aliases=D.request_template.inputs;
 ck("48 parts preserve47",currentParts.length===48&&BP.parts.length===47);
 for(let i=0;i<47;i++)ck("prior part "+i+" exact",eq(currentParts[i],BP.parts[i]));
 ck("current component descriptor",pinEq(currentParts[47],H.pin(X.component)));
 ck("177 aliases preserve174",Object.keys(aliases).length===177&&Object.keys(BD.request_template.inputs).length===174);
 for(const [k,v]of Object.entries(BD.request_template.inputs))ck("prior alias "+k+" exact",eq(aliases[k],v));
 for(const [k,v]of Object.entries(aliases))ck("alias "+k+" exact route",k===v.identity.git_blob&&v.file==="objects/"+k+".json");
 for(const text of[X.plan,X.component,X.overlay]){const p=H.pin(text);ck("new input whole identity "+p.git_blob,pinEq(aliases[p.git_blob]?.identity,p));}
 ck("current plan all joins",pinEq(D.source_plan,H.pin(X.plan))&&pinEq(D.request_template.plan,H.pin(X.plan))&&eq(D.request_template.candidate,P.candidate));
 ck("current reader all literal",eq(P.current_reader_selection,BP.current_reader_selection)&&eq(D.current_reader_selection,BD.current_reader_selection)&&eq(P.required_runtime_source_contexts,BP.required_runtime_source_contexts)&&eq(D.worker_source_manifest,BD.worker_source_manifest));
 ck("only current sidecar alias",Object.hasOwn(aliases,"e290d5a4164354b4e41028257de73a4461a8e1a9")&&!Object.hasOwn(aliases,"99d4b5efa3804ca0cc3a1daba09399657b24be69"));
 const counts={...BP.counts,change_records:BP.counts.change_records+611,distinct_changed_paths:BP.counts.distinct_changed_paths+610,additions:BP.counts.additions+610,replacement_operations:BP.counts.replacement_operations+1,candidate_files:BP.counts.candidate_files+610,physical_leaf_operations:BP.counts.physical_leaf_operations+611};
 ck("complete count key/value algebra",eq(P.counts,counts)&&eq(count.after,counts)&&counts.change_records===22676&&counts.physical_leaf_operations===22679&&counts.candidate_files===41164);
 const total=Object.values(aliases).reduce((n,x)=>n+x.identity.bytes,0),maximum=Math.max(...Object.values(aliases).map(x=>x.identity.bytes));
 ck("complete descriptor byte sum",total===F.total_declared_bytes&&total===164492866&&maximum===F.maximum_declared_input_bytes&&maximum===31124752);
 ck("unchanged finite limits",F.parts===48&&F.components===49&&F.aliases===177&&total<=335544320&&maximum<=33554432&&counts.change_records<=32768&&counts.candidate_files<=65536);
 ck("map/output/runtime pending",F.complete_map_bytes===null&&F.complete_output_fit===null&&F.complete_custody_fit===null&&F.complete_final_context_fit===null&&F.actual_runtime===null&&F.final_INPUT===null&&D.request_template.execution_authority===null);
 for(const x of[C.source_context,P.current_main34_append,D.main34_accounting_append,F])ck("physical adoption explicitly pending "+Object.keys(x).length,x.physical_Root_adoption===null&&x.physical_independent_ACTUAL===null&&x.physical_ACTUAL===null);
 const bytesEq=(a,b)=>a.length===b.length&&a.every((n,i)=>n===b[i]);
 function verifyPair(p){
  ck(p.role+" before whole",pinEq(H.pin(p.before.complete_utf8),p.before.identity));ck(p.role+" after whole",pinEq(H.pin(p.after.complete_utf8),p.after.identity));
  for(const [way,from,to]of [["forward",p.before.complete_utf8,p.after.complete_utf8],["inverse",p.after.complete_utf8,p.before.complete_utf8]]){
   let raw=H.utf8(from);
   p[way].forEach((s,i)=>{const old=H.utf8(s.before),next=H.utf8(s.after),at=s.offset_utf8;ck(p.role+" "+way+" "+i+" exact preimage",Number.isSafeInteger(at)&&at>=0&&bytesEq(raw.slice(at,at+old.length),old));const out=new Uint8Array(raw.length-old.length+next.length);out.set(raw.slice(0,at));out.set(next,at);out.set(raw.slice(at+old.length),at+next.length);raw=out;});
   ck(p.role+" "+way+" complete equality",bytesEq(raw,H.utf8(to)));
  }
 }
 const a=JSON.parse(X.unboundPairs),b=JSON.parse(X.boundPairs);
 ck("two original and four binding pairs",a.pairs.length===2&&b.pairs.length===4&&a.forward_spans===12&&b.forward_spans===15);
 for(const p of [...a.pairs,...b.pairs])verifyPair(p);
 ck("pair lineage plan",pinEq(a.pairs[0].before.identity,H.pin(X.baselinePlan))&&pinEq(a.pairs[0].after.identity,b.pairs[2].before.identity)&&pinEq(b.pairs[2].after.identity,H.pin(X.plan)));
 ck("pair lineage DATA",pinEq(a.pairs[1].before.identity,H.pin(X.baselineDATA))&&pinEq(a.pairs[1].after.identity,b.pairs[3].before.identity)&&pinEq(b.pairs[3].after.identity,H.pin(X.DATA)));
 ck("unchanged selected worker code",pinEq(H.pin(X.worker),P.current_reader_selection.selected.worker_core)&&X.worker.includes("MAX_CHANGES = 32768")&&X.worker.includes("MAX_COMPONENTS = 64")&&X.worker.includes("MAX_MAP = 160 * 1024 ** 2"));
 ck("unchanged two distinct context gates",pinEq(H.pin(X.bootstrap),P.current_reader_selection.selected.bootstrap)&&X.bootstrap.includes('need(len(fetched)<40,"Finite original context count")')&&X.bootstrap.includes('need(len(needed)<=512,"Finite selected original tuple count")')&&X.checkpointHelper.includes('1 <= len(selected) <= 256'));
 return{schema:"p196.accounting.C51.finite-source-check.v1",status:"PASS_INERT_SOURCE_ONLY",checks,counts:{passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,pairs:6,forward_spans:27,inverse_spans:27,rows:611,prior_parts_preserved:47,prior_aliases_preserved:174,new_implicit_tuples:0},actual_runtime:null,actual_map:null,physical_adoption:null};
};