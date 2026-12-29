return function(H,X,treeHash){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),tuple=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const ck=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});return !!pass;};
 const R=X.routing,O=X.overlay,B=X.body_index,V=X.history_result,A=X.authored,N=X.net,G=X.history;
 ck("base-exact",R.base.commit==="4b98d64a776f183dc4d5737efcc03f1ccb3879ac"&&R.base.tree==="3b6878010e113f8b23eadbc424a224c77b3b8995");
 ck("original-exact",G.base_commit==="9b8209e865bf78c5108dc6fa548de3c27adde983"&&G.head_commit==="7f5b07e918a796f320152df49987aa22bf8cdeca");
 ck("history-closed",V.total===5370&&V.failed.length===0&&V.counts.commits===17&&V.counts.operation_occurrences===933);
 ck("history-net-bind",tuple(G.net_delta,X.net_identity)&&G.head_commit===N.head_commit&&N.head_tree===R.original_head_tree);
 ck("body-domain-complete",B.cursor===611&&B.records.length===608&&B.reused.length===3&&B.parts.length===39);
 ck("resolved-read-failure-retained",B.failures.length===1&&B.failures.every(r=>r.resolution?.all_identity_fields_match===true));
 const bodyBy=new Map(B.records.concat(B.reused).map(r=>[r.identity.git_blob,r])),routeBy=new Map(R.rows.map(r=>[r.identity.git_blob,r])),vBy=new Map(V.nongenerated_bodies.map(r=>[r.git_blob,r]));
 ck("unique-bodies",bodyBy.size===611&&routeBy.size===611&&vBy.size===611);
 const ps=new Map(B.parts.map(p=>[p.index,p]));
 ck("parts-consecutive",B.parts.every((p,i)=>p.index===i)&&new Set(B.parts.map(p=>p.identity.git_blob)).size===39);
 for(const p of B.parts){const records=B.records.filter(r=>r.part_index===p.index);ck("part-record-count:"+p.index,records.length===p.records);ck("part-original-bytes:"+p.index,records.reduce((n,r)=>n+r.identity.bytes,0)===p.original_bytes);ck("part-full-readback:"+p.index,X.part_publications[p.index]?.whole_literal_readback===true&&tuple(X.part_publications[p.index].identity,p.identity));}
 let originalBytes=0,pathVersions=0;const originContexts=new Set(),paths=new Set(),expectedOps=[];
 for(const row of R.rows){
  const id=row.identity,b=bodyBy.get(id.git_blob),v=vBy.get(id.git_blob),name=id.git_blob;
  ck("original-complete-tuple:"+name,tuple(id,b?.identity)&&v?.bytes===id.bytes&&v.mode===row.mode);
  ck("all-original-versions:"+name,eq(v?.path_versions,row.original_path_versions));
  pathVersions+=row.original_path_versions.length;originalBytes+=id.bytes;
  ck("route-unique:"+name,!paths.has(row.canonical_path));paths.add(row.canonical_path);
  ck("inert-route:"+name,!/\.(?:lean|py|sh|js|yml|yaml)$/.test(row.canonical_path)&&!/\/(?:2fda|checkpoint162[^/]*|agent\d+)(?:\/|$)/i.test(row.canonical_path));
  ck("complete-bytes-unchanged:"+name,row.unchanged_complete_bytes===true);
  const occurrences=row.original_path_versions.flatMap(p=>p.occurrences.map(o=>({...o,path:p.path})));
  const headOccurrence=row.selected_origin.commit===G.head_commit&&row.selected_origin.tree===N.head_tree&&N.net_delta.operations.some(o=>o.path===row.selected_origin.path&&o.after?.sha===name&&o.after.mode===row.mode&&o.after.size===id.bytes);ck("selected-authenticated-origin:"+name,headOccurrence||occurrences.some(o=>o.commit===row.selected_origin.commit&&o.tree===row.selected_origin.tree&&o.path===row.selected_origin.path));
  const expectedHead=N.net_delta.operations.filter(p=>p.after?.sha===name&&p.after.mode===row.mode&&!p.path.startsWith("docs/")).map(p=>p.path).sort();
  ck("complete-head-aliases:"+name,eq(expectedHead,row.head_original_paths.slice().sort()));
  if(row.head_original_paths.length)ck("head-selection:"+name,row.selected_origin.commit===G.head_commit&&row.selected_origin.tree===N.head_tree&&row.head_original_paths.includes(row.selected_origin.path));
  if(row.reuse){
   const old=X.reuses.find(p=>p.identity.git_blob===name);ck("exact-existing-reuse:"+name,old&&tuple(old.identity,id)&&old.canonical_path===row.canonical_path);
   const found=old?.current_typed_path,chain=found?.chain||[],edge=e=>e?{path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})}:null;ck("reuse-current-path-retained:"+name,found?.path===row.canonical_path&&found.entry?.sha===name&&found.entry?.mode===row.mode&&found.entry?.size===id.bytes&&chain[0]?.tree===R.base.tree);for(let j=0;j<chain.length;j++){const node=chain[j],tr=X.reuse_tree_records[node.tree];ck("reuse-raw-tree:"+name+":"+j,tr&&treeHash(tr.parsed.tree)===node.tree&&eq(edge(tr.parsed.tree.find(e=>e.path===node.entry.path)),edge(node.entry))&&(j===chain.length-1?eq(edge(node.entry),edge(found.entry)):node.entry.type==="tree"&&chain[j+1].tree===node.entry.sha));}
  }else{
   originContexts.add(row.selected_origin.commit);
   ck("body-part-reference:"+name,b.part_index===row.body_custody.part_index&&ps.has(b.part_index));
   ck("new-subject-route:"+name,row.canonical_path.startsWith(R.subject_root+"/"));
   expectedOps.push({path:row.canonical_path,kind:"ADD",before:null,after:{mode:row.mode,...id},origin:{...row.selected_origin,mode:row.mode,identity:id},classification:row.classification,source_to_current:null});
  }
 }
 ck("original-byte-domain",originalBytes===48838990&&R.counts.distinct_original_bytes===originalBytes);
 ck("path-version-domain",pathVersions===889&&R.counts.all_original_path_versions===889);
 ck("selected-contexts-exact",eq([...originContexts].sort(),R.selected_physical_origin_contexts)&&originContexts.size===12);
 ck("route-path-bound-measured",Math.max(...R.rows.map(r=>H.utf8(r.canonical_path).length))===213&&R.counts.maximum_canonical_path_bytes===213);
 for(const p of A){ck("authored-whole:"+p.role,tuple(H.pin(p.complete_utf8),p.identity));}
 const nav=A.find(r=>r.role==="navigation"),guide=A.find(r=>r.role==="readme"),map=A.find(r=>r.role==="origin-map"),pair=X.navigation_pair;
 ck("navigation-before-exact",pair.before.identity.git_blob==="1e923ddbd43804208e36069dfbb6e745e9c2f07a"&&tuple(H.pin(pair.before.complete_utf8),pair.before.identity));
 ck("navigation-after-exact",tuple(pair.after.identity,nav.identity)&&pair.after.complete_utf8===nav.complete_utf8);
 function splice(bytes,spans){let out=bytes;for(const s of spans){const del=H.utf8(s.delete_utf8),ins=H.utf8(s.insert_utf8);if(!eq(Array.from(out.slice(s.start_byte,s.start_byte+del.length)),Array.from(del)))throw Error("UTF8 span preimage");const n=new Uint8Array(out.length-del.length+ins.length);n.set(out.slice(0,s.start_byte));n.set(ins,s.start_byte);n.set(out.slice(s.start_byte+del.length),s.start_byte+ins.length);out=n;}return out;}
 ck("navigation-one-span",pair.forward_spans.length===1&&pair.inverse_spans.length===1&&pair.forward_spans[0].delete_utf8===""&&pair.forward_spans[0].insert_utf8.startsWith("| Orbit-band restrictions"));
 ck("navigation-forward",tuple(H.identity(splice(H.utf8(pair.before.complete_utf8),pair.forward_spans)),pair.after.identity));
 ck("navigation-inverse",tuple(H.identity(splice(H.utf8(pair.after.complete_utf8),pair.inverse_spans)),pair.before.identity));
 const M=JSON.parse(map.complete_utf8);
 ck("origin-map-all-rows",eq(M.records,R.rows)&&eq(M.frozen_original_acceptance,R.frozen_original_acceptance)&&eq(M.latest_original_candidates,R.latest_original_candidates));
 ck("origin-map-original-chain",eq(M.ordered_original_chain,G.commits.map(c=>({commit:c.commit,tree:c.tree,parent:c.parent}))));
 ck("origin-map-future-nulls",M.actual_candidate===null&&M.native_acceptance===null&&M.accounting_fit===null);
 ck("sole-global-ledger",M.global_obligation_ledger==="docs/OPEN_PROBLEMS.md#authoritative-obligation-table"&&guide.complete_utf8.includes("sole current global obligation ledger"));
 const accepted=R.frozen_original_acceptance;ck("frozen-exact-table",eq(accepted.map(r=>r.original),X.original_acceptance.accepted));
 ck("frozen-new-scope",accepted.filter(r=>!r.original.historical_cache_recovery).length===16&&accepted.filter(r=>!r.original.historical_cache_recovery).reduce((n,r)=>n+r.original.public_export_count,0)===75);
 ck("frozen-cache-separate",accepted.filter(r=>r.original.historical_cache_recovery).length===1&&accepted.filter(r=>r.original.historical_cache_recovery)[0].original.public_export_count===4);
 for(const r of accepted){ck("accepted-source-map:"+r.original.key,routeBy.get(r.original.source.blob)?.canonical_path===r.canonical_source);ck("accepted-result-map:"+r.original.key,routeBy.get(r.original.original_result.blob)?.canonical_path===r.canonical_result);ck("accepted-transport-map:"+r.original.key,routeBy.get(r.original.exact_object_transport.blob)?.canonical_path===r.canonical_transport);}
 ck("candidate-exact-count",R.latest_original_candidates.length===16&&X.original_native_config.counts.new_candidate_exports===108);
 for(const r of R.latest_original_candidates){const original=X.original_native_config.targets.find(t=>t.key===r.key);ck("candidate-original:"+r.key,original&&eq(r.source,original.source)&&r.module===original.module&&r.status===X.original_native_config.status&&routeBy.get(r.source.blob)?.canonical_path===r.canonical_source);}
 ck("frozen-later-distinct",guide.complete_utf8.includes("Later attempts 008–010 remain separate")&&guide.complete_utf8.includes("SOURCE_CANDIDATES_UNVERIFIED_UNTIL_ORIGINAL_NATIVE_RESULTS")&&guide.complete_utf8.includes("no fresh canonical compilation"));
 ck("guide-links-close",X.guide_links.checks.every(r=>r.known||r.ledger)&&X.guide_links.ledger.entry?.sha==="9b2a5eef3ec2195ee226e56370e172d4125d53d1");
 ck("generated-docs-complete",R.generated_document_disposition.length===16&&R.generated_document_disposition.every(r=>r.payload_whole_read_here===false)&&eq(R.generated_document_disposition.map(({disposition,payload_whole_read_here,...r})=>r),V.generated_document_versions));
 for(const r of A)expectedOps.push({path:r.path,kind:r.role==="navigation"?"MODIFY":"ADD",before:r.role==="navigation"?{mode:"100644",...pair.before.identity}:null,after:{mode:"100644",...r.identity},origin:null,classification:r.role==="navigation"?"single appended subject navigation row":r.role==="readme"?"qualified mathematical archive guide":"complete original body, alias, path and status preservation",complete_text_correspondence:r.role==="navigation"?X.navigation_pair_identity:null});
 expectedOps.sort((a,b)=>a.path.localeCompare(b.path));
 ck("complete-operation-domain",eq(expectedOps,O.operations)&&eq(expectedOps,X.operation_record.operations));
 ck("physical-counts",O.operations.length===611&&O.operations.filter(r=>r.kind==="ADD").length===610&&O.operations.filter(r=>r.kind==="MODIFY").length===1&&O.operations.every(r=>r.path.startsWith("research/")));
 ck("derived-count",X.operation_record.counts.base_files===40554&&X.operation_record.counts.derived_files===41164);
 ck("byte-accounting",X.operation_record.counts.after_bytes===O.operations.reduce((n,r)=>n+r.after.bytes,0)&&X.operation_record.counts.net_bytes===O.operations.reduce((n,r)=>n+r.after.bytes-(r.before?.bytes||0),0));
 const raw=new Map(O.raw_pairs.map(r=>[r.path,r])),visited=new Set(),actualOps=[],bounds=[];
 const entry=e=>e?{path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})}:null;
 function walk(path){const p=raw.get(path);if(!p)throw Error("Missing raw pair "+path);visited.add(path);
  ck("raw-before:"+path,p.before===null?p.before_entries.length===0:treeHash(p.before_entries)===p.before);
  ck("raw-after:"+path,treeHash(p.after_entries)===p.after);
  const a=new Map(p.before_entries.map(e=>[e.path,entry(e)])),b=new Map(p.after_entries.map(e=>[e.path,entry(e)]));
  ck("raw-unique:"+path,a.size===p.before_entries.length&&b.size===p.after_entries.length);
  for(const name of new Set([...a.keys(),...b.keys()])){const x=a.get(name)||null,y=b.get(name)||null,q=path?path+"/"+name:name;if(eq(x,y)){bounds.push({path:q,entry:x});continue;}
   if(x?.type==="tree"||y?.type==="tree"){const c=raw.get(q);ck("raw-child:"+q,c&&c.before===(x?.sha||null)&&c.after===(y?.sha||null));walk(q);}
   else actualOps.push({path:q,kind:x?y?"MODIFY":"DELETE":"ADD",before:x,after:y});
  }
 }
 walk("");
 ck("raw-full-used",visited.size===raw.size&&raw.size===252);
 ck("raw-root-identity",raw.get("").before===R.base.tree&&raw.get("").after===O.after_tree&&O.before_tree===R.base.tree);
 actualOps.sort((a,b)=>a.path.localeCompare(b.path));
 ck("raw-leaf-operation-count",actualOps.length===O.operations.length);
 for(let i=0;i<O.operations.length;i++){const op=O.operations[i],r=actualOps[i],t=z=>z?{path:op.path.split("/").at(-1),mode:z.mode,type:"blob",sha:z.git_blob,size:z.bytes}:null;ck("rooted-leaf:"+op.path,r?.path===op.path&&r.kind===op.kind&&eq(r.before,t(op.before))&&eq(r.after,t(op.after)));}
 ck("all-unchanged-boundaries",eq(bounds.sort((a,b)=>a.path.localeCompare(b.path)),O.unchanged_boundaries.slice().sort((a,b)=>a.path.localeCompare(b.path)))&&bounds.length===56);
 const top=raw.get(""),beforeTop=new Map(top.before_entries.map(e=>[e.path,entry(e)])),afterTop=new Map(top.after_entries.map(e=>[e.path,entry(e)]));
 for(const [name,t] of beforeTop)if(name!=="research")ck("unchanged-active-root:"+name,eq(t,afterTop.get(name)));
 ck("only-research-root",beforeTop.size===afterTop.size&&["lean","tools",".github"].every(p=>eq(beforeTop.get(p),afterTop.get(p))));
 ck("whole-inverse-operations",eq(O.inverse.operations,O.operations.slice().reverse().map(x=>({path:x.path,kind:x.kind==="ADD"?"DELETE":x.kind==="DELETE"?"ADD":"MODIFY",before:x.after,after:x.before}))));
 ck("whole-inverse-raw",eq(O.inverse.raw_pairs,O.raw_pairs.slice().reverse().map(x=>({path:x.path,before:x.after,after:x.before,before_entries:x.after_entries,after_entries:x.before_entries})))&&O.inverse.restores_tree===R.base.tree);
 ck("future-null-boundary",O.actual_commit===null&&O.actual_trees_created===false&&R.actual_candidate===null&&R.final_accounting===null&&R.authority===null&&X.operation_record.actual_commit===null);
 ck("required-parents",eq(X.operation_record.ordered_parents,[R.base.commit,G.head_commit]));
 return {schema:"p196.Main34.finite-source-checks.v1",checks,total:checks.length,failed:checks.filter(r=>!r.pass),counts:X.operation_record.counts,raw_directories:raw.size,unchanged_boundaries:bounds.length,selected_original_contexts:[...originContexts].sort(),scope:"Static preservation, complete accepted input identities, exact derived mapping and forward/inverse Merkle checks. Whole original byte custody is separately recorded by the 39-part pipeline and its exact historical reuse evidence.",actual_commit:null,native_execution:false,canonical_map_installation:false};
};