return async function verifySource(H,T,I,getBody){
 const {G,R,O,B,base,priorRouting,A,J,authored,knownLeaves,semantic,routingBuilder,authoredBuilder,overlayBuilder}=I;
 const checks=[],failures=[],link_proofs=[],body_proofs=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(name,ok,detail){checks.push([name,!!ok]);if(!ok)failures.push({name,detail});}
 const pinEq=(a,b)=>!!(a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob);
 const tuple=e=>e?{mode:e.mode,type:e.type||"blob",sha:e.sha||e.git_blob,bytes:e.bytes??e.size}:null;
 const same=(a,b)=>eq(tuple(a),tuple(b));
 const safe=p=>typeof p==="string"&&!p.startsWith("/")&&!p.includes("\\")&&!p.split("/").some(x=>!x||x==="."||x==="..");
 const trees=new Map(G.raw_trees.map(x=>[x.sha,x.entries])),commits=new Map(G.commits.map(x=>{const d=JSON.parse(x.complete_provider_utf8);return [x.sha,d]}));
 const canonical=new Map(Object.entries(base.cache).map(([k,v])=>[k,v.doc.tree]));
 const current=new Map(canonical);for(const p of O.raw_pairs)current.set(p.after,p.after_entries);
 function resolve(map,root,path){let sha=root,parts=path.replace(/\/$/,"").split("/");for(let i=0;i<parts.length;i++){const rows=map.get(sha);if(!rows)return {unresolved:true,tree:sha};const e=rows.find(x=>x.path===parts[i]);if(!e)return null;if(i===parts.length-1)return e;if(e.type!=="tree")return null;sha=e.sha;}return null;}
 const leafByPath=new Map(knownLeaves.map(x=>[x.path,{path:x.path,...tuple(x)}]));
 const rowByPath=new Map(R.rows.map(x=>[x.canonical_path,x])),rowById=new Map(R.rows.map(x=>[x.mode+"|"+x.identity.git_blob,x])),opByPath=new Map(O.operations.map(x=>[x.path,x]));
 const custody=new Map(G.body_custody.map(x=>[x.mode+"|"+x.identity.git_blob,x])),catalog=new Map(B.complete_record_catalog.map(x=>[x.mode+"|"+x.identity.git_blob,x]));
 check("fixed canonical base joins",R.base.commit===base.canonical_commit&&R.base.tree===base.canonical_tree&&O.base_commit===base.canonical_commit&&O.before_tree===base.canonical_tree);
 check("genuine prior Root adoption",base.Root_adoption.doc.commit===base.canonical_commit&&base.Root_adoption.doc.tree===base.canonical_tree&&pinEq(H.pin(base.Root_adoption.raw),base.Root_adoption.pin));
 check("explicit ordered parents",eq(O.required_ordered_parents,[base.canonical_commit,G.scope.original_head]));
 check("714 unique destination routes",R.rows.length===714&&rowByPath.size===714&&rowById.size===714);
 check("whole original body index counts",B.records===646&&B.reuse_records===68&&B.original_bytes===50602560&&B.reuse_bytes===5101333&&catalog.size===714);
 check("646 new and68 existing routes",R.rows.filter(x=>!x.reuse).length===646&&R.rows.filter(x=>x.reuse).length===68);
 for(const r of R.rows){
  const tag=r.canonical_path,c=custody.get(r.mode+"|"+r.identity.git_blob),bi=catalog.get(r.mode+"|"+r.identity.git_blob);
  check("safe subject route "+tag,safe(tag)&&tag.startsWith("research/")&&!/(?:agent|serotine|researcher)\d+/i.test(tag));
  check("literal custody join "+tag,!!c&&pinEq(r.identity,c.identity)&&eq(r.original_path_versions,c.roles));
  check("whole body catalog join "+tag,!!bi&&pinEq(r.identity,bi.identity)&&eq(bi.custody,c.custody));
  check("complete source preservation "+tag,r.unchanged_complete_bytes===true);
  const oc=commits.get(r.selected_origin.commit),oe=resolve(trees,r.selected_origin.tree,r.selected_origin.path);
  check("origin commit tree "+tag,oc?.tree.sha===r.selected_origin.tree);
  check("complete original typed path "+tag,oe&&!oe.unresolved&&same(oe,{...r.identity,mode:r.mode}));
  check("inert archived Lean "+tag,!r.original_path_versions.some(v=>/\.lean(?:\.txt)?$/.test(v.path))||/\.lean\.txt$/.test(tag));
  check("inert archived controls "+tag,!r.original_path_versions.some(v=>/\.(?:py|sh|yml|yaml)$/.test(v.path))||tag.endsWith(".original"));
  if(r.reuse){
   const old=priorRouting.rows.find(x=>x.canonical_path===tag),ce=resolve(canonical,base.canonical_tree,tag),e=ce?.unresolved?leafByPath.get(tag):ce;
   check("exact prior canonical reuse "+tag,old&&pinEq(old.identity,r.identity)&&old.mode===r.mode);
   check("existing typed canonical reuse "+tag,e&&same(e,{...r.identity,mode:r.mode}));
   check("reuse is no operation "+tag,!opByPath.has(tag));
   check("reuse custody qualification "+tag,c.custody.kind==="accepted-Main34-complete-body-reuse");
  }else{
   const raw=getBody(r.identity.git_blob),p=typeof raw==="string"?H.pin(raw):null,op=opByPath.get(tag);
   check("whole current original body "+tag,pinEq(p,r.identity));
   body_proofs.push({path:tag,expected:r.identity,actual:p,whole_body_rehashed:typeof raw==="string",archive_decompression:false});
   check("literal physical addition "+tag,!!op&&op.kind==="ADD"&&op.before===null&&pinEq(op.after,r.identity)&&op.after.mode===r.mode);
   check("origin and inverse policy "+tag,!!op&&op.origin?.commit===r.selected_origin.commit&&op.origin?.tree===r.selected_origin.tree&&op.origin?.path===r.selected_origin.path&&op.historical===true&&op.immutable===true&&eq(op.source_to_current,[]));
   const old=resolve(canonical,base.canonical_tree,tag);check("addition absent in exact canonical base "+tag,old===null);
  }
 }
 check("exact three physical original contexts",eq([...new Set(R.rows.filter(x=>!x.reuse).map(x=>x.selected_origin.commit))].sort(),["075ff76cbea8e237050bc8650bc2a008af71dbe6","4dae3ead14680ec5e30f06afa5c3174fc4f6e37a","c3d4ef986ac53c248ef01d1e962c71c137eca7af"].sort()));
 check("source map complete generated history",R.generated_document_disposition.length===7&&R.generated_document_disposition.every(x=>x.whole_payload_sha256_here===null));
 const recreated=new Function(routingBuilder)()(H,G,priorRouting,semantic.sourceInfo,semantic.analysis,A,J,knownLeaves);
 check("deterministic complete routing replay",eq(recreated,R));
 const authoredAgain=new Function(authoredBuilder)()(H,R,base.prior_readme);
 check("deterministic whole authored bodies",eq(authoredAgain,authored));
 for(const k of ["guide","readme"])check("authored whole identity "+k,pinEq(H.pin(authored[k].complete_utf8),authored[k].identity));
 const pair=authored.pair;
 check("whole exact old subject guide",pinEq(H.pin(pair.before.complete_utf8),pair.before.identity)&&pair.before.complete_utf8===base.prior_readme.raw);
 check("whole exact after subject guide",pinEq(H.pin(pair.after.complete_utf8),pair.after.identity)&&pair.after.complete_utf8===authored.readme.complete_utf8);
 function apply(raw,spans){let b=Array.from(H.utf8(raw));for(const s of spans){const old=Array.from(H.utf8(s.delete_utf8)),ins=Array.from(H.utf8(s.insert_utf8));if(!eq(b.slice(s.start_byte,s.start_byte+old.length),old))throw Error("Incorrect span preimage");b=b.slice(0,s.start_byte).concat(ins,b.slice(s.start_byte+old.length));}return b;}
 check("one README append of413 bytes",pair.forward_spans.length===1&&pair.inverse_spans.length===1&&pair.after.identity.bytes-pair.before.identity.bytes===413);
 check("whole README forward bytes",eq(apply(pair.before.complete_utf8,pair.forward_spans),Array.from(H.utf8(pair.after.complete_utf8))));
 check("whole README inverse bytes",eq(apply(pair.after.complete_utf8,pair.inverse_spans),Array.from(H.utf8(pair.before.complete_utf8))));
 check("649 exact physical operations",O.operations.length===649&&new Set(O.operations.map(x=>x.path)).size===649);
 check("648ADD 1MODIFY 0DELETE",eq(["ADD","MODIFY","DELETE"].map(k=>O.operations.filter(x=>x.kind===k).length),[648,1,0]));
 check("only current README modified",O.operations.filter(x=>x.kind==="MODIFY")[0].path===authored.readme.path);
 check("new continuation guide exact",pinEq(opByPath.get(authored.guide.path).after,authored.guide.identity));
 check("new complete canonical origin map exact",pinEq(opByPath.get(R.subject_root+"/CONTINUATION_ORIGIN_MAP.json").after,H.pin(JSON.stringify(R,null,2)+"\n")));
 const Api={get:async(type,sha)=>{if(type!=="tree"||!canonical.has(sha))throw Error("Missing base tree");return {parsed:{tree:canonical.get(sha)}}},treeHash:e=>T(H,e).sha};
 const rebuilt=await new Function(overlayBuilder)()(H,Api,O.before_tree,O.operations);
 check("full computed root replay",rebuilt.after_tree===O.after_tree);
 check("full260rawpairs replay",eq(rebuilt.raw_pairs,O.raw_pairs)&&O.raw_pairs.length===260);
 check("full188boundaries replay",eq(rebuilt.unchanged_boundaries,O.unchanged_boundaries)&&O.unchanged_boundaries.length===188);
 check("full physical inverse replay",eq(rebuilt.inverse,O.inverse)&&O.inverse.restores_tree===base.canonical_tree);
 for(const p of O.raw_pairs){if(p.before)check("canonical before rawhash "+p.path,T(H,p.before_entries).sha===p.before);check("canonical after rawhash "+p.path,T(H,p.after_entries).sha===p.after);}
 for(const b of O.unchanged_boundaries){const x=resolve(canonical,O.before_tree,b.path),y=resolve(current,O.after_tree,b.path);check("unchanged actual typed boundary "+b.path,same(x,b.entry)&&same(y,b.entry));}
 const root=O.raw_pairs.find(p=>p.path===""),unchanged=root.before_entries.filter(e=>e.path!=="research");
 check("exact twelve nonresearch roots",unchanged.length===12&&unchanged.every(b=>same(b,root.after_entries.find(a=>a.path===b.path))));
 check("onlyresearch physical changes",O.operations.every(x=>x.path.startsWith(R.subject_root+"/")));
 check("derived41164plus648files",O.derived_counts.base_files===41164&&O.derived_counts.after_files===41812&&O.derived_counts.fresh_whole_repository_census===false);
 check("whole added/net byte accounting",O.derived_counts.total_added_bytes===O.operations.filter(x=>x.kind==="ADD").reduce((n,x)=>n+x.after.bytes,0)&&O.derived_counts.net_bytes===O.operations.reduce((n,x)=>n+(x.after?.bytes||0)-(x.before?.bytes||0),0));
 function canonicalPin(path){const r=rowByPath.get(path);if(r)return r.identity;const p=priorRouting.rows.find(x=>x.canonical_path===path);return p?.identity||null;}
 function originalPin(p){return {git_blob:p.blob,sha256:p.sha256,bytes:p.bytes};}
 check("68 historical acceptance records",A.accepted.length===68&&R.original_acceptance_through015.length===68&&A.accepted_pair_count===68&&A.accepted_export_count===339);
 for(const a of A.accepted){const r=R.original_acceptance_through015.find(x=>x.key===a.key);check("historical acceptance literal metadata "+a.key,r&&r.module===a.module&&r.attempt===a.attempt&&r.status===a.status&&r.exports===a.public_export_count&&!!r.historical_cache_recovery===!!a.historical_cache_recovery);for(const [rk,ak]of[["source","source"],["result","original_result"],["object_transport","exact_object_transport"]]){check("historical original triple "+a.key+"/"+rk,r&&eq(r["original_"+rk],a[ak]));check("historical canonical triple "+a.key+"/"+rk,r&&pinEq(canonicalPin(r["canonical_"+rk]),originalPin(a[ak])));}}
 check("67new335exports distinct from cache1and4",A.newly_checked_modules===67&&A.newly_checked_export_entries===335&&A.historical_cache_modules===1&&A.historical_cache_public_exports===4);
 check("unchanged historical compatibility scopes",A.historical_compatibility_modules_with_zero_mathematical_credit===2&&A.additional_historical_public_interfaces_with_zero_mathematical_credit===8);
 check("twelvefiniteblocks through6144",A.finite_checkpoint_blocks===12&&A.finite_certified_through===6144);
 check("unresolved global obligations remain false",A.actual196_resolved===false&&A.global_actual_first_hit_k1_resolved===false);
 check("original obsolete schema literal",A.schema==="p196.checkpoint162.native-acceptance-through007.v1"&&A.freeze.includes("015"));
 check("pending target count15 exports68",J.targets.length===15&&J.counts.targets===15&&J.counts.new_candidate_exports===68&&R.latest_original_candidates.length===15);
 for(const j of J.targets){const r=R.latest_original_candidates.find(x=>x.key===j.key);check("pending literal status and null object "+j.key,r&&r.module===j.module&&r.status===J.status&&j.expected_object===null);check("pending exact source andendpoint count "+j.key,r&&eq(r.source,j.source)&&r.new_mathematical_endpoint_count===j.new_mathematical_endpoint_count&&pinEq(canonicalPin(r.canonical_source),originalPin(j.source)));}
 check("originallatest stale016 label retained",J.status==="SOURCE_ONLY_CANDIDATES_PENDING_SERIAL_NATIVE016");
 check("originalhead conflicting63and313 preserved",commits.get(G.scope.original_head).message.includes("63")&&commits.get(G.scope.original_head).message.includes("313")&&R.original_count_conflict.commit_message.checked_pairs===63&&R.original_count_conflict.commit_message.newly_checked_exports===313&&R.original_count_conflict.complete_manifest_and_acceptance.accepted_pairs===68&&R.original_count_conflict.complete_manifest_and_acceptance.accepted_exports===339);
 check("prior frozen007 boundary preserved",R.prior_frozen_acceptance_boundary.includes("through007")&&R.prior_frozen_acceptance_boundary.includes("008")&&R.prior_frozen_acceptance_boundary.includes("010"));
 for(const needle of ["68","339","63","313","67","335","6144","014","016","185","10","234","229","007","015","017"])check("guideexplicitstatus "+needle,authored.guide.complete_utf8.includes(needle));
 function normalize(path){const stack=[];for(const p of path.split("/")){if(!p||p===".")continue;if(p===".."){if(!stack.length)throw Error("Link outside repository");stack.pop();}else stack.push(p);}return stack.join("/");}
 for(const doc of [authored.guide,authored.readme]){
  const directory=doc.path.split("/").slice(0,-1).join("/");
  for(const m of doc.complete_utf8.matchAll(/\[[^\]]*\]\(([^)]+)\)/g)){
   const href=m[1];if(/^(?:https?:|mailto:)/.test(href)||href.startsWith("#"))continue;
   const part=decodeURIComponent(href.split("#")[0]),path=normalize(directory+"/"+part),r=resolve(current,O.after_tree,path),fallback=r?.unresolved?leafByPath.get(path):null,actual=fallback||r;
   const exists=!!actual&&!actual.unresolved;check("current guide link "+doc.path+"->"+href,exists,{path});
   link_proofs.push({document:doc.path,href,path,entry:exists?tuple(actual):null,proof:exists?(fallback?"exact accepted prior typed path proof":"complete current raw tree traversal"):"unresolved"});
  }
 }
 check("guideoneglobalobligationledger",authored.guide.complete_utf8.includes("docs/OPEN_PROBLEMS.md")&&!/OPEN_PROBLEMS\.md/.test(authored.guide.path));
 check("sourceonlyactualgatesremainnull",["actual_candidate","Root_adoption","final_accounting","authority","native_acceptance"].every(k=>R[k]===null)&&O.actual_commit===null&&O.actual_trees_created===false);
 return {schema:"p196.main35.source-checks.v1",checks,failures,total:checks.length,passed:checks.length-failures.length,link_proofs,body_proofs,canonical_actual:null,python_or_native_executed:false,qualification:"Finite SOURCE static verification; historical original results are preserved without new native acceptance. No full repository census performed."};
}