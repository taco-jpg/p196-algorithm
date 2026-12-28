function ReviewSeventhCanonicalAndCustody(E,I,H,G){
 const checks=[],ck=(id,ok,detail=null)=>checks.push({check:id,result:ok?"PASS":"FAIL",detail}),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const pe=(a,b)=>!!a&&!!b&&["git_blob","sha256","bytes"].every(k=>a[k]===b[k]);
 const t=k=>I.records[k].text,j=k=>JSON.parse(t(k)),pin=k=>I.records[k].pin,clean=x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha});
 const sort=xs=>xs.map(clean).sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const P=j("packet"),RT=j("runtime"),M=j("author_manifest"),C=j("author_custody"),WH=j("author_whole"),AH=j("author_handoff"),AP=j("author_publication"),RB=j("author_readbacks"),GA=j("root_graft_audit"),SA=j("root_source_admission");
 const bodyBySHA=new Map(Object.values(I.records).map(x=>[x.pin.git_blob,x.text]));
 for(const [sha,tr]of Object.entries(E.trees))ck("fresh_complete_tree:"+sha,tr.sha===sha&&tr.truncated===false&&new Set(tr.tree.map(x=>x.path)).size===tr.tree.length&&G.treeHash(tr.tree)===sha,{entries:tr.tree.length});
 function tree(sha){const x=E.trees[sha];if(!x)throw Error("missing complete tree "+sha);return x.tree;}
 function commit(sha,parent,treeSHA,label){const c=E.commits[sha];ck(label+":actual_commit",!!c&&c.sha===sha&&c.tree.sha===treeSHA&&c.parents.length===1&&c.parents[0].sha===parent,{sha,parent,tree:treeSHA});}
 commit(AH.candidate,P.fixed_parent,AH.tree,"candidate");
 const parent=E.commits[P.fixed_parent];ck("fixed_parent_tree",!!parent&&parent.tree.sha===P.fixed_parent_tree,{sha:P.fixed_parent,tree:P.fixed_parent_tree});
 const selected=[...P.members.map(x=>({path:x.path,mode:"100644",type:"blob",sha:x.pin.git_blob,pin:x.pin,kind:"ordinary"})),{path:P.checkpoint+"/PACKET.json",mode:"100644",type:"blob",sha:pin("packet").git_blob,pin:pin("packet"),kind:"ordinary"},...P.opaque_aliases.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.pin.git_blob,pin:x.pin,kind:"opaque_existing_alias"})),{path:P.original_graft.path,mode:"040000",type:"tree",sha:P.original_graft.tree,kind:"audited_existing_graft"}];
 ck("complete_candidate_addition_spec",selected.length===90&&selected.filter(x=>x.kind==="ordinary").length===88&&selected.filter(x=>x.kind==="opaque_existing_alias").length===1&&new Set(selected.map(x=>x.path)).size===selected.length,{ordinary:88,opaque_alias:1,graft:1});
 ck("selected_author_inventory_exact",eq(sort(selected),sort(WH.complete_publication.selected)),selected.length);
 function overlay(baseSHA,newSHA,spec,label){
  const trie={children:{}};for(const s of spec){let q=trie;const parts=s.path.split("/");for(let i=0;i<parts.length;i++){q.children[parts[i]]??={children:{}};q=q.children[parts[i]];if(i===parts.length-1){if(q.leaf||Object.keys(q.children).length)throw Error("overlapping selected path "+s.path);q.leaf=s;}}}
  const changed=[];let adds=0;
  function walk(path,oldSHA,nowSHA,node){
   const before=oldSHA?tree(oldSHA):[],after=tree(nowSHA),bm=new Map(before.map(x=>[x.path,x])),am=new Map(after.map(x=>[x.path,x])),expected=new Map(before.map(x=>[x.path,clean(x)])),touched=new Set();
   changed.push({path,before_sha:oldSHA,sha:nowSHA});
   for(const [name,ch]of Object.entries(node.children)){
    const b=bm.get(name),a=am.get(name),full=path?path+"/"+name:name;touched.add(name);
    if(ch.leaf){const s=ch.leaf;ck(label+":new_path_absent:"+full,!b,{prior:b?clean(b):null});ck(label+":selected_leaf:"+full,!!a&&a.sha===s.sha&&a.mode===s.mode&&a.type===s.type,{expected:clean({...s,path:name}),actual:a?clean(a):null});if(s.pin)ck(label+":selected_leaf_size:"+full,a?.size===s.pin.bytes,{expected:s.pin.bytes,actual:a?.size});expected.set(name,{path:name,mode:s.mode,type:s.type,sha:s.sha});adds++;}
    else{ck(label+":directory_type:"+full,(!b||(b.mode==="040000"&&b.type==="tree"))&&a?.mode==="040000"&&a?.type==="tree",{before:b?clean(b):null,after:a?clean(a):null});if(!a)throw Error("missing selected directory "+full);walk(full,b?.sha||null,a.sha,ch);expected.set(name,{path:name,mode:"040000",type:"tree",sha:a.sha});}
   }
   ck(label+":complete_expected_node:"+path,eq(sort([...expected.values()]),sort(after)),{before:oldSHA,after:nowSHA,entries:after.length});
   ck(label+":predicted_node_hash:"+path,G.treeHash([...expected.values()])===nowSHA,{sha:nowSHA});
   for(const b of before)if(!touched.has(b.path))ck(label+":unchanged_sibling:"+(path?path+"/":"")+b.path,eq(clean(b),am.has(b.path)?clean(am.get(b.path)):null),clean(b));
  }
  walk("",baseSHA,newSHA,trie);return{changed,adds};
 }
 const over=overlay(P.fixed_parent_tree,AH.tree,selected,"candidate");
 ck("fourteen_complete_changed_nodes",over.changed.length===14&&over.adds===90,{nodes:over.changed.length,additions:over.adds});
 ck("author_overlay_nodes_match_fresh",eq(over.changed.slice().sort((a,b)=>a.path.localeCompare(b.path)),WH.complete_publication.nodes.map(x=>({path:x.path,before_sha:x.before_sha,sha:x.sha})).sort((a,b)=>a.path.localeCompare(b.path))),{nodes:14});
 function resolve(root,path){let sha=root,entry=null;const parts=path.split("/");for(let i=0;i<parts.length;i++){entry=tree(sha).find(x=>x.path===parts[i]);if(!entry)throw Error("unresolved "+path);if(i<parts.length-1){if(entry.type!=="tree")throw Error("non-tree "+path);sha=entry.sha;}}return entry;}
 const wf=t("workflow"),sp=wf.match(/          sparse-checkout: \|\n((?:            \/.*\n)+)/);
 const selectors=sp[1].trimEnd().split("\n").map(x=>x.trim().slice(1));ck("physical_checkout_selectors_exact",eq(selectors,RT.entries.map(x=>x.path))&&selectors.length===107&&new Set(selectors).size===107,107);
 for(const e of RT.entries){const a=resolve(AH.tree,e.path);ck("fresh_runtime_leaf:"+e.path,a.mode==="100644"&&a.type==="blob"&&a.sha===e.pin.git_blob&&a.size===e.pin.bytes,{pin:e.pin,leaf:clean(a),size:a.size});ck("author_runtime_binding_matches_fresh:"+e.path,eq({...clean(a),path:e.path,size:a.size},WH.complete_checkout.leaves[e.path]),e.path);}
 const graft=resolve(AH.tree,P.original_graft.path);ck("explicit_374_file_graft_identity",graft.type==="tree"&&graft.mode==="040000"&&graft.sha===P.original_graft.tree&&GA.graft===graft.sha&&GA.file_count===374&&GA.canonical_nodes===34,graft);
 ck("graft_original_authority",pe(pin("root_graft_audit"),P.original_graft.audit)&&pe(pin("publication"),P.original_graft.publication)&&GA.status==="PASS"&&GA.checks.every(x=>x.pass===true)&&GA.check_count===418,418);
 const rr=GA.recursive;ck("saved_graft_recursive_metadata_complete",rr.sha===graft.sha&&rr.truncated===false&&new Set(rr.tree.map(x=>x.path)).size===rr.tree.length,rr.tree.length);
 const dirs=[{path:"",sha:graft.sha},...rr.tree.filter(x=>x.type==="tree")],ordinary=rr.tree.filter(x=>x.type==="blob");
 ck("saved_graft_exact_counts",dirs.length===34&&ordinary.length===374,{nodes:dirs.length,files:ordinary.length});
 for(const d of dirs){const prefix=d.path?d.path+"/":"",es=rr.tree.filter(x=>x.path.startsWith(prefix)&&!x.path.slice(prefix.length).includes("/")).map(x=>({...x,path:x.path.slice(prefix.length)}));ck("reused_graft_complete_canonical:"+d.path,G.treeHash(es)===d.sha,{sha:d.sha,entries:es.length});}
 for(const a of j("API").direct_source_aliases){const rel=a.origin_path.slice(P.original_graft.path.length+1),orig=ordinary.find(x=>x.path===rel),current=resolve(AH.tree,a.path);ck("source_alias_exact_original:"+a.path,a.origin_path.startsWith(P.original_graft.path+"/")&&orig?.sha===a.pin.git_blob&&orig?.size===a.pin.bytes&&current.sha===orig.sha&&current.size===orig.size,{origin:a.origin_path,pin:a.pin});}
 ck("complete_author_manifest_totals",M.payloads.length===91&&M.payload_count===91&&M.payload_bytes===12963829&&M.payloads.reduce((s,x)=>s+x.pin.bytes,0)===M.payload_bytes&&new Set(M.payloads.map(x=>x.pin.git_blob)).size===M.unique_blob_count,{payloads:M.payload_count,bytes:M.payload_bytes,unique:M.unique_blob_count});
 for(const x of M.payloads){const body=bodyBySHA.get(x.pin.git_blob);ck("independent_full_author_body:"+x.role,typeof body==="string"&&pe(G.textPin(body),x.pin),x.pin);const r=RB.records.find(r=>r.role===x.role&&r.path===x.path);ck("author_full_readback_entry:"+x.role,!!r&&pe(r.pin,x.pin)&&r.full_text_readback===true&&r.git_blob_match&&r.sha256_match&&r.bytes_match,x.pin);}
 ck("manifest_packet_exact_members",P.members.every(x=>M.payloads.some(y=>y.path===x.path&&y.role===x.role&&pe(x.pin,y.pin)))&&P.members.length===87,87);
 for(const[k,v]of Object.entries({packet:"packet",author:"author",whole:"author_whole",manifest:"author_manifest",readbacks:"author_readbacks"}))ck("custody_exact_binding:"+k,pe(C[k],pin(v)),C[k]);
 ck("custody_full_counts",C.payload_count===91&&C.payload_bytes===12963829&&C.all_complete_ordinary_text_bodies&&C.failed===0&&C.static_checks===1643&&C.canonical_checks===1985,{static:C.static_checks,canonical:C.canonical_checks});
 for(const [label,v]of [["manifest",M],["custody",C],["author_handoff",AH],["author_whole",WH]])ck("closure_candidate_exact:"+label,v.candidate===AH.candidate&&v.tree===AH.tree&&(v.parent||v.sole_parent)===P.fixed_parent&&v.parent_tree===P.fixed_parent_tree,{candidate:v.candidate,tree:v.tree});
 ck("no_theorem_or_runtime_credit",C.new_source_compiled===false&&C.actual_native_result===null&&AH.current_native_run===null&&AH.current_native_result===null&&AH.source_compiled===false&&AH.new_kernel_modules===0&&AH.new_kernel_endpoints===0,null);
 ck("author_original_guards",AH.original_guard.original_status==="CONSUMED_FOREVER"&&eq(AH.original_guard.originals,[18032320775,18030739550])&&AH.original_guard.collector_ownlog==="CONSUMED_FOREVER"&&AH.original_guard.producer_ownlog==="UNREQUESTED_UNNECESSARY",AH.original_guard.originals);
 commit(AH.detached.commit,AH.candidate,AH.detached.tree,"author_detached");
 const ds=AP.selected.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha,pin:x.pin,kind:"ordinary"})),expectedNames=["WHOLE_VERIFY.js","WHOLE_CANDIDATE.json","AUTHOR_REVIEW.json","FULL_READBACKS.json","FULL_MANIFEST.json","CUSTODY.json"];
 ck("detached_exact_six_evidence_files",ds.length===6&&eq(ds.map(x=>x.path.split("/").at(-1)),expectedNames)&&ds.every(x=>x.path.startsWith(P.checkpoint+"/")&&x.mode==="100644"&&x.type==="blob"),ds.map(x=>x.path));
 for(const x of ds){const b=bodyBySHA.get(x.sha);ck("detached_full_evidence_body:"+x.path,typeof b==="string"&&pe(G.textPin(b),x.pin),x.pin);}
 const dc=overlay(AH.tree,AH.detached.tree,ds,"author_detached");
 ck("detached_four_complete_changed_nodes",dc.changed.length===4&&dc.adds===6,{nodes:dc.changed.length,additions:dc.adds});
 ck("detached_selected_execution_preserved",resolve(AH.detached.tree,P.workflow).sha===pin("workflow").git_blob&&resolve(AH.detached.tree,j("outer").wrapper.path).sha===pin("wrapper").git_blob,{candidate:AH.candidate});
 return {schema:"p196.e8.seventh-native01-independent-canonical-custody-checks.v1",status:checks.every(x=>x.result==="PASS")?"PASS":"FAIL",check_count:checks.length,failed_count:checks.filter(x=>x.result!=="PASS").length,checks,scope:{fresh_complete_tree_metadata:Object.keys(E.trees).length,candidate_changed_nodes:over.changed.length,candidate_ordinary_additions:88,opaque_alias:1,exact_original_graft_files:374,source_graft_prior_checks_reused:418,runtime_paths:107,author_full_payloads:91,author_full_bytes:12963829,opaque_body_reads:0,original_requests:0,LOCAL_GETs:0,runtime:0,refs:0}};
}
