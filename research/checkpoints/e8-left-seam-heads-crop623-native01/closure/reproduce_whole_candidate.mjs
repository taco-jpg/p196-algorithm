async function auditLeftNativeCandidate(config, subject, files, prefix) {
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource")),tr=eval("("+load("pg_sixth03_tree_fn")+")"),read=eval("("+load("pg_seven_eight_read_fn")+")");
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)), checks=[], C=(label,pass,details={})=>checks.push({label,pass:!!pass,...details});
 const repo=config.repository, url="https://api.github.com/repos/"+repo+"/git/commits/";
 const cr=await Promise.allSettled([tools.mcp__codex_apps__github_fetch({url:url+subject.commit}),tools.mcp__codex_apps__github_fetch({url:url+config.parent})]);
 if(cr.some(x=>x.status!=="fulfilled"))throw Error("commit read failed");
 const current=H.unwrap(cr[0].value),parent=H.unwrap(cr[1].value);
 C("candidate-complete-commit",current.sha===subject.commit&&current.tree.sha===subject.tree&&current.parents.length===1&&current.parents[0].sha===config.parent,{commit:current.sha,tree:current.tree.sha,parent:current.parents.map(x=>x.sha)});
 C("parent-complete-commit",parent.sha===config.parent&&parent.tree.sha===config.parent_tree);
 const wanted=new Map(files.map(x=>[x.path,x])),found=[],nodes=[],newDirectories=[];
 C("unique-file-paths",wanted.size===files.length);
 async function pair(path,beforeSha,afterSha){
  const rows=await Promise.allSettled([beforeSha?tr(beforeSha,true):Promise.resolve(null),tr(afterSha,true)]);
  if(rows.some(x=>x.status!=="fulfilled"))throw Error("tree read failed "+path);
  const b=rows[0].value,a=rows[1].value;
  C("complete-current-node:"+path,a.sha===afterSha&&!a.truncated&&G.treeHash(a.tree)===afterSha);
  C("complete-parent-node:"+path,b?b.sha===beforeSha&&!b.truncated&&G.treeHash(b.tree)===beforeSha:true);
  nodes.push({path,before_sha:beforeSha,after_sha:afterSha,before_complete_metadata:b,current_complete_metadata:a});
  if(!b&&path)newDirectories.push(path);
  const bm=new Map((b?.tree||[]).map(e=>[e.path,e])),am=new Map(a.tree.map(e=>[e.path,e]));
  for(const [name,e]of bm){const x=am.get(name),p=path?path+"/"+name:name;C("no-deletion:"+p,!!x);if(!x)continue;
   if(e.type==="tree"&&x.type==="tree"&&e.sha!==x.sha){C("directory-mode-preserved:"+p,e.mode===x.mode);await pair(p,e.sha,x.sha);}
   else C("inherited-entry-exact:"+p,e.sha===x.sha&&e.type===x.type&&e.mode===x.mode,{sha:x.sha});
  }
  for(const [name,e]of am){if(bm.has(name))continue;const p=path?path+"/"+name:name;
   if(e.type==="tree"){C("new-directory-mode:"+p,e.mode==="040000");await pair(p,null,e.sha);}
   else{const f=wanted.get(p);C("listed-addition:"+p,!!f&&e.type==="blob"&&e.mode==="100644"&&e.sha===f.pin.git_blob&&e.size===f.pin.bytes,{sha:e.sha,bytes:e.size});found.push({path:p,entry:e,expected:f?.pin,opaque:!!f?.opaque});}
  }
 }
 await pair("",config.parent_tree,subject.tree);
 C("complete-addition-set",eq(found.map(x=>x.path).sort(),files.map(x=>x.path).sort()));
 C("65-additions64-text1opaque",found.length===65&&files.filter(x=>!x.opaque).length===64&&files.filter(x=>x.opaque).length===1);
 const ordinary=files.filter(f=>!f.opaque),readbacks=[];
 for(let at=0;at<ordinary.length;at+=8){const batch=ordinary.slice(at,at+8),rs=await Promise.allSettled(batch.map(async f=>{const a=await read(f.pin.git_blob,"LEFT candidate whole readback "+f.role,true);return {role:f.role,path:f.path,pin:a.pin,expected:f.pin,exact:eq(a.pin,f.pin),full_text_readback:true};}));for(let i=0;i<rs.length;i++){if(rs[i].status!=="fulfilled")throw Error("readback "+batch[i].path+": "+String(rs[i].reason));const r=rs[i].value;readbacks.push(r);C("full-current-text-readback:"+r.path,r.exact,{pin:r.pin});}}
 const bind=eval("("+load(prefix+"path_binding_fn")+")"),runtime=load(prefix+"runtime_bindings_obj");
 const checkout=await bind(subject.tree,runtime.paths.map(x=>x.path));C("current87runtime-count",checkout.path_count===87&&checkout.missing===0);
 const expectedRuntime=new Map(runtime.paths.map(x=>[x.path,x]));
 for(const p of checkout.paths){const e=expectedRuntime.get(p.path);C("current-checkout-consumer:"+p.path,p.exists&&p.entry.sha===e.sha&&p.entry.type==="blob"&&p.entry.mode==="100644"&&(!e.pin||p.entry.size===e.pin.bytes),{sha:p.entry.sha,bytes:p.entry.size});}
 for(const n of checkout.nodes)C("complete-current-checkout-node:"+n.path,n.sha===n.complete_metadata.sha&&!n.complete_metadata.truncated&&G.treeHash(n.complete_metadata.tree)===n.sha);
 const opaque=files.find(f=>f.opaque),origin=load(prefix+"parent_input_bindings_obj").paths.find(x=>x.path===opaque.origin_path);
 C("opaque-alias-exact-existing-origin",origin.exists&&origin.entry.sha===opaque.pin.git_blob&&origin.entry.size===opaque.pin.bytes&&opaque.pin.git_blob===config.source_bundle.git_blob);
 C("actual-original-subtree-unchanged",nodes.find(x=>x.path==="")?.current_complete_metadata.tree.find(x=>x.path==="reports")?.sha===nodes.find(x=>x.path==="")?.before_complete_metadata.tree.find(x=>x.path==="reports")?.sha);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.e8-left-seam-heads-native01-complete-whole-candidate-review.v1",status:failed.length?"FAIL":"PASS_COMPLETE_CANDIDATE_AND_CHECKOUT",subject:{candidate:subject.commit,tree:subject.tree,parent:config.parent,parent_tree:config.parent_tree,packet:load(prefix+"packet").pin},complete_current_commit:current,complete_parent_commit:parent,checks,check_count:checks.length,failures:failed,complete_changed_nodes:nodes,additions:found,new_directories:newDirectories,ordinary_text_readbacks:readbacks,runtime_checkout:checkout,additive_paths:found.length,changed_nodes:nodes.length,ordinary_text_files:ordinary.length,opaque_aliases:1,opaque_body_reads:0,overwrites:0,deletions:0,unlisted_changes:0,original_acquisitions:0,runtime_actions:0,ref_writes:0};
}
