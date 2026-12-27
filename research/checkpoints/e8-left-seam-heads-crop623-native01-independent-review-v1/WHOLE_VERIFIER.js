async function verifyLeftNativeWhole(){
 const H=eval(load("n2_HSource")),G=eval(load("n2_GSource")),getTree=eval("("+load("n2_GetTree")+")");
 const p=load("lnp_packet").value,c=load("lnp_custody").value,s=c.subject,current=load("lnp_CandidateMetadata"),parent=load("lnp_ParentMetadata");
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const check=(id,pass,evidence={})=>checks.push({id,result:pass?"PASS":"FAIL",evidence});
 check("commit:subject",current.sha===s.candidate&&current.tree.sha===s.tree&&current.parents.length===1&&current.parents[0].sha===s.sole_parent,{candidate:current.sha,tree:current.tree.sha,parents:current.parents.map(x=>x.sha)});
 check("commit:fixed-parent",parent.sha===s.sole_parent&&parent.tree.sha===s.parent_tree);
 check("packet:noncircular-candidate-binding",p.candidate_commit===null&&p.candidate_tree===null&&p.candidate_identity_bound_in_detached_author_and_whole_receipts===true);
 const expected=new Map(p.members.map(x=>[x.path,{pin:x.pin,mode:"100644",type:"blob",opaque:x.kind==="EXISTING_OPAQUE_BLOB_ALIAS",role:x.role}]));
 const packetPath=load("lnp_manifest").value.primary_payloads.find(x=>x.role==="packet"&&x.pin.git_blob===load("lnp_packet").pin.git_blob).path;
 expected.set(packetPath,{pin:load("lnp_packet").pin,mode:"100644",type:"blob",opaque:false,role:"source_packet"});
 check("overlay:exact-65-distinct",expected.size===65&&p.members.length===64);
 const actual=[],nodes=[],unlisted=[],overwrites=[],deletions=[];
 async function diff(oldSha,newSha,path){
  if(oldSha===newSha)return;
  const before=oldSha?await getTree(oldSha):null,after=await getTree(newSha);
  nodes.push({path,before_sha:oldSha,after_sha:newSha,before_complete_metadata:before,current_complete_metadata:after});
  const old=new Map((before?.tree||[]).map(e=>[e.path,e])),now=new Map(after.tree.map(e=>[e.path,e]));
  for(const [name,e] of old)if(!now.has(name)){deletions.push(path?path+"/"+name:name);}
  for(const [name,e] of now){
   const full=path?path+"/"+name:name,prev=old.get(name);
   if(prev&&prev.sha===e.sha&&prev.mode===e.mode&&prev.type===e.type)continue;
   if(e.type==="tree"&&(!prev||prev.type==="tree")){await diff(prev?.sha||null,e.sha,full);continue;}
   if(prev){overwrites.push({path:full,before:prev,current:e});continue;}
   const exp=expected.get(full);
   if(!exp)unlisted.push(full);
   actual.push({path:full,entry:e,expected:exp||null});
   check("overlay:added-leaf:"+full,!!exp&&e.type===exp.type&&e.mode===exp.mode&&e.sha===exp.pin.git_blob&&e.size===exp.pin.bytes,{entry:e,expected:exp});
  }
 }
 await diff(s.parent_tree,s.tree,"");
 check("overlay:no-deletions",deletions.length===0,{deletions});
 check("overlay:no-overwrites",overwrites.length===0,{overwrites});
 check("overlay:no-unlisted",unlisted.length===0,{unlisted});
 check("overlay:all-paths",eq(actual.map(x=>x.path).sort(),[...expected.keys()].sort()),{count:actual.length});
 check("overlay:exact17nodes",nodes.length===17);
 const declared=load("lnp_whole").value.complete_changed_nodes;
 check("overlay:author-node-metadata",eq(nodes.map(x=>({path:x.path,before:x.before_sha,after:x.after_sha})).sort((a,b)=>a.path.localeCompare(b.path)),declared.map(x=>({path:x.path,before:x.before_sha,after:x.after_sha})).sort((a,b)=>a.path.localeCompare(b.path))));
 for(const x of actual)if(x.expected&&!x.expected.opaque){
  const body=load("n2_Blobs")[x.entry.sha];check("overlay:ordinary-full-body:"+x.path,!!body&&G.textPin(body.text).git_blob===x.entry.sha&&G.textPin(body.text).sha256===x.expected.pin.sha256);
 }
 const lines=load("lnp_workflow").text.split("\n"),start=lines.findIndex(x=>x.trim()==="sparse-checkout: |")+1,paths=[];
 for(let i=start;i<lines.length&&lines[i].startsWith("            ");i++){const t=lines[i].trim();if(t)paths.push(t.slice(1));}
 const d=load("lnp_CheckoutDescriptor");check("checkout:exact87paths",paths.length===87&&new Set(paths).size===87&&eq([...paths].sort(),d.paths.map(x=>x.path).sort()));
 const resolutions=[];
 async function resolve(root,path){
  const parts=path.split("/");let tree=root;
  for(let i=0;i<parts.length;i++){
   const meta=await getTree(tree),entry=meta.tree.find(x=>x.path===parts[i]);
   if(!entry)return null;
   if(i===parts.length-1)return entry;
   if(entry.type!=="tree")return null;tree=entry.sha;
  }
 }
 for(let i=0;i<d.paths.length;i+=3){
  const batch=d.paths.slice(i,i+3),results=await Promise.allSettled(batch.map(x=>resolve(s.tree,x.path)));
  for(let j=0;j<results.length;j++){
   if(results[j].status!=="fulfilled")throw results[j].reason;
   const x=batch[j],e=results[j].value;resolutions.push({path:x.path,entry:e,expected:x});
   check("checkout:leaf:"+x.path,!!e&&e.sha===x.sha&&e.type===x.type&&e.mode===x.mode&&(!x.pin||e.size===x.pin.bytes),{actual:e,expected:x});
   if(!expected.has(x.path)){
    const pe=await resolve(s.parent_tree,x.path);
    check("checkout:inherited:"+x.path,!!pe&&pe.sha===e.sha&&pe.type===e.type&&pe.mode===e.mode,{parent:pe});
   }
  }
 }
 const allNodes=load("n2_Trees")||{};
 return{schema:"e8-left-seam-heads-native01-independent-whole-candidate-checks-v1",status:checks.every(x=>x.result==="PASS")?"PASS":"BLOCKED",subject:s,complete_candidate_commit:current,complete_parent_commit:parent,checks,check_count:checks.length,failures:checks.filter(x=>x.result!=="PASS"),complete_changed_nodes:nodes,additions:actual,runtime_checkout:resolutions,complete_fresh_tree_metadata:allNodes,counts:{additions:actual.length,changed_nodes:nodes.length,checkout:resolutions.length,metadata_nodes:Object.keys(allNodes).length},actions:{original_acquisitions:0,opaque_body_reads:0,local_source_remote_gets:0,runtime_calls:0,ref_writes:0}};
}
