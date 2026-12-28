(function verifyWhole(input,G){
 const checks=[];function ck(label,pass,evidence=null){checks.push({label,pass:!!pass,evidence});}
 const p=input.plan,nodes=new Map(p.nodes.map(n=>[n.path,n])),files=new Map(p.files.map(f=>[f.path,f]));
 const tuple=e=>[e.path,e.mode,e.type,e.sha];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const sorted=a=>a.map(tuple).sort((x,y)=>x[0].localeCompare(y[0]));
 ck("candidate.tree",input.candidate.tree.sha===p.root_after);
 ck("candidate.sole_parent",input.candidate.parents.length===1&&input.candidate.parents[0].sha===input.parent.sha);
 ck("parent.tree",input.parent.tree.sha===p.root_before);
 ck("file_set_unique",files.size===p.files.length);
 ck("node_set_unique",nodes.size===p.nodes.length);
 ck("scope.additive",p.overwrites===0&&p.deletions===0&&p.opaque_body_reads===0);
 ck("root_node",nodes.get("").before_sha===p.root_before&&nodes.get("").after_sha===p.root_after);
 for(const n of p.nodes){
   const old=new Map(n.before_entries.map(e=>[e.path,e])),after=new Map(n.after_entries.map(e=>[e.path,e]));
   if(n.before_sha)ck("before.hash."+n.path,G.treeHash(n.before_entries)===n.before_sha);
   else ck("new_directory.empty_before."+n.path,n.before_entries.length===0);
   ck("after.hash."+n.path,G.treeHash(n.after_entries)===n.after_sha);
   ck("readback.identity."+n.path,n.created_tree_readback?.sha===n.after_sha&&n.created_tree_readback?.truncated===false);
   ck("readback.complete_entries."+n.path,eq(sorted(n.after_entries),sorted(n.created_tree_readback.tree)));
   ck("readback.canonical."+n.path,G.treeHash(n.created_tree_readback.tree)===n.after_sha);
   ck("entries.unique."+n.path,after.size===n.after_entries.length&&old.size===n.before_entries.length);
   for(const[e,a]of after){
     const full=n.path?n.path+"/"+e:e,b=old.get(e),child=nodes.get(full),file=files.get(full);
     if(child){
       ck("child.expected."+full,a.mode==="040000"&&a.type==="tree"&&a.sha===child.after_sha);
       ck("child.old."+full,(b?.sha||null)===child.before_sha&&(!b||b.type==="tree"));
     }else if(file){
       ck("file.new_only."+full,!b);
       ck("file.exact."+full,a.mode===file.mode&&a.type==="blob"&&a.sha===file.pin.git_blob);
     }else ck("unlisted.preserved."+full,!!b&&eq(tuple(a),tuple(b)));
   }
   for(const[e,b]of old)ck("no_deletion."+n.path+"/"+e,after.has(e));
 }
 for(const[f,d]of files){
   const seg=f.split("/"),name=seg.pop(),node=nodes.get(seg.join("/"));
   ck("leaf.covered."+f,!!node&&node.after_entries.some(e=>e.path===name&&e.sha===d.pin.git_blob&&e.type==="blob"));
   ck("leaf.safe_path."+f,!f.startsWith("/")&&!f.split("/").some(s=>s===""||s==="."||s===".."));
 }
 const failed=checks.filter(c=>!c.pass);
 return {schema:"p196.upper-tail-native02-whole-checks.v1",status:failed.length?"FAIL":"PASS_COMPLETE_ADDITIVE_CANDIDATE",checks,summary:{passed:checks.length-failed.length,failed:failed.length,total:checks.length,ordinary_additions:p.files.filter(f=>f.kind==="ordinary").length,opaque_aliases:p.files.filter(f=>f.kind==="opaque_alias").length,original_graft_leaves:p.files.filter(f=>f.kind==="original_graft").length,total_additions:p.files.length,changed_nodes:p.nodes.length,overwrites:0,deletions:0},candidate:input.candidate.sha,tree:p.root_after,parent:input.parent.sha,refs:false,runtime:false,originals:false,opaque_body_reads:false,source_compiled:false};
})

