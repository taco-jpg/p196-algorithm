async function bindParentCatalog(L,S,H){
 const cfg=L("r14:config"),expected=new Map(L("r14:parent_catalog").rows.map(x=>[x.path,x])),root={children:{},count:0};
 for(const [path,row]of expected){let n=root;n.count++;for(const part of path.split("/")){n=n.children[part]||(n.children[part]={children:{},count:0});n.count++;}n.row=row;}
 const un=eval("("+L("p196_unwrap_helper")+")"),cache=L("p196_git_tree_cache")||{},seen=[],failures=[],unregistered=[],requests=[];
 async function get(sha,recursive){
   const key="r14:parent_tree_metadata:"+sha+":"+(recursive?"r":"n");
   let doc=L(key);if(doc)return doc;
   if(!recursive&&cache[sha])return cache[sha];
   const response=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/"+sha+(recursive?"?recursive=1":"")});
   S(key+":first_response",response);const r=un(response);
   if(typeof r?.content!=="string"){S("r14:metadata_error",{key,response});throw Error("Missing tree metadata "+key);}
   doc=JSON.parse(r.content);if(doc.truncated||!Array.isArray(doc.tree)||doc.sha!==sha)throw Error("Incomplete tree metadata "+sha);
   S(key,doc);if(!recursive){cache[sha]=doc;S("p196_git_tree_cache",cache);}requests.push({sha,recursive,entries:doc.tree.length});return doc;
 }
 let queue=[{sha:cfg.parent_tree,prefix:"",node:root}];
 while(queue.length){
   const batch=queue.splice(0,6),next=[];
   const rs=await Promise.allSettled(batch.map(async j=>{
     const rec=j.node.count<=450,d=await get(j.sha,rec);
     if(rec){
       const actual=new Map(d.tree.filter(x=>x.type!=="tree").map(x=>[j.prefix+x.path,x])),want=[];
       const collect=(n,p)=>{if(n.row)want.push(n.row);for(const[k,c]of Object.entries(n.children))collect(c,p+k+"/");};collect(j.node,j.prefix);
       const w=new Set(want.map(x=>x.path));
       for(const e of want){const a=actual.get(e.path);if(!a||a.type!=="blob"||a.sha!==e.blob||a.size!==e.bytes)failures.push({path:e.path,error:"leaf mismatch",expected:e,actual:a});else seen.push({path:e.path,blob:a.sha,bytes:a.size,mode:a.mode,type:a.type});}
       for(const[p,a]of actual)if(!w.has(p))unregistered.push({path:p,scope:"outside registered catalog",actual:a});
     }else{
       const actual=new Map(d.tree.map(x=>[x.path,x]));
       for(const[name,n]of Object.entries(j.node.children)){const a=actual.get(name),path=j.prefix+name;if(!a){failures.push({path,error:"missing child"});continue;}
         if(n.row){if(a.type!=="blob"||a.sha!==n.row.blob||a.size!==n.row.bytes)failures.push({path,error:"direct leaf mismatch",actual:a,expected:n.row});else seen.push({path,blob:a.sha,bytes:a.size,mode:a.mode,type:a.type});}
         else if(a.type==="tree")next.push({sha:a.sha,prefix:path+"/",node:n});else failures.push({path,error:"expected directory",actual:a});
       }
       for(const[name,a]of actual)if(!j.node.children[name])unregistered.push({path:j.prefix+name,scope:"outside registered catalog",actual:a});
     }
   }));
   for(const r of rs)if(r.status==="rejected")throw r.reason;
   queue.push(...next);S("r14:parent_catalog_progress",{seen:seen.length,remaining_subtrees:queue.length,requests:requests.length,failures:failures.length});
 }
 const result={schema:"p196.registered-parent-catalog-readback.v1",status:failures.length?"FAIL":"PASS",commit:cfg.parent,tree:cfg.parent_tree,expected_paths:expected.size,seen_paths:seen.length,metadata_requests:requests.length,requests,files:seen,failures,unregistered_parent_entries:unregistered,qualification:"This is an exact registered-path catalog, not an exhaustive repository file list. Unregistered inherited paths remain preserved by base-tree construction and the separate canonical overlay comparison.",body_reads:0,original_actions:0};
 S("r14:parent_catalog_readback",result);return {status:result.status,paths:seen.length,requests:requests.length,failures:failures.slice(0,20)};
}