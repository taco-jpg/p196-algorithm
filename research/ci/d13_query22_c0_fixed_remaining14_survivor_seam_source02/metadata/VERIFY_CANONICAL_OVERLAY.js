async function verifyOverlay(before,after,rows,L,S,H){
 const trie={children:{}};
 for(const p of rows){let n=trie;for(const q of p.path.split("/"))n=n.children[q]||(n.children[q]={children:{}});n.row=p;}
 const un=eval("("+L("p196_unwrap_helper")+")"),cache=L("p196_git_tree_cache")||{},checks=[],dirs=[],leaves=[],failures=[];
 function ck(label,pass){checks.push({label,pass:!!pass});if(!pass)failures.push({label});}
 function hash(entries){
   const es=entries.map(x=>({...x,key:H.utf8(x.path+(x.type==="tree"?"/":""))}));
   es.sort((a,b)=>{for(let i=0;i<Math.min(a.key.length,b.key.length);i++)if(a.key[i]!==b.key[i])return a.key[i]-b.key[i];return a.key.length-b.key.length;});
   const body=[];for(const x of es){body.push(...H.utf8((x.mode==="040000"?"40000":x.mode)+" "+x.path+"\0"));for(let k=0;k<40;k+=2)body.push(parseInt(x.sha.slice(k,k+2),16));}
   return H.sha1Bytes([...H.utf8("tree "+body.length+"\0"),...body]);
 }
 async function get(sha){if(!sha)return {tree:[]};if(cache[sha])return cache[sha];
   const raw=await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/"+sha});S("r14:overlay-tree-response:"+sha,raw);const r=un(raw);if(typeof r.content!=="string")throw Error("Tree metadata missing "+sha);const j=JSON.parse(r.content);if(j.truncated||j.sha!==sha||!Array.isArray(j.tree))throw Error("Tree metadata incomplete "+sha);cache[sha]=j;S("p196_git_tree_cache",cache);return j;
 }
 let queue=[{old:before,nu:after,node:trie,path:""}];
 while(queue.length){const batch=queue.splice(0,6),next=[];
   const rs=await Promise.allSettled(batch.map(async j=>{
     const [o,n]=await Promise.all([get(j.old),get(j.nu)]);if(j.old)ck("canonical-before:"+j.path,hash(o.tree)===j.old);ck("canonical-after:"+j.path,hash(n.tree)===j.nu);
     const om=new Map(o.tree.map(x=>[x.path,x])),nm=new Map(n.tree.map(x=>[x.path,x])),names=[...new Set([...om.keys(),...Object.keys(j.node.children)])].sort();
     ck("exact-child-name-set:"+j.path,JSON.stringify([...nm.keys()].sort())===JSON.stringify(names));
     for(const name of names){const a=om.get(name),b=nm.get(name),t=j.node.children[name],path=j.path+name;
       if(!t){ck("unchanged-inherited:"+path,!!a&&!!b&&a.mode===b.mode&&a.type===b.type&&a.sha===b.sha);continue;}
       if(t.row){const e=t.row;ck("exact-overlay-leaf:"+path,!!b&&b.type==="blob"&&b.mode==="100644"&&b.sha===e.blob&&b.size===e.bytes);leaves.push({path,blob:b?.sha,bytes:b?.size,mode:b?.mode});}
       else{ck("overlay-directory:"+path,!!b&&b.type==="tree"&&(!a||a.type==="tree"));if(b?.type==="tree")next.push({old:a?.sha||null,nu:b.sha,node:t,path:path+"/"});}
     }
     dirs.push({path:j.path||"/",before:j.old,after:j.nu,old_entries:o.tree.length,current_entries:n.tree.length});
   }));for(const r of rs)if(r.status==="rejected")throw r.reason;queue.push(...next);
 }
 const doc={schema:"p196.exact-canonical-tree-overlay.v1",status:failures.length?"FAIL":"PASS",before,after,checks:checks.length,changed_directories:dirs.length,overlay_paths:rows.length,verified_overlay_paths:leaves.length,rows:checks,failures,directories:dirs,leaves,qualification:"Complete nonrecursive tree objects were authenticated canonically at every changed directory. All untouched entries retain their exact mode/type/SHA, including inherited repository paths outside the registered FILE_TABLE catalog.",original_body_reads:0,native_actions:0,ref_actions:0};
 S("r14:latest_overlay_result",doc);return doc;
}