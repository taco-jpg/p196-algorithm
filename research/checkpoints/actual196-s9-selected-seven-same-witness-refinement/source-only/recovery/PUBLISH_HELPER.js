async function(rows,message,label){
 const p="recovery162:",D=eval("("+load(p+"Decode")+")"),hm={exports:{}};new Function("module",load(p+"HashHelper"))(hm);const{H}=hm.exports;
 if(load(p+"PublicationMode")!=="DETACHED_DURING_EXTERNAL_BRANCH_RETIREMENT")throw Error("detached publication required");
 if(load(p+"Published:"+label))throw Error("label already published");
 const parent=load(p+"OwnedHead"),base=load(p+"OwnedTree"),entries=[];
 for(const row of rows){const pin=H(row.content);const r=D(await tools.mcp__codex_apps__github_create_blob({repository_full_name:"taco-jpg/p196-algorithm",content:row.content,encoding:"utf-8"}));if(r.sha!==pin.git_blob)throw Error("blob mismatch "+row.path);entries.push({path:row.path,mode:"100644",type:"blob",sha:r.sha});store(p+"BlobProgress:"+label,{parent,base,entries});}
 const tree=D(await tools.mcp__codex_apps__github_create_tree({repository_full_name:"taco-jpg/p196-algorithm",base_tree_sha:base,tree_elements:entries}));store(p+"TreeProgress:"+label,{parent,tree:tree.sha,entries});
 const commit=D(await tools.mcp__codex_apps__github_create_commit({repository_full_name:"taco-jpg/p196-algorithm",parent_sha:parent,tree_sha:tree.sha,message}));
 const receipt={commit:commit.sha,parent,tree:tree.sha,files:entries};store(p+"Published:"+label,receipt);store(p+"OwnedHead",commit.sha);store(p+"OwnedTree",tree.sha);
 const returned=[];
 for(let off=0;off<rows.length;off+=8){const part=rows.slice(off,off+8),rs=await Promise.allSettled(part.map(row=>tools.mcp__codex_apps__github_fetch_file({repository_full_name:"taco-jpg/p196-algorithm",ref:commit.sha,path:row.path,encoding:"utf-8"})));
  for(let i=0;i<rs.length;i++){if(rs[i].status!=="fulfilled")throw rs[i].reason;const r=D(rs[i].value),row=part[i],pin=H(row.content);if(r.sha!==pin.git_blob||r.content!==row.content||r.git_lfs_pointer)throw Error("whole readback mismatch "+row.path);returned.push({path:row.path,...pin,whole:true});}store(p+"Readback:"+label,returned);
 }
 return{commit:commit.sha,parent,tree:tree.sha,whole_files:returned.length};
}