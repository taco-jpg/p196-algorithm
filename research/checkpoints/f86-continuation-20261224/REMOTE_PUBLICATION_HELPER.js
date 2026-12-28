(async function(spec,bodies,key,known=[]){
 if(load("root177_ensure_leases_code"))await eval(load("root177_ensure_leases_code"))();
 const H=eval(load("root_pub_helper_code")),F=eval("(()=>{"+load("root176_remote_hash_code")+";return {fingerprint};})()");
 const manifest=Object.fromEntries(Object.entries(bodies).map(([p,b])=>[p,F.fingerprint(b)]));
 let journal=load(key+"_journal")||{spec,manifest,steps:[]};store(key+"_bodies",bodies);store(key+"_manifest",manifest);
 const seen=new Set([...known,...journal.steps.filter(x=>x.operation==="blob").map(x=>x.sha)]);
 for(const[path,b]of Object.entries(bodies)){const f=manifest[path];if(seen.has(f.git_blob_sha1))continue;
 const r=H.unwrap(await tools.mcp__codex_apps__github_create_blob({repository_full_name:H.repository,content:b,encoding:"utf-8"}));
 if(r.sha!==f.git_blob_sha1)throw Error("Blob identity "+path);seen.add(r.sha);journal.steps.push({operation:"blob",path,sha:r.sha});store(key+"_journal",journal);}
 if(!journal.tree){const r=H.unwrap(await tools.mcp__codex_apps__github_create_tree({repository_full_name:H.repository,base_tree_sha:spec.base_tree,tree_elements:Object.entries(manifest).map(([p,f])=>({path:spec.root+"/"+p,mode:f.mode,type:"blob",sha:f.git_blob_sha1}))}));if(!r.sha)throw Error("Tree create");journal.tree=r.sha;store(key+"_journal",journal);}
 if(!journal.commit){const r=H.unwrap(await tools.mcp__codex_apps__github_create_commit({repository_full_name:H.repository,message:spec.message,parent_sha:spec.parent,additional_parent_shas:spec.additional_parents||[],tree_sha:journal.tree}));if(!r.sha)throw Error("Commit create");journal.commit=r.sha;store(key+"_journal",journal);}
 const result={...spec,commit:journal.commit,tree:journal.tree};store(key+"_unverified",result);
 const raw=spec.flat_update?await H.verifyFlatUpdateDelta(result,manifest):await H.verifyDelta(result,manifest);store(key+"_raw",raw);
 let reads=load(key+"_reads")||[];const done=new Set(reads.map(x=>x.path));
 const list=Object.entries(bodies).filter(([p])=>!done.has(p));
 for(let i=0;i<list.length;i+=6){const rs=await Promise.allSettled(list.slice(i,i+6).map(async([p,b])=>{const r=H.unwrap(await tools.mcp__codex_apps__github_fetch_file({repository_full_name:H.repository,ref:result.commit,path:result.root+"/"+p,encoding:"utf-8"}));if(r.content!==b||r.sha!==manifest[p].git_blob_sha1)throw Error("Whole readback "+p);return {path:p,...manifest[p],whole_body_exact:true};}));for(const r of rs){if(r.status!=="fulfilled")throw r.reason;reads.push(r.value);}store(key+"_reads",reads);}
 const out={...result,verified:true,raw,whole_files:reads.length,files:manifest,execution_transport:"remote_tools_without_executor"};store(key,out);return {commit:out.commit,tree:out.tree,root:out.root,whole_files:out.whole_files};
})
