async function checkpointAtomic(label){
 function un(r){while(r?.structuredContent)r=r.structuredContent;return r;}
 const s=load("p196_cloud_state_working"),prior=load("p196_checkpoint_current_info"),now=new Date().toISOString();
 const serial=(s.atomic_checkpoint_serial||0)+1,path="D13_STATE_"+now.replace(/[-:.]/g,"")+"_"+serial+".json";
 s.previous_checkpoint={...prior,path:s.continuation_state_path};s.atomic_checkpoint_serial=serial;s.continuation_state_path=path;s.authoritative_as_of=now;
 store("p196_cloud_state_working",s);const raw=JSON.stringify(s,null,2)+"\n",H=eval("("+load("p196_hash_utf8_function")+")");
 store("p196_atomic_checkpoint_state_text",raw);store("p196_atomic_checkpoint_inflight",{status:"PUBLICATION_ENTERED",path,identity:H(raw),prior});
 const out=un(await tools.mcp__codex_apps__github_create_file({repository_full_name:"taco-jpg/p196-algorithm",branch:"research/d13-verified-research-archive",path,message:label,content:raw}));
 store("p196_atomic_checkpoint_publication_response",out);if(!out.commit_sha)throw Error("Atomic checkpoint requires inspection: "+JSON.stringify(out));
 let c=un(await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/commits/"+out.commit_sha}));c=typeof c.content==="string"?JSON.parse(c.content):c;
 if(c.sha!==out.commit_sha)throw Error("Atomic checkpoint commit mismatch");
 let t=un(await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/"+c.tree.sha}));t=typeof t.content==="string"?JSON.parse(t.content):t;
 const row=t.tree?.find(x=>x.path===path);if(!row?.sha||row.type!=="blob")throw Error("Atomic checkpoint path missing");
 const b=un(await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:row.sha}));if(b.content!==raw)throw Error("Atomic checkpoint raw mismatch");
 const cp={commit:c.sha,tree:c.tree.sha,state:row.sha},pin={blob:row.sha,...H(raw)};store("p196_checkpoint_current_info",cp);store("p196_checkpoint_current_readback",{...cp,exact:true});store("p196_checkpoint_last_state_text",raw);store("p196_atomic_checkpoint_inflight",{status:"VERIFIED",path,pin,checkpoint:cp});
 return{...cp,path,pin,exact:true};
}