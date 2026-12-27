function buildGitTrees(rows,H){
  const root={entries:{}};
  for(const row of rows){const parts=row.path.split("/");let d=root;for(const part of parts.slice(0,-1)){d.entries[part]??={tree:{entries:{}}};if(!d.entries[part].tree)throw Error("Path type conflict");d=d.entries[part].tree;}const name=parts.at(-1);if(d.entries[name])throw Error("Duplicate path");d.entries[name]={blob:row.git_blob,mode:row.mode||"100644"};}
  const dirs={};
  function emit(d,path){
    const entries=Object.entries(d.entries).map(([name,v])=>v.tree?{name,mode:"40000",type:"tree",sha:emit(v.tree,path?path+"/"+name:name)}:{name,mode:v.mode,type:"blob",sha:v.blob});
    entries.sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
    const bytes=[];for(const e of entries){bytes.push(...H.utf8Bytes(e.mode+" "+e.name+"\0"));for(let i=0;i<40;i+=2)bytes.push(parseInt(e.sha.slice(i,i+2),16));}
    const sha=H.sha1Bytes([...H.utf8Bytes("tree "+bytes.length+"\0"),...bytes]);dirs[path]={sha,entries};return sha;
  }
  const sha=emit(root,"");return{owned_tree:sha,directories:dirs};
}
