function computeGitTree(rows,H){
 const root={files:Object.create(null),dirs:Object.create(null)};
 for(const row of rows){
  const parts=row.path.split("/");if(parts.some(x=>!x||x==="."||x===".."))throw Error("invalid tree path");
  let n=root;for(const p of parts.slice(0,-1))n=n.dirs[p]||(n.dirs[p]={files:Object.create(null),dirs:Object.create(null)});
  const name=parts[parts.length-1];if(n.files[name]||n.dirs[name])throw Error("duplicate tree path");
  n.files[name]={mode:row.mode||"100644",sha:row.git_blob};
 }
 const trees=[];
 function visit(n,path){
  const entries=[];
  for(const name of Object.keys(n.files)){const f=n.files[name];entries.push({name,mode:f.mode,sha:f.sha,sort:name,type:"blob"});}
  for(const name of Object.keys(n.dirs)){const sha=visit(n.dirs[name],path?path+"/"+name:name);entries.push({name,mode:"40000",sha,sort:name+"/",type:"tree"});}
  entries.sort((a,b)=>a.sort<b.sort?-1:a.sort>b.sort?1:0);
  const body=[];
  for(const e of entries){body.push(...H.utf8Bytes(e.mode+" "+e.name+"\0"));for(let i=0;i<40;i+=2)body.push(parseInt(e.sha.slice(i,i+2),16));}
  const sha=H.sha1Bytes(H.utf8Bytes("tree "+body.length+"\0").concat(body));
  trees.push({path,sha,entries:entries.map(({sort,...x})=>x)});return sha;
 }
 return {tree:visit(root,""),trees};
}
return computeGitTree;
