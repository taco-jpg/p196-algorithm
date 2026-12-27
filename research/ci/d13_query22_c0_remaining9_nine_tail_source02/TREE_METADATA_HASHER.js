(function(H){
 function treesFromFiles(files){
  const root={children:{}};for(const f of files){let n=root;const ps=f.path.split("/");for(const p of ps.slice(0,-1)){if(n.children[p]?.file)throw Error("file/directory collision");n=n.children[p]??=( {children:{}} );}const p=ps.at(-1);if(n.children[p]&&n.children[p].file?.blob!==f.blob)throw Error("leaf collision "+f.path);n.children[p]={file:f};}
  const trees={};function go(n,path){const entries=Object.entries(n.children).map(([name,v])=>v.file?{path:name,mode:v.file.mode||"100644",type:"blob",sha:v.file.blob,size:v.file.bytes}:{path:name,mode:"040000",type:"tree",sha:go(v,path?path+"/"+name:name)}).sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":"\0"),y=b.path+(b.type==="tree"?"/":"\0");return x<y?-1:x>y?1:0;});
   const raw=[];for(const e of entries){raw.push(...H.utf8((e.type==="tree"?"40000":e.mode)+" "+e.path+"\0"));for(let i=0;i<40;i+=2)raw.push(parseInt(e.sha.slice(i,i+2),16));}const sha=H.sha1Bytes([...H.utf8("tree "+raw.length+"\0"),...raw]);trees[path]={sha,entries};return sha;
  }const sha=go(root,"");return{sha,trees,files:files.length};
 }return {treesFromFiles};
})