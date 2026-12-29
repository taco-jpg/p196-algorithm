return function(H){
 const enc=s=>Array.from(H.utf8(s));
 const order=(a,b)=>{
  const x=enc(a.path+(a.type==="tree"?"/":"\0")),y=enc(b.path+(b.type==="tree"?"/":"\0"));
  for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];
  return x.length-y.length;
 };
 const normalize=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha});
 function tree(entries){
  const xs=entries.map(normalize).sort(order),raw=[];
  if(new Set(xs.map(e=>e.path)).size!==xs.length)throw Error("Duplicate raw tree entry");
  for(const e of xs){
   if(e.path.includes("/")||e.path.includes("\0")||!e.path||!/^[0-9a-f]{40}$/.test(e.sha))throw Error("Invalid raw tree entry");
   const mode=e.mode.replace(/^0+/,"");
   if(!((e.type==="tree"&&mode==="40000")||(e.type==="blob"&&["100644","100755","120000"].includes(mode))||(e.type==="commit"&&mode==="160000")))throw Error("Raw tree mode/type");
   raw.push(...enc(mode+" "+e.path+"\0"),...e.sha.match(/../g).map(x=>parseInt(x,16)));
  }
  return {sha:H.sha1([...enc("tree "+raw.length+"\0"),...raw]),bytes:raw.length,entries:xs};
 }
 return {tree,normalize,order};
}