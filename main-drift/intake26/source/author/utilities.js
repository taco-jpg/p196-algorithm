return function(H,tools,store,load){
 const canon=x=>JSON.stringify((function f(v){return Array.isArray(v)?v.map(f):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,f(v[k])])):v;})(x),null,2)+"\n";
 const eq=(a,b)=>canon(a)===canon(b);
 const cat=xs=>{const a=new Uint8Array(xs.reduce((n,x)=>n+x.length,0));let k=0;for(const x of xs){a.set(x,k);k+=x.length;}return a;};
 const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
 const norm=e=>e?{mode:e.mode,type:e.type,sha:e.sha,size:e.type==="tree"?null:e.size}:null;
 const treeHash=es=>{const ps=[];for(const e of es.slice().sort((a,b)=>cmp(H.utf8(a.path+(a.type==="tree"?"/":"")),H.utf8(b.path+(b.type==="tree"?"/":""))))){ps.push(H.utf8((e.mode==="040000"?"40000":e.mode)+" "+e.path+"\0"),Uint8Array.from(e.sha.match(/../g).map(x=>parseInt(x,16))));}const b=cat(ps);return H.sha1(cat([H.utf8("tree "+b.length+"\0"),b]));};
 const textOf=r=>r.structuredContent?.content??r.structuredContent?.structuredContent?.content;
 async function rest(kind,sha){
  const key="m26:rest:"+kind+":"+sha,old=load(key);if(old)return old;
  const url="https://api.github.com/repos/taco-jpg/p196-algorithm/git/"+kind+"/"+sha;
  const provider=await tools.mcp__codex_apps__github_fetch({url}),raw=textOf(provider);
  if(typeof raw!=="string")throw Error("missing whole REST content "+kind+" "+sha);
  const doc=JSON.parse(raw);
  if(doc.sha!==sha)throw Error("REST sha "+sha);
  if(kind==="trees"&&(doc.truncated!==false||treeHash(doc.tree)!==sha))throw Error("raw tree "+sha);
  const result={url,raw,doc,identity:H.pin(raw),provider,whole_readback:true};store(key,result);
  const keys=load("m26:rest_keys")??[];if(!keys.includes(key)){keys.push(key);store("m26:rest_keys",keys);}return result;
 }
 async function blob(sha,expected=null){
  const key="m26:blob:"+sha,old=load(key);if(old){if(expected&&(old.identity.bytes!==expected.bytes||old.identity.sha256!==expected.sha256))throw Error("held pin "+sha);return old;}
  const provider=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:sha}),raw=textOf(provider);
  if(typeof raw!=="string")throw Error("missing whole blob "+sha);
  const identity=H.pin(raw);if(identity.git_blob!==sha||expected&&(identity.bytes!==expected.bytes||identity.sha256!==expected.sha256))throw Error("whole blob identity "+sha);
  let doc;try{doc=JSON.parse(raw);}catch{}
  const result={raw,doc,identity,provider,whole_readback:true};store(key,result);
  const keys=load("m26:blob_keys")??[];if(!keys.includes(key)){keys.push(key);store("m26:blob_keys",keys);}return result;
 }
 return {canon,eq,cat,cmp,norm,treeHash,rest,blob};
};