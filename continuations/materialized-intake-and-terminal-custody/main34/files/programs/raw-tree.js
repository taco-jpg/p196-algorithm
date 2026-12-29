return function(H,tools,store,load){
 const root="https://api.github.com/repos/taco-jpg/p196-algorithm/git/";
 const keys={commit:"Main34:known-commits",tree:"Main34:known-trees"};
 function record(kind,sha,value){store("Main34:"+kind+":"+sha,value);const a=load(keys[kind])||[];if(!a.includes(sha)){a.push(sha);store(keys[kind],a);}return value;}
 function cmp(a,b){for(let i=0;i<Math.min(a.length,b.length);i++){if(a[i]!==b[i])return a[i]-b[i];}return a.length-b.length;}
 function tuple(e){if(!e)return null;return {path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})};}
 function treeHash(entries){
  const ordered=entries.slice().sort((a,b)=>cmp(H.utf8(a.path+(a.type==="tree"?"/":"\0")),H.utf8(b.path+(b.type==="tree"?"/":"\0"))));
  const chunks=[];let n=0;const seen=new Set();
  for(const e of ordered){if(!e.path||e.path.includes("/")||e.path.includes("\0")||seen.has(e.path)||!/^[a-f0-9]{40}$/.test(e.sha))throw Error("Invalid raw entry");seen.add(e.path);
   if(!((e.type==="tree"&&e.mode==="040000")||(e.type==="blob"&&["100644","100755","120000"].includes(e.mode))||(e.type==="commit"&&e.mode==="160000")))throw Error("Invalid Git mode/type");
   const a=H.utf8(e.mode.replace(/^0+/,"")+" "+e.path+"\0");const b=new Uint8Array(20);for(let i=0;i<20;i++)b[i]=parseInt(e.sha.slice(i*2,i*2+2),16);chunks.push(a,b);n+=a.length+20;}
  const head=H.utf8("tree "+n+"\0"),all=new Uint8Array(head.length+n);all.set(head);let k=head.length;for(const q of chunks){all.set(q,k);k+=q.length;}return H.sha1(all);
 }
 async function get(kind,sha){const key="Main34:"+kind+":"+sha;const held=load(key);if(held)return held;
  if(!/^[a-f0-9]{40}$/.test(sha))throw Error("Exact immutable SHA required");
  const r=await tools.mcp__codex_apps__github_fetch({url:root+(kind==="tree"?"trees/":"commits/")+sha});
  const raw=r.structuredContent?.content;if(typeof raw!=="string")throw Error("Whole provider absent");const d=JSON.parse(raw);
  if(d.sha!==sha)throw Error("Selector differs");if(kind==="tree"&&(d.truncated!==false||treeHash(d.tree)!==sha))throw Error("Whole raw tree differs");
  return record(kind,sha,{identity:H.pin(raw),complete_provider_utf8:raw,parsed:d,custody:"fresh ordinary immutable Git provider"});
 }
 async function resolve(base,path){let sha=base;const chain=[];const pieces=path.split("/");
  for(let i=0;i<pieces.length;i++){const r=await get("tree",sha),entry=r.parsed.tree.find(e=>e.path===pieces[i]);if(!entry)return {path,entry:null,chain,absent_at:pieces.slice(0,i+1).join("/")};chain.push({tree:sha,entry:tuple(entry)});if(i===pieces.length-1)return {path,entry:tuple(entry),chain};if(entry.type!=="tree")throw Error("Non-directory in typed path");sha=entry.sha;}
  throw Error("Nonempty path required");
 }
 return {get,treeHash,tuple,record,resolve};
}