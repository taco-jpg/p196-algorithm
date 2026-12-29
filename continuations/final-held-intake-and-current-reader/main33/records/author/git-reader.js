return function(H,tools,store,load){
 const root="https://api.github.com/repos/taco-jpg/p196-algorithm/git/";
 const keys={commit:"Main33:known-commits",tree:"Main33:known-trees"};
 function record(kind,sha,value){store("Main33:"+kind+":"+sha,value);const a=load(keys[kind])||[];if(!a.includes(sha)){a.push(sha);store(keys[kind],a);}return value;}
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
 async function get(kind,sha){const key="Main33:"+kind+":"+sha;const held=load(key);if(held)return held;
  const previous=load("Main32:"+kind+":"+sha);if(previous){if(previous.parsed.sha!==sha||(kind==="tree"&&treeHash(previous.parsed.tree)!==sha))throw Error("Reused exact raw record differs");return record(kind,sha,{...previous,reused_from:{task:"/root/prior_migration_review",source:"e3759a88a8558089141946fe80878bcf9b668d03",scope:"Exact already-held immutable Git identity; not a fresh provider request."}});}
  if(!/^[a-f0-9]{40}$/.test(sha))throw Error("Exact immutable SHA required");const r=await tools.mcp__codex_apps__github_fetch({url:root+(kind==="tree"?"trees/":"commits/")+sha});
  const raw=r.structuredContent?.content;if(typeof raw!=="string")throw Error("Whole provider absent");const d=JSON.parse(raw);
  if(d.sha!==sha)throw Error("Selector differs");if(kind==="tree"&&(d.truncated!==false||treeHash(d.tree)!==sha))throw Error("Whole raw tree differs");
  return record(kind,sha,{identity:H.pin(raw),complete_provider_utf8:raw,parsed:d});
 }
 async function diff(beforeSha,afterSha,path=""){const output={raw_pairs:[],operations:[],unchanged_boundaries:[]};
  async function visit(a,b,p){if(a===b){if(a)output.unchanged_boundaries.push({path:p,entry:{mode:"040000",type:"tree",sha:a}});return;}
   const both=await Promise.allSettled([a?get("tree",a):Promise.resolve(null),b?get("tree",b):Promise.resolve(null)]);for(const r of both)if(r.status!=="fulfilled")throw r.reason;
   const aa=both[0].value?.parsed.tree||[],bb=both[1].value?.parsed.tree||[];const A=Object.fromEntries(aa.map(e=>[e.path,e])),B=Object.fromEntries(bb.map(e=>[e.path,e]));
   output.raw_pairs.push({path:p,before:a,after:b,before_entries:aa.map(tuple),after_entries:bb.map(tuple)});
   for(const name of [...new Set([...Object.keys(A),...Object.keys(B)])].sort()){
    const x=A[name],y=B[name],q=p?p+"/"+name:name;
    if(x&&y&&x.mode===y.mode&&x.type===y.type&&x.sha===y.sha){output.unchanged_boundaries.push({path:q,entry:tuple(x)});continue;}
    if(x?.type==="tree"||y?.type==="tree"){
     if(x&&x.type!=="tree")output.operations.push({path:q,kind:"DELETE",before:tuple(x),after:null});
     await visit(x?.type==="tree"?x.sha:null,y?.type==="tree"?y.sha:null,q);
     if(y&&y.type!=="tree")output.operations.push({path:q,kind:"ADD",before:null,after:tuple(y)});
    }else output.operations.push({path:q,kind:!x?"ADD":!y?"DELETE":"MODIFY",before:tuple(x),after:tuple(y)});
   }
  }await visit(beforeSha,afterSha,path);return output;
 }
 return {get,treeHash,diff,tuple,record};
}