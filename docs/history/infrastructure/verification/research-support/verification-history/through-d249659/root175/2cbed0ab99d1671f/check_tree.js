return (function () {
const checks=[],responses=I.tree_observations;
function check(ok,label){checks.push({label,ok:!!ok});if(!ok)throw new Error(label);}
function concat(chunks){const n=chunks.reduce((a,b)=>a+b.length,0),out=new Uint8Array(n);let k=0;for(const a of chunks){out.set(a,k);k+=a.length;}return out;}
function hashTree(t){
 const entries=t.tree.slice().sort((a,b)=>{const A=a.path+(a.type==="tree"?"/":""),B=b.path+(b.type==="tree"?"/":"");return A<B?-1:A>B?1:0;});
 const body=concat(entries.map(x=>concat([H.utf8((x.mode==="040000"?"40000":x.mode)+" "+x.path+"\0"),Uint8Array.from(x.sha.match(/../g).map(v=>parseInt(v,16)))])));
 return H.sha1(concat([H.utf8("tree "+body.length+"\0"),body]));
}
const trees={};
for(const r of responses){
 check(JSON.stringify(H.pin(r.raw))===JSON.stringify(r.pin),"whole captured tree response "+r.sha);
 const t=JSON.parse(r.raw);
 check(!t.truncated,"complete nonrecursive tree "+r.sha);
 check(t.sha===r.sha&&hashTree(t)===r.sha,"exact logical Git tree "+r.sha);
 trees[r.sha]=t.tree;
}
const A=JSON.parse(I.files.activation.raw);
function walk(oldSha,newSha,prefix,wanted){
 const old=trees[oldSha],now=trees[newSha];
 if(!old||!now)throw new Error("missing complete tree input");
 const OM=Object.fromEntries(old.map(x=>[x.path,x])),NM=Object.fromEntries(now.map(x=>[x.path,x]));
 const groups={};
 for(const r of wanted){const tail=r.path.slice(prefix.length),head=tail.split("/")[0];(groups[head]??=[]).push(r);}
 const keys=new Set([...Object.keys(OM),...Object.keys(NM)]);
 for(const key of keys)if(!groups[key]){
  const a=OM[key],b=NM[key];
  check(!!a&&!!b&&a.mode===b.mode&&a.type===b.type&&a.sha===b.sha,"unchanged entry "+prefix+key);
 }
 for(const [key,rs]of Object.entries(groups)){
  const a=OM[key],b=NM[key],path=prefix+key;
  if(rs.length===1&&rs[0].path===path){
   const target=rs[0],prior=A.reviewed_files[path];
   check(b?.type==="blob"&&b.mode==="100644"&&b.sha===target.pin.git_blob,"selected exact leaf "+path);
   check(prior?!!a&&a.type==="blob"&&a.mode===prior.mode&&a.sha===prior.git_blob:!a,"old exact leaf "+path);
  }else{
   check(a?.type==="tree"&&b?.type==="tree","ancestor tree types "+path);
   walk(a.sha,b.sha,path+"/",rs);
  }
 }
}
walk("d4ce1a14b130b89264923e91ee662d1b044d9ffe",I.candidate_tree,"",I.selected_files);
return {schema:"p196.terminal.diagnostic14.pure-tree-checks.v1",status:"PASS",passed:checks.length,failed:0,checks,captured_trees:responses.length,changed_paths:5,source_tree_merge:false,native_actions:0,ref_mutations:0};
})();