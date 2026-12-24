#!/usr/bin/env node
const fs=require('node:fs'),crypto=require('node:crypto');
const bytes=fs.readFileSync(process.argv[2]||'fifth-graph.json');
const sha=crypto.createHash('sha1').update(Buffer.from('blob '+bytes.length+'\0')).update(bytes).digest('hex');
if(sha!=='5a61bf85fde0e94d08f7ebe54dabf4c5e3a8375a')throw Error('input blob mismatch');
function audit(g){
 const ds=g.stages.at(-1),ids=ds.flatMap((a,p)=>a.map(v=>`${p}:${v}`)),ix=new Map(ids.map((v,i)=>[v,i])),out=ids.map(()=>[]),inc=ids.map(()=>[]);if(ix.size!==ids.length)throw Error("duplicate node");
 for(let p=0;p<12;p++)for(let [a,b] of g.finalEdges[p]){let i=ix.get(`${p}:${a}`),j=ix.get(`${(p+1)%12}:${b}`);if(i===undefined||j===undefined)throw Error("missing");out[i].push(j);inc[j].push(i)}
 const root=0;
 function tree(adj){let parent=ids.map(()=>-1),depth=ids.map(()=>-1),q=[root];parent[root]=root;depth[root]=0;for(let i of q)for(let j of adj[i])if(depth[j]===-1){depth[j]=depth[i]+1;parent[j]=i;q.push(j)}return {parent,depth,reached:q.length}}
 const outward=tree(out),inward=tree(inc);
 function verify(t,reverse){if(t.parent[root]!==root||t.depth[root]!==0)throw Error("root");for(let i=0;i<ids.length;i++)if(i!==root){let p=t.parent[i];if(p<0||t.depth[i]!==t.depth[p]+1||!(reverse?out[i].includes(p):out[p].includes(i)))throw Error("tree witness");}}
 verify(outward,false);verify(inward,true);
 function gcd(a,b){while(b)[a,b]=[b,a%b];return Math.abs(a)}
 let d=0,e=0,witnesses=[];for(let i=0;i<ids.length;i++)for(let j of out[i]){e++;let length=outward.depth[i]+1+inward.depth[j],next=gcd(d,length);if(next!==d){let a=[i];while(a.at(-1)!==root)a.push(outward.parent[a.at(-1)]);a.reverse();a.push(j);while(a.at(-1)!==root)a.push(inward.parent[a.at(-1)]);if(a.length!==length+1||a.some((v,k)=>k>0&&!out[a[k-1]].includes(v)))throw Error("walk");witnesses.push({length,walk:a,gcd_after:next});d=next}}
 if(d!==12||ids.length!==2067||e!==3642)throw Error("unexpected graph");
 return {schema:"p196-fifth-final-rooted-reachability-v1",input_blob:"5a61bf85fde0e94d08f7ebe54dabf4c5e3a8375a",classification:"COMPUTED_ONLY; no finite Lean gate, no active cut",root,ids,phase_counts:ds.map(a=>a.length),edges:e,outward,inward,closed_walk_witnesses:witnesses,period:d,meaning:"All nodes mutually reachable in saved relaxation. Phase edges imply all closed walk lengths divisible by 12; explicit rooted walks attain gcd 12. No disjoint SCC or stricter graph-wide cyclicity split."}
}
const result=audit(JSON.parse(bytes));fs.writeFileSync(process.argv[3]||'scc-result.json',JSON.stringify(result)+'\n');
