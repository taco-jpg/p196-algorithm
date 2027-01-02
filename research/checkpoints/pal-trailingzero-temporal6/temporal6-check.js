'use strict';
// Exact temporal-6 fixed half-ray product for pal trailing-zero FG relay.
// C,D palindrome carry tapes only; no nonperiodic, higher period, or repair exclusion.
const assert=require('node:assert/strict'),T=6,M=63,B=[1,2,4,8,16,32];
const pack=(p,a,b,d,e)=>((((p*64+a)*64+b)*64+d)*64+e);
function unpack(k){let e=k%64;k=Math.floor(k/64);let d=k%64;k=Math.floor(k/64);let b=k%64;k=Math.floor(k/64);let a=k%64;k=Math.floor(k/64);return[k,a,b,d,e];}
function out(k,brute=false){
 let [pv,cp,c,dp,d]=unpack(k),pp=[],cc=[],ca=[],dd=[],da=[];
 for(let j=0;j<T;j++){pp.push(pv%10);pv=Math.floor(pv/10);cc.push((c>>j)&1);ca.push((cp>>j)&1);dd.push((d>>j)&1);da.push((dp>>j)&1);}
 let result=[];
 for(let cn=0;cn<64;cn++){
  let ccnext=[],K=[],z=0;
  for(let t=0;t<T;t++){let x=(cn>>t)&1;ccnext[t]=x;K[t]=2*pp[t]-20*cc[t]+ca[t]+x-9*dd[t];z=2*z+K[t];}
  let start=brute?Array.from({length:10},(_,i)=>i):(z%63?[]:[-z/63]);
  for(let v0 of start){let v=v0,p=[],packp=0,mul=1,valid=true,uc=[];
   for(let j=0;j<T;j++){let x=v;if(x<0||x>9){valid=false;break}p.push(x);packp+=x*mul;mul*=10;v=2*x+K[j];
    let t=x+pp[j],u=2*t-20*cc[j]+ca[j]+ccnext[j];uc[j]=u;
    if(u<0||u>18||Math.floor((t+ca[j])/10)!==cc[j]||Math.floor((t+ccnext[j])/10)!==cc[j]||Math.floor((u+da[j])/10)!==dd[j]){valid=false;break}}
   if(!valid||v!==v0)continue;
   for(let dn=0;dn<64;dn++){let pass=true;for(let j=0;j<T;j++)if(Math.floor((uc[j]+((dn>>j)&1))/10)!==dd[j]){pass=false;break}if(!pass)continue;
    let mask=0;
    for(let r=0;r<3;r++){let j=2*r,jj=j+1,t=2*pp[j],u=4*pp[j]-20*cc[j]+2*ca[j];
     // even phase P at index i: true central output p_i^(t+1);
     // odd next phase: two equal central multiplication / addition carry columns
     if(Math.floor((t+ca[j])/10)===cc[j]&&u>=0&&u<=18&&Math.floor((u+da[j])/10)===dd[j]&&u-9*dd[j]===p[jj]&&cc[jj]===ccnext[jj]&&dd[jj]===((dn>>jj)&1))mask|=1<<r;
    }
    result.push([pack(packp,c,cn,d,dn),mask]);
   }
  }
 }
 return result;
}
let nodes=[],seen=new Map(),edges=[],heads=0;
function add(k){if(seen.has(k))return seen.get(k);let i=nodes.length;seen.set(k,i);nodes.push(k);edges.push([]);return i;}
for(let dn=0;dn<64;dn++){add(pack(888888,0,63,63,dn));heads++;}
let all=0,accept=0,masks=[0,0,0];
for(let i=0;i<nodes.length;i++){let a=out(nodes[i]),b=out(nodes[i],true);assert.deepEqual(a,b);for(let [z,mask] of a){edges[i].push(add(z));all++;if(mask&1)accept++;for(let k=0;k<3;k++)if(mask&(1<<k))masks[k]++;}assert(nodes.length<=200000);}
let indeg=new Int32Array(nodes.length),depth=new Int32Array(nodes.length);for(let ee of edges)for(let j of ee)indeg[j]++;
let todo=[];for(let i=0;i<nodes.length;i++)if(indeg[i]===0)todo.push(i);
for(let i=0;i<todo.length;i++){let j=todo[i];for(let z of edges[j]){depth[z]=Math.max(depth[z],depth[j]+1);if(--indeg[z]===0)todo.push(z);}}
let receipt={heads,nodes:nodes.length,edges:all,even0_odd1_center_edges:accept,all_phase_center_edge_counts:masks,free_topological_processed:todo.length,max_free_depth:Math.max(...depth)};
assert.equal(heads,64);assert.equal(nodes.length,576);assert.equal(all,512);assert.equal(accept,0);
console.log(JSON.stringify(receipt));
