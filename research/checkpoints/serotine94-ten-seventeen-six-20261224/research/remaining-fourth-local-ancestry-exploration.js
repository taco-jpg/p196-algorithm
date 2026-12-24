"use strict";
// Necessary local carry relations only. No whole-word realizability or native proof claim.
function inv(t,g){let z=[{q:[],low:0,hi:g}];for(let i=0;i<t.length;i++){let n=[];for(const s of z)for(let q=i?0:1;q<19;q++)for(let h=0;h<2;h++){if(Math.floor((q+h)/10)!==s.hi)continue;const e=g===0?(q+s.low)%10+(q+h)%10:i===0?1+q%10:(q+s.low)%10+(s.q[i-1]+s.hi)%10;if(e===t[i])n.push({q:[...s.q,q],low:Math.floor((q+s.low)/10),hi:h});}z=n;}return z.map(s=>s.q);}
const roots=[[6,3,13,10],[6,3,13,14],[6,3,13,15],[6,8,3,10],[6,8,3,11],[6,8,3,15],[6,8,8,0],[6,8,8,1],[6,8,8,5]];
const cache=new Map();
function incoming(t){const k=t.join(",");if(!cache.has(k))cache.set(k,[...inv(t,0).map(q=>({q,g:0})),...inv(t,1).map(q=>({q,g:1}))]);return cache.get(k);}
const results=roots.map(root=>{let f=[root],levels=[];for(let d=1;d<=8;d++){const next=new Map();for(const t of f){if(t[0]===1&&t[1]>t[2]+2)continue;for(const e of incoming(t))next.set(e.q.join(","),e.q);}f=[...next.values()];levels.push({depth:d,count:f.length,heads:f.length<=12?f:undefined});if(!f.length)break;}return{root,incoming:incoming(root),levels};});
console.log(JSON.stringify({status:"COMPUTATIONAL_NECESSARY_PREFIX_ONLY_NO_NATIVE",results,edges:[...cache.entries()]},null,2));
