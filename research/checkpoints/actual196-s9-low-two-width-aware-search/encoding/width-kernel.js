"use strict";
const enc=w=>w.reduce((a,x)=>a*19+x,0);
const dec=n=>{const w=[0,0,0,0];for(let i=3;i>=0;i--){w[i]=n%19;n=Math.floor(n/19);}return w;};
function compatible(code,L){const w=dec(code);if(L<4||L>8||!w[0])return false;const q=Array.from({length:L},(_,i)=>w[i<4?i:L-1-i]);return q.every((x,i)=>x===q[L-1-i])&&(L%2===0||q[Math.floor(L/2)]%2===0);}
function forward(code,L){if(!compatible(code,L))return null;const w=dec(code);let n=0;for(let i=0;i<L;i++)n+=w[i<4?i:L-1-i]*10**i;const d=String(n).split("").reverse().map(Number),W=d.length;return[enc([d[0]+d[W-1],d[1]+d[W-2],d[2]+d[W-3],d[3]+d[W-4]]),W];}
module.exports={enc,dec,compatible,forward};
