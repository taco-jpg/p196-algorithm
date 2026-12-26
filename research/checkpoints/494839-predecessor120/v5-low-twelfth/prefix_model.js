function makePrefixModel(){const rows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];
const norm=(xs,c)=>{const ys=[];for(const x of xs){ys.push((x+c)%10);c=Math.floor((x+c)/10);}return[ys,c];};
const leftRow=t=>rows[t%8],cut=t=>Math.floor((t+3)/4),advance=t=>t%4===0?1:0,clock=t=>t%2===0?1:0;
const leftLow=(t,j)=>{const r=leftRow(t),c=norm([...r,...r],0)[1];return norm(r.slice(0,j%20),c)[1];};
const leftHigh=(t,j)=>{const r=leftRow(t),v=[...r].reverse(),c=norm([...v,...v],0)[1];return norm(r.slice(j%20).reverse(),c)[1];};
const leftHighDigit=(t,j)=>(leftRow(t)[j%20]+leftHigh(t,j+1))%10;
const headDomain=t=>({25:[6,8],26:[12,17],27:[9,14],45:[4,9]}[t%80]||[leftRow(t)[cut(t)%20]]);
const raw=(t,q,c)=>{const low=norm(q,leftLow(t,cut(t)))[0],high=norm([...q].reverse(),c)[0].reverse();return q.map((_,i)=>low[i]+(clock(t)===0?high[i]:i===0?leftHighDigit(t,cut(t)+19):high[i-1]));};
const next=(t,q,c)=>{if(t>=240||q.length===0||q.some(x=>x<0||x>18)||c<0||c>1||norm([...q].reverse(),c)[1]!==leftHigh(t,cut(t)))return null;const r=raw(t,q,c);if(advance(t)===1&&r[0]!==leftRow((t+1)%240)[cut(t)%20])return null;const dst=advance(t)===1?r.slice(1):r;if(dst.some(x=>x>18))return null;return dst;};
return{norm,leftRow,cut,advance,clock,leftLow,leftHigh,leftHighDigit,headDomain,raw,next};}
