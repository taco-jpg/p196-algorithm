
const leftRows=[
[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],
[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],
[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],
[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],
[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],
[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],
[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],
[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];
function norm(q,c){const ds=[];for(const v of q){ds.push((v+c)%10);c=Math.floor((v+c)/10);}return{ds,c};}
function low(t,j){const r=leftRows[t%8];return norm(r.slice(0,j%20),norm(r.concat(r),0).c).c;}
function high(t,j){const r=leftRows[t%8];const rev=r.slice().reverse();return norm(r.slice(j%20).reverse(),norm(rev.concat(rev),0).c).c;}
function step(t,q,inward){const cut=Math.floor((t+3)/4),clock=t%2===0?1:0,lo=norm(q,low(t,cut)).ds,hi=norm(q.slice().reverse(),inward).ds.reverse(),first=(leftRows[t%8][(cut+19)%20]+high(t,cut+20))%10;return lo.map((x,i)=>x+(clock===0?hi[i]:i===0?first:hi[i-1])).slice(t%4===0?1:0);}

