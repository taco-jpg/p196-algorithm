const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];
function norm(q,c){let ds=[];for(const x of q){ds.push((x+c)%10);c=Math.floor((x+c)/10);}return[ds,c];}
function leftLow(t){const r=leftRows[t%8],c=norm([...r,...r],0)[1];return norm(r.slice(0,Math.floor((t+3)/4)%20),c)[1];}
function leftHigh(t,j){const r=leftRows[t%8],rv=[...r].reverse(),c=norm([...rv,...rv],0)[1];return norm(r.slice(j%20).reverse(),c)[1];}
function step(t,q,c){const lo=norm(q,leftLow(t))[0],hi=norm([...q].reverse(),c)[0].reverse();const left=(leftRows[t%8][(Math.floor((t+3)/4)+19)%20]+leftHigh(t,Math.floor((t+3)/4)+20))%10;return lo.map((x,i)=>x+(t%2===1?hi[i]:i===0?left:hi[i-1])).slice(t%4===0?1:0);}
function high(q,c,i){return norm(q.slice(i).reverse(),c)[1];}
function low(q,t,i){return norm(q.slice(0,i),leftLow(t))[1];}
function prevHigh(q,c,i){return(q[i-1]+high(q,c,i))%10;}
function shiftedTrap(A,B,C,ac,bc,cc,t,i){return low(B,t,i)===0&&high(B,bc,i)===1&&high(C,cc,i)===1&&prevHigh(B,bc,i)===0;}
function shiftedDual(A,B,C,ac,bc,cc,t,i){return low(B,t,i)===1&&high(B,bc,i)===0&&high(C,cc,i)===0&&prevHigh(B,bc,i)===9;}
function shiftedDead(A,B,C,ac,bc,cc,t,i){return low(A,t-1,i)===1&&high(A,ac,i)===0&&low(B,t,i)===0&&high(B,bc,i)===0&&high(C,cc,i)===0&&prevHigh(B,bc,i)===9;}
