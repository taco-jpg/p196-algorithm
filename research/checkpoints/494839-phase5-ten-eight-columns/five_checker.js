function norm(q,c){const digits=[];for(const x of q){digits.push((x+c)%10);c=Math.floor((x+c)/10);}return{digits,carry:c};}
function low(t,j){const r=leftRows[t%8];return norm(r.slice(0,j%20),norm(r.concat(r),0).carry).carry;}
function high(t,j){const r=leftRows[t%8],z=r.slice().reverse();return norm(r.slice(j%20).reverse(),norm(z.concat(z),0).carry).carry;}
function highDigit(t,j){return(leftRows[t%8][j%20]+high(t,j+1))%10;}
function partial(t,q,c){const cut=Math.floor((t+3)/4),lo=norm(q,low(t,cut)).digits,hr=norm(q.slice().reverse(),c);
if(hr.carry!==high(t,cut))return null;
const hi=hr.digits.reverse(),raw=lo.map((v,i)=>v+(t%2===1?hi[i]:i===0?highDigit(t,cut+19):hi[i-1]));
if(t%4===0){if(raw[0]!==leftRows[(t+1)%8][cut%20])return null;return raw.slice(1);}return raw;}
function carry(q,c,i){return norm(q.slice(i).reverse(),c).carry;}
function trap(t,q,c,next,d){if(t%4!==2)return null;for(let i=1;i<=Math.min(q.length,next.length);i++){
 const l=norm(q.slice(0,i),low(t,Math.floor((t+3)/4))).carry,h=carry(q,c,i),hn=carry(next,d,i),p=(q[i-1]+h)%10;
 if(l===0&&h===1&&hn===1&&p===0)return i;
}return null;}

function pureStep(t,q,c){const cut=Math.floor((t+3)/4),lo=norm(q,low(t,cut)).digits,hi=norm(q.slice().reverse(),c).digits.reverse();
const raw=lo.map((v,i)=>v+(t%2===1?hi[i]:i===0?highDigit(t,cut+19):hi[i-1]));return t%4===0?raw.slice(1):raw;}
const expected=[[15,0,17,11],[10,6,8,10],[1,13,17,1],[5,12,9],[11,5,0]],failures=[],survivor_counts=[0,0,0,0,0];
for(let x=0;x<=18;x++)for(let mask=0;mask<32;mask++){
 const cs=Array.from({length:5},(_,i)=>(mask>>i)&1),rows=[[7,10,8,5,x]];let prefix=true;
 for(let k=0;k<5;k++){rows.push(pureStep(5+k,rows[k],cs[k]));prefix=prefix&&expected[k].every((v,i)=>v===rows[k+1][i]);if(prefix)survivor_counts[k]++;}
 if(prefix)failures.push({x,cs,rows});
}
return{finite_inputs:19*32,gate_survivors:failures.length,successive_prefix_counts:survivor_counts,failures};