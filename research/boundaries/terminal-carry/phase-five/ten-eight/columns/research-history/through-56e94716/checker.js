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
const data=[];
for(let w=5;w<=7;w++)for(let mask=0;mask<64;mask++){
 const cs=Array.from({length:6},(_,i)=>(mask>>i)&1),rows=[[7,10,8,w]];
 for(let k=0;k<6;k++)rows.push(pureStep(5+k,rows[k],cs[k]));
 const expected=[[15,0,17],[10,6,8],[1,13,17],[5,12],[11,5],[1,7]];
 if(!expected.every((v,i)=>JSON.stringify(rows[i+1].slice(0,v.length))===JSON.stringify(v)))continue;
 data.push({w,mask,cs,rows});
}
return{total:192,survivors:data.length,profiles:[5,6,7].map(w=>{const a=data.filter(x=>x.w===w);return{w,count:a.length,cuts:Array.from({length:6},(_,i)=>[...new Set(a.map(x=>x.cs[i]))]),rows:Array.from({length:7},(_,i)=>[...new Set(a.map(x=>JSON.stringify(x.rows[i])))].map(JSON.parse))}}),witnesses:data};