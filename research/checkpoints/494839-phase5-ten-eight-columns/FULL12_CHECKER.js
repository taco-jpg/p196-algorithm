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

const data=[],rejected={prefix:0,profile:0};
for(let w=5;w<=7;w++)for(let mask=0;mask<4096;mask++){
 const cs=Array.from({length:12},(_,i)=>(mask>>i)&1),rows=[[7,10,8,w]];
 let invalid=false;
 for(let k=0;k<12;k++){const q=partial(5+k,rows[k],cs[k]);if(q===null){invalid=true;break;}rows.push(q);}
 if(invalid){rejected.prefix++;continue;}
 const gate=carry(rows[0],cs[0],3)===0&&carry(rows[2],cs[2],3)===1&&carry(rows[4],cs[4],2)===1&&carry(rows[6],cs[6],2)===0&&
 JSON.stringify(rows[4].slice(0,2))==="[5,12]"&&JSON.stringify(rows[6].slice(0,2))==="[1,7]";
 if(!gate){rejected.profile++;continue;}
 data.push({w,mask,cs,rows});
}
const profiles=Array.from({length:13},(_,i)=>({phase:5+i,rows:[...new Set(data.map(d=>JSON.stringify(d.rows[i])))].map(JSON.parse)}));
return{finite_inputs:3*4096,survivors:data.length,rejected,by_w:[5,6,7].map(w=>({w,count:data.filter(d=>d.w===w).length})),profiles,witnesses:data};
