const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];
function diagnostic(){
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
const data=[];for(let mask=0;mask<1024;mask++){const cs=Array.from({length:10},(_,i)=>(mask>>i)&1),rows=[[10,10,9,11,10,8,8]];
for(let k=0;k<10;k++){const t=k<5?75+k:k-5,q=partial(t,rows[k],cs[k]);if(q===null)throw Error("Unexpected prefix exit");rows.push(q);}
const q0=rows[5],q2=rows[7],q5=rows[10],gate=JSON.stringify(q0.slice(0,4))==="[17,3,6,1]"&&JSON.stringify(q2.slice(0,3))==="[3,9,15]"&&[4,5,6,13,14,15].includes(q2[3])&&JSON.stringify(q5.slice(0,2))==="[7,10]"&&[3,6,8].includes(q5[2]);if(!gate)continue;
const n=q0[5],x=q2[4],claim=(n===4&&x===9)||(n===5&&[0,1].includes(x))||(n===6&&[2,3].includes(x))||(n===7&&[4,5].includes(x))||(n===9&&[9,10,11].includes(x));
if(!claim||JSON.stringify(q0.slice(0,5))!=="[17,3,6,1,5]"||JSON.stringify(q2.slice(0,4))!=="[3,9,15,13]"||q5[2]!==3)throw Error("Corrected port failure");

data.push({cs,rows});}
return{finite_inputs:1024,survivors:data.length,distinct_ports:[...new Set(data.map(x=>JSON.stringify([x.rows[5][5],x.rows[7][4],x.rows[10][3]])))].map(JSON.parse),witnesses:data};
}
console.log(JSON.stringify(diagnostic(),null,2));
