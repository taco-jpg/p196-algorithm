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

const profiles={
5:[[7,10,8,5],[15,0,17,11],[10,6,8,10],[1,13,17,1],[5,12,9],[11,5,0],[1,7,5],[3,14,10],[8,6],[17,12],[8,11],[17,2],[10]],
6:[[7,10,8,6],[15,0,17,12],[10,6,8,11],[1,13,17,2],[5,12,10],[11,5,1],[1,7,6],[3,14,12],[8,8],[17,16],[8,15],[17,11],[10]],
7:[[7,10,8,7],[15,0,17,14],[10,6,8,13],[1,13,17,6],[5,12,14],[11,5,10],[1,7,6],[3,14,12],[8,8],[17,16],[8,15],[17,11],[10]]};
const data=[],counts={prefix:0,profile:0,pair17:0,trap:0};
for(let w=5;w<=7;w++)for(let x=0;x<=18;x++)for(let mask=0;mask<4096;mask++){
 const cs=Array.from({length:12},(_,i)=>(mask>>i)&1),rows=[[7,10,8,w,x]];
 let rejected=null;
 for(let k=0;k<12;k++){
  const q=partial(5+k,rows[k],cs[k]);if(q===null){rejected="prefix";break;}
  const p=profiles[w][k+1];if(!p.every((v,i)=>v===q[i])){rejected="profile";break;}
  rows.push(q);
 }
 if(rejected){counts[rejected]++;continue;}
 if(![0,2,5,7].includes(rows[12][1])){counts.pair17++;continue;}
 const traps=[];
 for(let k=0;k<11;k++){const at=trap(5+k,rows[k],cs[k],rows[k+1],cs[k+1]);if(at!==null)traps.push({phase:5+k,index:at});}
 if(traps.length)counts.trap++;
 data.push({w,x,mask,cs,rows,traps});
}
const good=data.filter(d=>!d.traps.length);
return{finite_inputs:3*19*4096,counts,compatible_before_trap:data.length,compatible_after_trap:good.length,by_w:[5,6,7].map(w=>({w,count:good.filter(d=>d.w===w).length,fifth:[...new Set(good.filter(d=>d.w===w).map(d=>d.x))],pairs:[...new Set(good.filter(d=>d.w===w).map(d=>JSON.stringify([d.x,d.rows[12][1]])))].map(JSON.parse)})),witnesses:data};
