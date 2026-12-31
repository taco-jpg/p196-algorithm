const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];
function norm(q,c){const digits=[];for(const x of q){digits.push((x+c)%10);c=Math.floor((x+c)/10);}return{digits,carry:c};}
function low(t,j){const r=leftRows[t%8];return norm(r.slice(0,j%20),norm(r.concat(r),0).carry).carry;}
function high(t,j){const r=leftRows[t%8],z=r.slice().reverse();return norm(r.slice(j%20).reverse(),norm(z.concat(z),0).carry).carry;}
function highDigit(t,j){return(leftRows[t%8][j%20]+high(t,j+1))%10;}
function partial(t,q,c){const cut=Math.floor((t+3)/4),lo=norm(q,low(t,cut)).digits,hr=norm(q.slice().reverse(),c);

const hi=hr.digits.reverse(),raw=lo.map((v,i)=>v+(t%2===1?hi[i]:i===0?highDigit(t,cut+19):hi[i-1]));
if(t%4===0){return raw.slice(1);}return raw;}
function carry(q,c,i){return norm(q.slice(i).reverse(),c).carry;}
function trap(t,q,c,next,d){if(t%4!==2)return null;for(let i=1;i<=Math.min(q.length,next.length);i++){
 const l=norm(q.slice(0,i),low(t,Math.floor((t+3)/4))).carry,h=carry(q,c,i),hn=carry(next,d,i),p=(q[i-1]+h)%10;
 if(l===0&&h===1&&hn===1&&p===0)return i;
}return null;}

const profiles={
5:[[7,10,8,5],[15,0,17,11],[10,6,8,10],[1,13,17,1],[5,12,9],[11,5,0],[1,7,5],[3,14,10],[8,6],[17,12],[8,11],[17,2],[10]],
6:[[7,10,8,6],[15,0,17,12],[10,6,8,11],[1,13,17,2],[5,12,10],[11,5,1],[1,7,6],[3,14,12],[8,8],[17,16],[8,15],[17,11],[10]],
7:[[7,10,8,7],[15,0,17,14],[10,6,8,13],[1,13,17,6],[5,12,14],[11,5,10],[1,7,6],[3,14,12],[8,8],[17,16],[8,15],[17,11],[10]]};




const starts=[[6,5],[7,0],[7,6]],stages=[];
let sources=[];for(const [w,x]of starts)for(let y=0;y<19;y++)for(let z=0;z<19;z++)sources.push({w,q:[7,10,8,w,x,y,z]});
for(const start of [5,9,13,17]){
 const outputs=new Map();let inputs=0,passing=0;const witness=[];
 for(const s of sources)for(let bits=0;bits<16;bits++){
 inputs++;let q=s.q,ok=true;const rows=[q],cuts=[];
 for(let t=start;t<start+4;t++){
 const c=(bits>>(t-start))&1;cuts.push(c);q=partial(t,q,c);rows.push(q);
 const exp=t+1<=17?profiles[s.w][t+1-5]:({18:[1],19:[6],20:[12],21:[9,5]}[t+1]);
 if(!exp.every((v,i)=>q[i]===v)){ok=false;break;}
 }
 if(ok){passing++;const k=JSON.stringify([start<9?s.w:0,q]);if(!outputs.has(k)){outputs.set(k,{w:start<9?s.w:0,q});witness.push({input:s,bits,rows,cuts});}}
 }
 stages.push({start,end:start+4,source_rows:sources.length,inputs,passing,outputs:[...outputs.values()],representatives:witness});
 sources=[...outputs.values()].map(s=>({...s,w:s.w||7}));
}
return {schema:"P196_THIRD8_THREE_BRANCH_FOUR_STEP_SEAMS_V1",status:"COMPUTATIONAL_ONLY",starts,stages};