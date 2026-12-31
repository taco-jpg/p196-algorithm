const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];
function norm(q,c){const digits=[];for(const x of q){digits.push((x+c)%10);c=Math.floor((x+c)/10);}return{digits,carry:c};}
const constants={};for(let t=5;t<=33;t++){const r=leftRows[t%8],cut=Math.floor((t+3)/4),rev=r.slice().reverse();
function highAt(j){return norm(r.slice(j%20).reverse(),norm(rev.concat(rev),0).carry).carry;}
constants[t]={lo:norm(r.slice(0,cut%20),norm(r.concat(r),0).carry).carry,border:(r[(cut+19)%20]+highAt(cut+20))%10,head:leftRows[t%8][cut%20]};}
function step(t,q,c){const lo=norm(q,constants[t].lo).digits,hi=norm(q.slice().reverse(),c).digits.reverse();const a=lo.map((v,i)=>v+(t%2?hi[i]:i?hi[i-1]:constants[t].border));return t%4===0?a.slice(1):a;}
const profiles={
6:[[7,10,8,6],[15,0,17,12],[10,6,8,11],[1,13,17,2],[5,12,10],[11,5,1],[1,7,6],[3,14,12],[8,8],[17,16],[8,15],[17,11],[10]],
7:[[7,10,8,7],[15,0,17,14],[10,6,8,13],[1,13,17,6],[5,12,14],[11,5,10],[1,7,6],[3,14,12],[8,8],[17,16],[8,15],[17,11],[10]]};
const rigid={18:[1],19:[6],20:[12],21:[9,5],22:[18,11],23:[16,11],24:[14,3],25:[8,12],26:[17,5],27:[14,13],28:[9,7],29:[17,11],30:[15,4],31:[8,10],32:[18,1],33:[10]};

const rows=[],counts={6:0,7:0};for(const w of [6,7])for(let x=0;x<19;x++)for(let b=0;b<64;b++){
 let q=[7,10,8,w,x],ok=true;const history=[q];for(let t=5;t<11;t++){q=step(t,q,(b>>(t-5))&1);history.push(q);const exp=profiles[w][t+1-5];if(!exp.every((v,i)=>q[i]===v)){ok=false;break;}}
 if(ok&&q[3]<=7){counts[w]++;rows.push({w,x,bits:b,history});}
}
return{schema:"P196_THIRD8_FIFTH_COARSE_SIX_EDGE_V1",status:"COMPUTATIONAL_ONLY",inputs:2432,passing:counts,domains:[6,7].map(w=>({w,fifth:[...new Set(rows.filter(x=>x.w===w).map(x=>x.x))]})),witnesses:rows};