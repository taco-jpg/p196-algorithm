function eighthSeams(leftRows,seeds,pairs,allowed){
function norm(q,c){const ds=[];for(const x of q){ds.push((x+c)%10);c=Math.floor((x+c)/10);}return{ds,c};}
const C={};for(let t=5;t<=25;t++){const r=leftRows[t%8],cut=Math.floor((t+3)/4),rv=r.slice().reverse();const hi=j=>norm(r.slice(j%20).reverse(),norm(rv.concat(rv),0).c).c;C[t]={lo:norm(r.slice(0,cut%20),norm(r.concat(r),0).c).c,border:(r[(cut+19)%20]+hi(cut+20))%10};}
function step(t,q,c){const l=norm(q,C[t].lo).ds,h=norm(q.slice().reverse(),c).ds.reverse();const out=l.map((v,i)=>v+(t%2?h[i]:i?h[i-1]:C[t].border));return t%4===0?out.slice(1):out;}
const P={6:[[7,10,8,6],[15,0,17,12],[10,6,8,11],[1,13,17,2],[5,12,10],[11,5,1],[1,7,6],[3,14,12],[8,8],[17,16],[8,15],[17,11],[10]],7:[[7,10,8,7],[15,0,17,14],[10,6,8,13],[1,13,17,6],[5,12,14],[11,5,10],[1,7,6],[3,14,12],[8,8],[17,16],[10]]};
P[7]=[[7,10,8,7],[15,0,17,14],[10,6,8,13],[1,13,17,6],[5,12,14],[11,5,10],[1,7,6],[3,14,12],[8,8],[17,16],[8,15],[17,11],[10]];
const rigid={18:[1],19:[6],20:[12],21:[9,5],22:[18,11],23:[16,11],24:[14,3],25:[8,12]};

const stages=[];let states=seeds;
for(let win=0;win<5;win++){const start=5+4*win,output=new Map();let inputs=0,passing=0;
for(const s of states)for(let mask=0;mask<16;mask++){inputs++;let q=s.q.slice(),ok=true;for(let j=0;j<4;j++){const t=start+j,c=(mask>>j)&1;q=step(t,q,c);const phase=t+1,ex=phase<=13?P[s.w][phase-5]:phase<=17?P[6][phase-5]:rigid[phase];if(!ex.every((v,i)=>q[i]===v)||(phase===11&&q[3]>7)||(phase===19&&!(q[1]===7&&[9,14].includes(q[2])))||(phase===20&&!(q[1]===15&&q[2]===9))||(phase===25&&![10,14].includes(q[2]))){ok=false;break;}}
if(ok){passing++;const w=win===0?s.w:0;output.set(w+":"+q.join(","),{w,q});}}
const rows=[...output.values()];stages.push({start,end:start+4,source_rows:states,inputs,passing,outputs:rows});states=rows;
}
return{schema:"P196_THIRD8_EIGHTH_COLUMN_SIXTH_EXCLUSIONS_SEAMS_V1",status:"COMPUTATIONAL_ONLY",pairs,allowed,seeds,stages};
}
