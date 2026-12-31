const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];
function runBranch(branch){
function norm(q,c){const digits=[];for(const x of q){digits.push((x+c)%10);c=Math.floor((x+c)/10);}return{digits,carry:c};}
const constants={};for(let t=5;t<=37;t++){const r=leftRows[t%8],cut=Math.floor((t+3)/4),rev=r.slice().reverse();
function highAt(j){return norm(r.slice(j%20).reverse(),norm(rev.concat(rev),0).carry).carry;}
constants[t]={lo:norm(r.slice(0,cut%20),norm(r.concat(r),0).carry).carry,border:(r[(cut+19)%20]+highAt(cut+20))%10,head:leftRows[t%8][cut%20]};}
function step(t,q,c){const lo=norm(q,constants[t].lo).digits,hi=norm(q.slice().reverse(),c).digits.reverse();const a=lo.map((v,i)=>v+(t%2?hi[i]:i?hi[i-1]:constants[t].border));return t%4===0?a.slice(1):a;}
const profiles={
6:[[7,10,8,6],[15,0,17,12],[10,6,8,11],[1,13,17,2],[5,12,10],[11,5,1],[1,7,6],[3,14,12],[8,8],[17,16],[8,15],[17,11],[10]],
7:[[7,10,8,7],[15,0,17,14],[10,6,8,13],[1,13,17,6],[5,12,14],[11,5,10],[1,7,6],[3,14,12],[8,8],[17,16],[8,15],[17,11],[10]]};
const rigid={18:[1],19:[6],20:[12],21:[9,5],22:[18,11],23:[16,11],24:[14,3],25:[8,12],26:[17,5],27:[14,13],28:[9,7],29:[17,11],30:[15,4],31:[8,10],32:[18,1],33:[10],34:[1],35:[6],36:[13],37:[12]};
const allowed=[branch],key=s=>s.w+","+s.x+":"+s.q.join(",");
let states=new Map();for(const [w,x]of allowed)for(let y=0;y<19;y++)for(let z=0;z<19;z++)for(let u=0;u<19;u++)for(let v=0;v<19;v++){const q=[7,10,8,w,x,y,z,u,v],s={w,x,q,initial:q,cuts:[],rows:[q],count:1};states.set(key(s),s);}
const levels=[];
for(let t=5;t<37;t++){const next=new Map();let rejected=0;for(const s of states.values())for(const c of [0,1]){const q=step(t,s.q,c),exp=profiles[s.w][t+1-5]||rigid[t+1];if(!exp.every((v,i)=>q[i]===v)){rejected+=s.count;continue;}const phase=t+1;if((phase===11&&q[3]>7)||(phase===19&&!(q[1]===7&&[9,14].includes(q[2])))||(phase===20&&!(q[1]===15&&q[2]===9))||(phase===25&&![10,14].includes(q[2]))||(phase===29&&![12,13].includes(q[2]))||(phase===33&&![1,3,5,7].includes(q[1]))||(phase===35&&![4,8].includes(q[1]))||(phase===36&&![8,17].includes(q[1]))){rejected+=s.count;continue;}const k=key({...s,q});if(next.has(k))next.get(k).count+=s.count;else next.set(k,{w:s.w,x:s.x,q,initial:s.initial,cuts:[...s.cuts,c],rows:[...s.rows,q],count:s.count});}states=next;levels.push({phase:t+1,distinct:states.size,histories:[...states.values()].reduce((a,s)=>a+s.count,0),branches:[...new Set([...states.values()].map(s=>s.w+","+s.x))],rejected});if(!states.size)break;}
return{schema:"P196_THIRD8_DEPTH9_ACCEPTED11_19_25_29_33_V1",status:"COMPUTATIONAL_ONLY",starting_rows:130321,branches:allowed,qualification:"Unconditional steps and retained phase prefixes only. Initial branch list is a diagnostic subset, not a proved exhaustive domain. Counts aggregate complete histories, stored witnesses represent one path per identical current row and branch.",supplier29:"8e7df118cf21be0d6914f7356a2996ebd9fba4c3",levels,witnesses:[...states.values()]};
}
return [[6,1],[6,6],[7,1],[7,5]].map(runBranch);
