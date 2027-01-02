console.log(JSON.stringify((()=>{
const F=n=>n+BigInt([...String(n)].reverse().join('')),Rep=(s,n)=>s.repeat(n),modes=['odd','even33','even44'],pA='845544519',pB='915445548',qA='86232767285',qB='58276723268';
function seed(mode,u,v){let mid=mode==='odd'?Rep('43',v)+'4':Rep('43',v)+(mode==='even44'?'44':'')+Rep('34',v);return 10n*BigInt(pA+Rep('8',u)+mid+Rep('8',u)+pB)}
function target(mode,u,v){let mid=mode==='odd'?Rep('2',2*v-3):mode==='even33'?Rep('2',2*v-4)+'1881'+Rep('2',2*v-4):Rep('2',2*v-2)+'66'+Rep('2',2*v-2);return 10n*BigInt(qA+Rep('2',u-1)+'44'+mid+'44'+Rep('2',u-1)+qB)}
function row(n){let s=String(n),W=s.length,m=W>>1,ds=[...s].reverse().map(Number),c=[0],q=[];for(let i=0;i<W;i++)c.push(+(ds[i]+ds[W-1-i]+c[i]>=10));for(let i=0;i<m;i++)q.push(ds[i]+ds[W-1-i]);let b=q.map((v,i)=>(v+c[W-1-i])%10),ports=Array.from({length:m+1},(_,i)=>[c[i],c[W-i],i?b[i-1]:-1]);return {W,q,center:W%2?2*ds[m]:null,g:c[W],ports,ends:[s[0],s[W-1]]}}
function seq(n){let rows=[];for(let t=0;t<5;t++){rows.push(row(n));if(t<4)n=F(n)}return rows}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b)}
function ins(q,a,b){let z=q.slice();z.splice(26,0,...Array(b).fill(q[26]));z.splice(15,0,...Array(a).fill(q[15]));return z}
let result=[];
for(let mode of modes){let v0=mode==='odd'?10:5,base=seq(seed(mode,10,v0)),btarget=row(target(mode,10,v0));if(!same(base[4].q,btarget.q)||base[4].center!==btarget.center)throw Error('target base');
if(base.slice(0,4).map(r=>r.g).join('')!=='0101'||base.some(r=>r.ends[0]===r.ends[1]))throw Error('base clock/unsafe');
let ports=[];for(let cut of [15,26]){for(let t=0;t<4;t++){let r=base[t];if(!same(r.ports[cut],r.ports[cut+1])||r.q[cut]!==r.q[cut-1])throw Error('port');}ports.push([cut,base.map(r=>r.q[cut]),base.slice(0,4).map(r=>r.ports[cut])])}
let checks=[];for(let [du,dv]of [[0,0],[1,0],[0,1],[3,5],[17,23],[50,100]]){let u=10+du,v=v0+dv,b=dv*(mode==='odd'?1:2),rs=seq(seed(mode,u,v)),tar=row(target(mode,u,v));if(!same(rs[4].q,tar.q)||rs[4].center!==tar.center)throw Error('literal target');for(let t=0;t<5;t++){if(!same(rs[t].q,ins(base[t].q,du,b))||rs[t].center!==base[t].center||rs[t].g!==base[t].g||rs[t].ends[0]===rs[t].ends[1])throw Error('pump');}checks.push([u,v,rs.map(r=>r.W)])}
result.push({mode,ports,rows:base.map(r=>({W:r.W,q:r.q,center:r.center,g:r.g,ends:r.ends})),checks});}
return result;})(),null,2));
