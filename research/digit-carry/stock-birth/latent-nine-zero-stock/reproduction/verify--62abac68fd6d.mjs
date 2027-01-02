console.log(JSON.stringify((()=>{
const F=n=>n+BigInt([...String(n)].reverse().join('')),A='475986527',AR='725689574',M='87169396178',B='1576237031131',BR='1311307326751',M1='1869074664709681';
function seed(a,b,v){let w='77'+'27'.repeat(v)+'7',z='0'.repeat(a)+w+'0'.repeat(b);return 10n*BigInt(A+z+M+[...z].reverse().join('')+AR)}
function target(a,b,v){let z='0'.repeat(a-5)+'132231'+'0'.repeat(2*v-4)+'132231'+'0'.repeat(b-5);return 10n*BigInt(B+z+M1+[...z].reverse().join('')+BR)}
function row(n){let s=String(n),W=s.length,m=W>>1,ds=[...s].reverse().map(Number),c=[0],q=[];for(let i=0;i<W;i++)c.push(+(ds[i]+ds[W-1-i]+c[i]>=10));for(let i=0;i<m;i++)q.push(ds[i]+ds[W-1-i]);let b=q.map((v,i)=>(v+c[W-1-i])%10),ports=Array.from({length:m+1},(_,i)=>[c[i],c[W-i],i?b[i-1]:-1]);let j=[...s].findIndex((d,i)=>d!==s[W-1-i]);return {W,q,center:W%2?2*ds[m]:null,g:c[W],ports,witness:[j,j<0?'':s[j],j<0?'':s[W-1-j]]}}
function seq(n){let rows=[];for(let t=0;t<6;t++){rows.push(row(n));if(t<5)n=F(n)}return rows}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),base=seq(seed(10,10,10)),bt=row(target(10,10,10));
if(!eq(base[5].q,bt.q)||base[5].center!==bt.center||base.slice(0,5).map(r=>r.g).join('')!=='00111'||base.some(r=>r.witness[0]<0||r.witness[0]>=15))throw Error('base');
let ports=[];for(let cut of [15,32,49]){for(let t=0;t<5;t++)if(!eq(base[t].ports[cut],base[t].ports[cut+1])||base[t].q[cut]!==base[t].q[cut-1])throw Error('port');ports.push([cut,base.map(r=>r.q[cut]),base.slice(0,5).map(r=>r.ports[cut])])}
let checks=[];for(let [a,b,v]of [[10,10,10],[11,10,10],[10,11,10],[10,10,11],[15,12,14],[12,18,25],[27,30,50],[50,11,100]]){let rs=seq(seed(a,b,v)),tt=row(target(a,b,v));if(!eq(rs[5].q,tt.q)||rs[5].center!==tt.center)throw Error('target');for(let t=0;t<6;t++){let q=base[t].q.slice();for(let [cut,n]of [[49,b-10],[32,2*(v-10)],[15,a-10]])q.splice(cut,0,...Array(n).fill(base[t].q[cut]));if(!eq(q,rs[t].q)||base[t].center!==rs[t].center||base[t].g!==rs[t].g||!eq(base[t].witness,rs[t].witness))throw Error('pump');}checks.push([a,b,v,rs.map(r=>r.W)])}
return {ports,rows:base.map(r=>({W:r.W,q:r.q,center:r.center,g:r.g,witness:r.witness})),checks};})(),null,2));
