// Exact head2 obstruction for bounded signed alternating digit tape.
const assert=(x,m)=>{if(!x)throw Error(m)};
let V=[],id=new Map(),valid=q=>q[0]>=1&&q[0]<=10&&q[1]>=0&&q[1]<=18&&q[1]-q[0]>=-1&&q[1]-q[0]<=10;
for(let q0=1;q0<=10;q0++)for(let q1=0;q1<=18;q1++)if(valid([q0,q1])){id.set([q0,q1].join(','),V.length);V.push([q0,q1])}
let E=V.map(()=>[]),ar=[];
for(let [i,q] of V.entries())for(let hi of [0,1]){
 let l=[0,+(q[0]>=10)];l.push(+(q[1]+l[1]>=10));
 let h=[0,+(q[1]+hi>=10),hi];h[0]=+(q[0]+h[1]>=10);
 let a=q.map((v,k)=>(v+l[k])%10),b=q.map((v,k)=>(v+h[k+1])%10);
 let y=h[0]?[a[0]+1,a[1]+b[0]]:[a[0]+b[0],a[1]+b[1]],j=id.get(y.join(','));
 if(j!==undefined){E[i].push(j);ar.push({q,y,g:h[0],hi})}
}
let live=new Set(V.map((v,i)=>i)),round=[];
while(live.size){let n=new Set([...live].filter(i=>E[i].some(j=>live.has(j))));round.push(n.size);assert(n.size<live.size,'unexpected live set');live=n}
assert(V.length===117&&ar.length===91&&round.join(',')==='52,31,24,20,17,14,11,9,7,5,4,3,2,1,0','exact receipt');
console.log(JSON.stringify({states:V.length,edges:ar.length,round,live:0,scope:'head2 only; range [-1,10], any F/G true local high carry'}));
