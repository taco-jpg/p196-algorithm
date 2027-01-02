// Exact inverse GF carry factorization and two-layer period obstruction.
// No all-time existence claim; no Lean receipt.
const rows=[[18,9,2,9,18,0,9,16,9,0],[8,12,12,8,9,10,6,6,10,9],[18,5,5,18,9,0,13,13,0,9],[8,14,10,14,8,10,4,8,4,10]];
const bits=[0,1], range=n=>Array.from({length:n},(_,i)=>i);
const z=(q,a,b)=>[q,a,b,+(q+a>=10),+(q+b>=10)];
const f=([q,a,b,u,v])=>2*q+a+b-10*(u+v);
const g=([q,a,b,u,v],[p,d,e,w,x])=>q-10*u+v+p-10*x+w;
const check=(b,msg)=>{if(!b)throw Error(msg)};
const P=rows.map(r=>{
  const sol=[];
  for(const a of bits)for(const b of bits){
    const low=[a],high=[b];
    for(let i=0;i<10;i++){low.push(+(r[9-i]+low[i]>=10));high.push(+(r[i]+high[i]>=10))}
    if(low[10]===a&&high[10]===b)sol.push(r.map((q,j)=>z(q,low[9-j],high[j])));
  }
  check(sol.length===1,"unique cyclic carries");return sol[0];
});
const candidates=I=>range(19).flatMap(q=>bits.map(a=>z(q,a,I[4]))).filter(O=>O[3]===I[1]);
const intersect=sets=>[...sets[0]].filter(x=>sets.every(s=>s.has(x)));
function options(I){
  const T=I.length,N=T/2, ev=[],od=[];
  for(let t=0;t<T;t++){
    const C=candidates(I[t]);
    if(t%2===0)ev.push(C.filter(O=>g(I[t],O)===I[(t+1)%T][0]));
    else od.push(C);
  }
  return range(N).map(j=>od[(j+N-1)%N].flatMap(A=>ev[j].filter(B=>f(A)===B[0]).map(B=>[A,B])));
}
function run(){
  const result=[];
  for(let j=0;j<10;j++){
    const I=range(40).map(t=>P[t%4][(j+Math.floor((t+1)/4))%10]);
    const pairs=options(I);
    check(pairs.filter(p=>p.length===1).length===2&&pairs.filter(p=>p.length===2).length===18,"pair factorization");
    const Q1=pairs.map(ps=>new Set(ps.map(([X,Y])=>Y[0])));
    check(Q1.every(s=>s.size===1),"first layer G coefficient forced");
    const Q2=pairs.map((ps,k)=>{
      const S=new Set();
      for(const [X,Y] of ps)for(const [Z,V] of pairs[(k+1)%20])
        for(const O of candidates(Y))if(g(Y,O)===Z[0])S.add(O[0]);
      return S;
    });
    for(const Q of [Q1,Q2]){
      check(Q.every(s=>s.size>0),"nonempty projected domain");
      for(const d of [1,2,4,5,10]){
        const groups=range(d).map(r=>intersect(Q.filter((_,k)=>k%d===r)));
        check(groups.some(s=>s.length===0),"proper divisor excluded");
      }
      check(range(4).every(r=>intersect(Q.filter((_,k)=>k%4===r)).length===0),"all 8-period residue intersections empty");
    }
    result.push({offset:j,first:pairs.reduce((p,x)=>p*x.length,1),secondDomains:Q2.map(s=>[...s].sort((a,b)=>a-b))});
  }
  return result;
}
console.log(JSON.stringify(run(),null,2));
