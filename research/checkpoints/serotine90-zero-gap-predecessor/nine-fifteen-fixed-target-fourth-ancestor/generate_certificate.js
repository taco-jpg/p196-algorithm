// Finite local-state certificate for the fixed four-row G/NG/NG/NG chain.
function buildFourLayerCarryCertificate() {
  const encode=s=>s[0]*256+s.slice(1).reduce((z,x,i)=>z+x*2**i,0);
  const decode=z=>[Math.floor(z/256),...Array.from({length:8},(_,i)=>Math.floor(z/2**i)%2)];
  const forward=function forward(s,x,qn,an,bn,pn){
 const [prev,ql,qh,al,ah,bl,bh,pl,ph]=s;
 const A=(x+ql)%10+(prev+qh)%10;
 const B=(A+al)%10+(A+an)%10;
 const P=(B+bl)%10+(B+bn)%10;
 const out=(P+pl)%10+(P+pn)%10;
 return{valid:qh===Math.floor((x+qn)/10)&&ah===Math.floor((A+an)/10)&&bh===Math.floor((B+bn)/10)&&ph===Math.floor((P+pn)/10),out,A,B,P,state:[x,Math.floor((x+ql)/10),qn,Math.floor((A+al)/10),an,Math.floor((B+bl)/10),bn,Math.floor((P+pl)/10),pn]};
};
  const target=[9,9,10,9,9,9,9,9,9,9,9,9,9,9,9,9,9,4,8,7,5,9,13,11,11,13,9,5,7,8,4,9,9,9,9,9,9,9,9,9,9,9,9,9,9,10,9,9];
  let current=[2689,2691];
  const stages=[{cut:1,states:current}],checks=[];
  for(let i=1;i<=22;i++){
    const next=new Set();let validEdges=0;
    for(const z of current){const st=decode(z);
      for(let x=0;x<=18;x++)for(let qn=0;qn<2;qn++)for(let an=0;an<2;an++)
      for(let bn=0;bn<2;bn++)for(let pn=0;pn<2;pn++){
        const e=forward(st,x,qn,an,bn,pn);
        if(e.valid&&e.out===target[i]&&(i!==1||e.P===9)){
          next.add(encode(e.state));validEdges++;
        }
      }
    }
    const out=[...next].sort((a,b)=>a-b);
    checks.push({column:i,sourceCount:current.length,targetCount:out.length,validEdges});
    stages.push({cut:i+1,column:i,target:target[i],states:out});current=out;
  }
  return {stages,checks,finalStates:current.map(decode),
    finalPCutsEqual:current.every(z=>decode(z)[7]===decode(z)[8]),
    native:false};
}
