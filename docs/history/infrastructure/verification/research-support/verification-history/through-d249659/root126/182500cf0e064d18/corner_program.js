return function analyze(){
  function carry(q){const c=[0];for(const x of q)c.push(Math.floor((x+c[c.length-1])/10));return c;}
  function admissible(q){return q.every((x,i)=>Number.isInteger(x)&&0<=x&&x<=18&&x===q[q.length-1-i]&&((i!==q.length-1-i)||x%2===0));}
  function profile(q){const c=carry(q),R=q.length;return {q,R,admissible:admissible(q),mode:c[R],low:c.slice(1,5),far:[1,2,3,4].map(i=>c[R-i]),emitted:[q[0]%10+1,...[1,2,3].map(i=>(q[i]+c[i])%10+(q[i-1]+c[R-i])%10)]};}
  const corners=[],free=[];
  for(let b=0;b<2;b++){
    corners.push({...profile([16,13,6+9*b,16,6+9*b,13,16]),b,c:1,f:b,kind:"R7"});
    for(let c=0;c<2;c++){
      const B=6+9*b,C=7+9*c;
      corners.push({...profile([16,13,B,C,C,B,13,16]),b,c,f:c,kind:"R8"});
      for(let f=0;f<2;f++)free.push({...profile([16,13,B,C,10*f,C,B,13,16]),b,c,f,kind:"R9"});
    }
  }
  const mirrorFailures=[];
  for(let R=4;R<=6;R++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){
    const h=[16,13,6+9*b,7+9*c],i=R===6?2:1;
    mirrorFailures.push({R,b,c,i,left:h[i],right:h[R-1-i],contradicts:h[i]!==h[R-1-i]});
  }
  return {qualification:"Finite admissible/local-carry examples only; no Canonical orbit occurrence is asserted.",corners,free,mirrorFailures};
};