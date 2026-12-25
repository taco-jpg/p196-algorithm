const forward = function forwardPrefix(s,e){let x=0;const low=s.map(a=>{const d=(a+x)%10;x=Math.floor((a+x)/10);return d;});let y=e;const high=Array(s.length);for(let i=s.length-1;i>=0;i--){high[i]=(s[i]+y)%10;y=Math.floor((s[i]+y)/10);}const g=y;return {p:low.map((d,i)=>d+(g===0?high[i]:(i===0?1:high[i-1]))),g};};
const cases = [{"tag":"seven","previous":[10,6,9,2,2,3],"current":[1,7,15,11,4,5],"seventh":7,"lo":3,"hi":14,"out":[0,1]},{"tag":"fourteen","previous":[10,6,9,2,2,4],"current":[1,7,15,11,4,6],"seventh":14,"lo":0,"hi":9,"out":[14,15,16,17,18]}];
function analyze(c) {
  const incoming=[];
  for(let a=0;a<19;a++) for(let b=0;b<19;b++) for(let bit=0;bit<2;bit++) {
    const initial=c.previous.concat(a,b), q=forward(initial,bit).p;
    if(q.slice(0,6).every((v,i)=>v===c.current[i]) && q[6]===c.seventh) incoming.push({initial,bit,final:q});
  }
  const future=[];
  for(let b=0;b<19;b++) { let states=[c.current.concat(c.seventh,b)];
    for(let i=0;i<6;i++) states=states.flatMap(w=>[forward(w,0).p,forward(w,1).p]);
    future.push({eighth:b,low:states.filter(w=>w.every(v=>v<=9))});
  }
  return {case:c,incoming,future};
}
console.log(JSON.stringify(cases.map(analyze)));
