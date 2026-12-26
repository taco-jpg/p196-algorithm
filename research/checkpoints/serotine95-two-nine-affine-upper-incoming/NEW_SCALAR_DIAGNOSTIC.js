function diagnoseNewTwoNineScalars() {
  const checks=[];
  const ng=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
  function add(name,range,predicate,conclusion){let assignments=0,antecedents=0;const failures=[],solutions=[];for(const row of range()){assignments++;if(predicate(...row)){antecedents++;solutions.push(row);if(!conclusion(...row))failures.push(row);}}checks.push({name,assignments,antecedents,failures,solutions});}
  function* tuples(n,k,p=[]){if(k===0){yield p;return;}for(let i=0;i<n;i++)yield* tuples(n,k-1,[...p,i]);}
  function* withX(k){for(let x=0;x<=18;x++)for(const bs of tuples(2,k))yield [x,...bs];}
  add("ng_second_nine_affine",()=>withX(3),(x,a,b,c)=>ng(x,0,0,9+5*a,b,c),(x,a,b,c)=>x===4+3*a&&b===0&&c===1-a);
  add("ng_zero_one_thirteen_plus_bit",()=>withX(3),(x,z,b,c)=>ng(x,0,1,13+z,b,c),(x,z,b,c)=>x===16+z&&b===1&&c===1-z);
  add("ng_zero_zero_thirteen",()=>withX(2),(x,b,c)=>ng(x,0,0,13,b,c),(x,b,c)=>x===6&&b===0&&c===1);
  add("growing_second_nine_affine",()=>withX(3),(x,a,b,c)=>b===Math.floor((x+c)/10)&&(x+1)%10+(11+b)%10===9+5*a,(x,a,b,c)=>a===0&&x===7+9*b);
  add("growing_third_thirteen_plus_bit",()=>withX(4),(x,z,b,c,h)=>c===Math.floor((x+h)/10)&&(x+b)%10+(7+9*b+c)%10===13+z,(x,z,b,c,h)=>x===6+z+9*c);
  return {schema:"p196-new-two-nine-affine-scalar-diagnostic-v1",scope:"Five new scalar implications only; no old census or native proof execution.",checks,assignments:checks.reduce((s,x)=>s+x.assignments,0),antecedents:checks.reduce((s,x)=>s+x.antecedents,0),failures:checks.reduce((s,x)=>s+x.failures.length,0)};
}
