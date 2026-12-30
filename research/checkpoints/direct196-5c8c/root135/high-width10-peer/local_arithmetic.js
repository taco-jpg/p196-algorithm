function enumerateWidthTen() {
 const div=n=>Math.floor(n/10), digit=n=>n%10, profiles=[];
 function nonGrowing(target) {
  let states=[{mode:"NG",source:[],low:[0],upper:[0]}];
  for(let i=0;i<target.length;i++) {
   const next=[];
   for(const s of states)for(let a=0;a<=18;a++)for(let z=0;z<=1;z++){
    const x=s.low[i],y=s.upper[i];
    if(div(a+z)!==y||digit(a+x)+digit(a+z)!==target[i])continue;
    next.push({mode:"NG",source:[...s.source,a],low:[...s.low,div(a+x)],upper:[...s.upper,z]});
   }
   states=next;
  }
  return states;
 }
 function growing(target) {
  const q0=target[0]+9,states0=[];
  for(let h=0;h<=1;h++)if(div(q0+h)===1&&1+digit(q0)===target[0])
   states0.push({mode:"G",source:[q0],low:[0,div(q0)],upper:[1,h]});
  let states=states0;
  for(let i=1;i<target.length;i++){
   const next=[];
   for(const s of states)for(let a=0;a<=18;a++)for(let z=0;z<=1;z++){
    if(div(a+z)!==s.upper[i]||digit(a+s.low[i])+digit(s.source[i-1]+s.upper[i])!==target[i])continue;
    next.push({mode:"G",source:[...s.source,a],low:[...s.low,div(a+s.low[i])],upper:[...s.upper,z]});
   }
   states=next;
  }
  return states;
 }
 for(const A of [2,4]){
  const target=[A,A,2*A,2*A-1],ng=nonGrowing(target),g=growing(target),physical=[],q0=A+9;
  let examined=0,overflowing=0;
  for(let q1=0;q1<=18;q1++)for(let q2=0;q2<=18;q2++)for(let q3=0;q3<=18;q3++){
   examined++;const q=[q0,q1,q2,q3,q3,q2,q1,q0],carry=[0],out=[];
   for(let i=0;i<8;i++){out.push(digit(q[i]+carry[i]));carry.push(div(q[i]+carry[i]));}
   if(carry[8]!==1)continue;
   overflowing++;out.push(1);
   const image=Array.from({length:4},(_,i)=>out[i]+out[8-i]);
   if(JSON.stringify(image)===JSON.stringify(target))physical.push({q,carry,out,image});
  }
  profiles.push({A,target,non_growing:ng,growing:g,width8_reflection:{examined,overflowing,matches:physical},middle_clash:g.every(s=>s.low[4]===1&&s.upper[4]===0)});
 }
 return {schema:"p196.high1617139.width-ten.independent-local-arithmetic.v1",equations:"Direct floor((a+carry)/10) and remainder; G output digit(q_i+low_i)+digit(q_(i-1)+upper_i), NG output digit(a+low)+digit(a+next_upper). Full width8 q is reflected exactly.",domain:"Only local bounded carry equations and width8 reflected arrays; no orbit query, actual occurrence, or physical-history assertion.",profiles,native_actions:0,orbit_queries:0};
}