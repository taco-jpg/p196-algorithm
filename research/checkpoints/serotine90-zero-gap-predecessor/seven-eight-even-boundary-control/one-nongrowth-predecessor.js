"use strict";
// Exact nongrowth function from f1add5c7a817b833d07b752380729f5268e7ee3e.
// Only the fixed width30 target is evaluated. No growth or additional-depth call.
function nongrowthPredecessor(target) {
  const n=target.length;
  if(n%2!==0)throw Error("This fixed control has even width");
  let states=[{a:0,b:0,path:[],count:1}];
  const layers=[];
  for(let i=0;i<n/2;i++){
    const next=new Map(),edges=[];
    for(const s of states)for(let x=i===0?1:0;x<=18;x++)for(let highIn=0;highIn<=1;highIn++){
      if(Math.floor((x+highIn)/10)!==s.b)continue;
      const lowOut=Math.floor((x+s.a)/10);
      const lo=x+s.a-10*lowOut,hi=x+highIn-10*s.b;
      if(lo+hi!==target[i])continue;
      const key=lowOut+","+highIn;
      edges.push({from:[s.a,s.b],to:[lowOut,highIn],x,lo,hi});
      if(next.has(key))next.get(key).count+=s.count;
      else next.set(key,{a:lowOut,b:highIn,path:[...s.path,x],count:s.count});
    }
    layers.push({i,target:target[i],states:states.map(s=>({a:s.a,b:s.b,count:s.count})),edges});
    states=[...next.values()];
  }
  const terminals=states.filter(s=>s.a===s.b);
  const witnesses=terminals.map(s=>{const p=[...s.path,...s.path.slice().reverse()];let carry=0;const digits=[];for(const x of p){const y=x+carry;digits.push(y%10);carry=Math.floor(y/10);}const actual=digits.map((x,i)=>x+digits[n-1-i]);return {p,terminalCarry:carry,actual,equals:JSON.stringify(actual)===JSON.stringify(target),state:[s.a,s.b],representedPaths:s.count};});
  return {status:"COMPUTATIONAL_ONLY",target,n,layers,terminals:states,witnesses};
}

const target = [9,9,10,9,9,9,9,9,4,8,7,5,9,13,2,2,13,9,5,7,8,4,9,9,9,9,9,10,9,9];
const expectedPredecessor = [4,9,15,4,4,9,9,9,12,3,13,12,9,6,1,1,6,9,12,13,3,12,9,9,9,4,4,15,9,4];
const dp = nongrowthPredecessor(target);
if (!dp.witnesses.length) throw Error("No witness for the assigned fixed word");
const selected = dp.witnesses[0];
const p = selected.p;
if (JSON.stringify(p) !== JSON.stringify(expectedPredecessor)) {
  throw Error("The fixed first predecessor changed");
}
let c = 0;
const carries = [0], digits = [];
for (const x of p) {
  const sum = x+c;
  digits.push(sum%10);
  c = Math.floor(sum/10);
  carries.push(c);
}
const actual = digits.map((x,i) => x+digits[p.length-1-i]);
const value = p.reduceRight((n,x) => 10n*n+BigInt(x),0n);
const checks = {
  exact_width:p.length===30,
  positive_outer:p[0]>0,
  bounded:p.every(x=>0<=x&&x<=18),
  symmetric:p.every((x,i)=>x===p[p.length-1-i]),
  terminal_zero:c===0,
  complete_target:JSON.stringify(actual)===JSON.stringify(target),
  exact_value:value.toString()==="505450002442961170334299945594"
};
if (Object.values(checks).some(x=>!x)) throw Error("Complete fixed predecessor check failed");
console.log(JSON.stringify({
  status:"ONE_FIXED_WORD_NONGROWTH_PREDECESSOR_PASS",
  target,predecessor:p,carries,digits,actual,
  predecessor_value:value.toString(),
  predecessor_mod9:Number(value%9n),predecessor_mod3:Number(value%3n),
  predecessor_mod11:Number(value%11n),checks,dp,
  growth_predecessor_evaluated:false,additional_inverse_depths_evaluated:0,
  actual196_reachability_claimed:false,lean_status:"UNCOMPILED"
},null,2));
