"use strict";
// Bounded complete-word witness search; no native proof acceptance is claimed.
// nextPair and trial are reused from original blob610c35d9d4f1e0dc470689be7072b1855e900f71.
function nextPair(q) {
  let c=0;
  const digits=[];
  for(const a of q) {
    const v=a+c;
    digits.push(v%10);
    c=Math.floor(v/10);
  }
  const carry=c;
  if(c!==0) digits.push(c);
  const L=digits.length;
  return {carry, q:digits.map((a,i)=>a+digits[L-1-i])};
}
function trial(half) {
  let q=[...half,...half.slice().reverse()];
  const states=[q];
  const carries=[];
  for(let t=0;t<5;t++) {
    const r=nextPair(q);
    carries.push(r.carry);
    q=r.q;
    states.push(q);
  }
  return {half, carries, widths:states.map(q=>q.length), states,
    ok:carries.join(",")==="1,1,0,0,0" && q.every(a=>a<=9)};
}
function initialSearch() {
  let tested=0, found=null;
  outer: for(let a=0;a<=18;a++)
    for(let b=0;b<=18;b++)
      for(let c=0;c<=18;c++) {
        const result=trial([9,9,10,9,9,9,4,a,b,...Array(7).fill(c)]);
        tested++;
        if(result.ok) { found=result; break outer; }
      }
  return {pattern:"[9,9,10,9,9,9,4,a,b,c,c,c,c,c,c,c] ++ reverse",parameter_range:[0,18],tested,maximum_trials:19**3,found};
}
function numericControl(result) {
  const q=result.states[0], L=q.length;
  let digits=null,n=null,attempts=0,split=null;
  outer:for(let d1=0;d1<=9;d1++)for(let d2=1;d2<=9;d2++) {
    const ds=Array(L).fill(0);
    for(let i=0;i<L/2;i++){const a=Math.max(0,q[i]-9);ds[i]=a;ds[L-1-i]=q[i]-a;}
    ds[0]=1;ds[L-1]=q[0]-1;
    ds[1]=d1;ds[L-2]=q[1]-d1;
    ds[2]=d2;ds[L-3]=q[2]-d2;
    attempts++;
    const value=BigInt(ds.slice().reverse().join(""));
    if(value%11n===0n){digits=ds;n=value;split={d1,d2};break outer;}
  }
  if(digits===null)throw Error("No decimal realization found in declared finite split search");
  const reverse=value=>BigInt(value.toString().split("").reverse().join(""));
  const orbit=[n];for(let t=0;t<6;t++)orbit.push(orbit[t]+reverse(orbit[t]));
  const palindromes=orbit.map(value=>value===reverse(value));
  const pairedRows=orbit.slice(0,6).map(value=>{const ds=value.toString().split("").reverse().map(Number);return ds.map((d,i)=>d+ds[ds.length-1-i]);});
  const rowsMatch=pairedRows.every((row,t)=>JSON.stringify(row)===JSON.stringify(result.states[t]));
  return {number:n.toString(),digits,mod11:Number(n%11n),nonzero_units:digits[0]>0,leading:digits[L-1],split,split_attempts:attempts,orbit:orbit.map(String),numeric_widths:orbit.map(v=>v.toString().length),palindromes,first_palindrome:palindromes.findIndex(Boolean),all_saved_rows_match_numeric_history:rowsMatch};
}
const oldHalves={"4":[9,9,10,9,9,4,0,5,4,4,4,4,4,4,4],"7":[9,9,10,9,9,7,0,0,0,0,0,0,0,0,0]};
const seeds={};
for(const x of [4,7]) {
  const half=oldHalves[x];
  seeds[x]=trial([...half.slice(0,5),9,...half.slice(5)]);
}
const search=initialSearch();
if(!search.found || !seeds[7].ok) throw Error("Expected exact controls were not reproduced");
const controls={4:search.found,7:seeds[7]};
for(const [x,r] of Object.entries(controls)) {
  r.numeric=numericControl(r);
  if(!r.numeric.all_saved_rows_match_numeric_history || r.numeric.first_palindrome!==6)
    throw Error("Numeric linkage or first hit failed for marker"+x);
}
const summarizeSeed=r=>({half:r.half,carries:r.carries,widths:r.widths,ok:r.ok,maximum_fifth:Math.max(...r.states[5]),fifth_high_positions:r.states[5].flatMap((value,i)=>value>9?[i]:[])});
const result={
  schema:"p196-j6-nonempty-collar-controls-v1",
  status:"Computational evidence only; the accompanying Lean source awaits compilation.",
  scope:"Complete symmetric width32 sources with first low marker at j6. This does not assert reachability from196.",
  original_search_blob:"610c35d9d4f1e0dc470689be7072b1855e900f71",
  seed_trials:Object.fromEntries(Object.entries(seeds).map(([x,r])=>[x,summarizeSeed(r)])),
  bounded_x4_search:{pattern:search.pattern,parameter_range:search.parameter_range,tested:search.tested,maximum_trials:search.maximum_trials},
  controls
};
console.log(JSON.stringify(result,null,2));
