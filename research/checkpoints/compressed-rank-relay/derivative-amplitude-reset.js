// Exact original decimal reversal, independent of Lean implementation.
"use strict";
const assert=(x,msg)=>{if(!x)throw Error(msg)};
const pow=n=>10n**BigInt(n);
const rep=(d,n)=>String(d).repeat(n);
const rev=n=>BigInt([...String(n)].reverse().join(""));
const raw=n=>{const d=String(n);return [...d].map((x,i)=>Number(x)+Number(d[d.length-1-i]));};
let cases=0,columns=0;
function runShape(h,g,mid){return [h,...(mid.length?[g,...mid,g,h]:[])];}
function check(j,runs,gaps){
  assert(runs.length===gaps.length+1,"shape");
  assert(runs.every((v,i)=>v===runs[runs.length-1-i]),"pal runs");
  assert(gaps.every((v,i)=>v===gaps[gaps.length-1-i]),"pal gaps");
  let mask="";
  for(let i=0;i<runs.length;i++){
    mask+=rep(1,runs[i]+4);
    if(i<gaps.length)mask+=rep(0,gaps[i]+4);
  }
  let S=BigInt(mask)*pow(j), m=2*j+mask.length+1, p=m+1-j;
  let a=22n*pow(m+1)-121n*pow(p)+30393n*S-11n*pow(j)-88n;
  let b=22n*pow(m+1)-142n*pow(p)+59400n*S+pow(j)-88n;
  const make=(star)=>{
    let d=String(22n*pow(j-2)-1n);
    for(let i=runs.length-1;i>=0;i--){
      const hi=i===runs.length-1?(star?"2399":"1276"):(star?"6599":"3376");
      const lo=i===0?(star?"3400":"6611"):(star?"3400":"6623");
      d+=hi+rep(9,runs[i])+lo;
      if(i>0)d+=rep(0,gaps[i-1]);
    }
    return BigInt(d+String(pow(j)-88n).padStart(j,"0"));
  };
  assert(make(false)===a && make(true)===b,"canonical word arithmetic");
  assert(String(a).length===m+3 && String(b).length===m+3,"true width");
  assert(a!==rev(a)&&b!==rev(b),"literal safety");
  assert(raw(a).join(",")===raw(b).join(","),"all mirrored columns");
  const y=44n*pow(m+1)-242n*pow(p)+59796n*S-22n*pow(j)-176n;
  assert(a+rev(a)===y&&b+rev(b)===y,"exact next");
  assert(rev(b)===22n*pow(m+1)-100n*pow(p)+396n*S-23n*pow(j)-88n,"reverse partner");
  assert(y!==rev(y),"shared next safety");
  cases++;columns+=String(a).length;
}
for(let j of [3,4,6,9,20])for(let h of [0,1,4,16])for(let g of [0,2,6]){
 check(j,[h],[]);
 check(j,[h,h],[g]);
 check(j,[h,h+2,h],[g,g]);
 check(j,[h,h+5,h+5,h],[g,g+1,g]);
 check(j,[h,h+3,h+1,h+3,h],[g,g+2,g+2,g]);
}
console.log("PASS cases="+cases+" all mirrored columns="+columns);
