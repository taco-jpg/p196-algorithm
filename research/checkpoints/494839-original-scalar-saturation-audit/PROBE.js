"use strict";
// Exact transcription of the accepted marked-profile fragment definitions.
// Pure finite computation only. A found control cycle is not asserted to occur on literal196.
function normalize(rs,marked=false){
 const out=[];
 for(const [a,n]of rs){if(n===0)continue;const last=out[out.length-1];
  if(last&&last[0]===a)last[1]=(marked&&(last[1]===null||n===null))?null:last[1]+n;
  else out.push([a,n]);}
 return out;
}
const blockCarry=(a,e)=>Math.floor((a+e)/10);
const blockDigit=(a,e)=>(a+blockCarry(a,e))%10;
function labelExit(labels,e){for(const a of labels)e=blockCarry(a,e);return e;}
function context(c){const ls=c.runs.map(r=>r[0]),lo=labelExit(ls,0),
 hi=c.center===null?lo:blockCarry(c.center,lo),
 g=labelExit(ls.slice().reverse(),hi),delay=ls.length?(ls[ls.length-1]+hi)%10:g;
 return{ls,lo,hi,g,delay};}
function fragments(c,marked){
 const {ls,lo,hi,g,delay:finalDelay}=context(c);let l=0,delay=g,out=[];
 for(let j=0;j<c.runs.length;j++){
  const [a,n]=c.runs[j],b=labelExit(ls.slice(j+1).reverse(),hi),
  x=(a+l)%10,y=(a+b)%10,dl=blockDigit(a,l),db=blockDigit(a,b);
  if(n===null){if(g===0)out.push([x+db,1],[dl+db,null],[dl+y,1]);else out.push([x+delay,1],[dl+db,null]);}
  else if(n>0){if(g===0){if(n===1)out.push([x+y,1]);else out.push([x+db,1],[dl+db,n-2],[dl+y,1]);}
   else out.push([x+delay,1],[dl+db,n-1]);}
  l=blockCarry(a,l);delay=y;
 }
 if(g!==0&&c.center!==null)out.push([(c.center+lo)%10+finalDelay,1]);
 const center=g===0?(c.center===null?null:2*((c.center+lo)%10)):(c.center===null?2*finalDelay:null);
 return{runs:normalize(out,marked),center};
}
function successor(c){return fragments(c,true);}
function reference(c,N=3){return{runs:c.runs.map(([a,n])=>[a,n===null?N:n]),center:c.center};}
function stocks(pattern,runs){return pattern.runs.flatMap(([a,n],i)=>n===null?[runs.runs[i]?.[1]??0]:[]);}
function edge(c){const next=successor(c),r=fragments(reference(c),false),
 before=stocks(c,reference(c)),after=stocks(next,r);
 return{next,shift:after.map((x,i)=>x-(before[i]??0))};}
function physical(c){
 const left=c.runs.flatMap(([a,n])=>Array(n).fill(a)),q=left.concat(c.center===null?[]:[c.center],left.slice().reverse());
 const digits=[];let carry=0;for(const a of q){digits.push((a+carry)%10);carry=Math.floor((a+carry)/10);}if(carry)digits.push(carry);
 const paired=digits.map((x,i)=>x+digits[digits.length-1-i]),half=paired.slice(0,Math.floor(paired.length/2));
 return{runs:normalize(half.map(x=>[x,1])),center:paired.length%2?paired[Math.floor(paired.length/2)]:null};
}
function scan(config){
 let starts=0,steps=0,rankDrops=0,bounds=0,cycles=0,exactChecks=0;const samples=[];let witness=null;
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function probe(seed){
  starts++;let c=seed;const rank=seed.runs.filter(x=>x[1]===null).length,seen=new Map(),states=[],sums=[];let total=Array(rank).fill(0);
  for(let t=0;t<=config.maxSteps;t++){
   const key=JSON.stringify(c);
   if(seen.has(key)){cycles++;const j=seen.get(key),d=total.map((x,i)=>x-sums[j][i]),start=states[j],labels=start.runs.filter(x=>x[1]===null).map(x=>x[0]);
    if(labels.some((a,i)=>a!==9&&a!==18&&d[i]!==0)){
     const reserve=2*(t-j)+3,concrete=reference(start,reserve);let endpoint=concrete;for(let k=j;k<t;k++)endpoint=physical(endpoint);
     const fits=endpoint.center===start.center&&endpoint.runs.length===start.runs.length&&endpoint.runs.every(([a,n],i)=>a===start.runs[i][0]&&(start.runs[i][1]===null?n===reserve+d[labelsIndex(start,i)]:n===start.runs[i][1]));
     if(!fits)throw Error("independent whole-row witness verification");
     witness={seed,prefix:j,period:t-j,candidate:start,labels,shift:d,nonnegative:d.every(x=>x>=0),reserve,concreteStart:concrete,concreteEndpoint:endpoint,fullCycle:states.slice(j),sameControl:eq(c,start)};
     return true;
    }break;
   }
   if(t===config.maxSteps)break;
   if(c.runs.length>config.maxRuns||c.runs.some(x=>x[1]!==null&&x[1]>config.maxFinite)){bounds++;break;}
   seen.set(key,t);states.push(c);sums.push(total.slice());
   if(exactChecks<config.physicalChecks){
    const r=reference(c,7),actual=physical(r),expected=fragments(r,false);
    if(!eq(actual,expected))throw Error("whole-row vs fragment mismatch");
    exactChecks++;
   }
   const e=edge(c);steps++;
   if(e.next.runs.filter(x=>x[1]===null).length!==rank){rankDrops++;break;}
   total=total.map((x,i)=>x+e.shift[i]);c=e.next;
  }return false;
 }
 function labelsIndex(c,i){let n=0;for(let j=0;j<i;j++)if(c.runs[j][1]===null)n++;return n;}
 outer:for(let r=1;r<=config.maxInfiniteRuns;r++){
  const build=(ls)=>{if(ls.length===r){for(const center of config.centers){if(probe({runs:ls.map(a=>[a,null]),center}))return true;}return false;}
   for(const a of config.labels){if((ls.length===0&&a===0)||(ls.length&&ls[ls.length-1]===a))continue;if(build(ls.concat(a)))return true;}return false;};
  if(build([]))break outer;
 }
 return{status:witness?"COUNTERPATTERN_FOUND_FINITE_CONTROL_ONLY":"NO_COUNTERPATTERN_WITHIN_EXACT_ENUMERATION",config,counts:{starts,steps,rankDrops,bounds,cycles,exactWholeRowChecks:exactChecks},witness,scope:"No actual literal196 occurrence, no global zero-drift classification, no Lean execution."};
}
return {scan,successor,reference,physical,edge};
