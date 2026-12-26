"use strict";
function evaluateIncomingInheritedFields(fields, parsed) {
 const rows=parsed.literalArrays.rows,ds=parsed.literalArrays.ds,
       nums=parsed.numbers.map(BigInt),widths=parsed.widths,clocks=parsed.clocks;
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const val=a=>a.reduceRight((n,x)=>10n*n+BigInt(x),0n);
 const rev=n=>BigInt(n.toString().split("").reverse().join(""));
 const step=n=>n+rev(n),pal=n=>n===rev(n);
 const carry=a=>{const c=[0];for(const x of a)c.push(Math.floor((x+c.at(-1))/10));return c;};
 const next=a=>{const c=carry(a),d=a.map((x,i)=>(x+c[i])%10);if(c.at(-1))d.push(c.at(-1));return d.map((x,i)=>x+d[d.length-1-i]);};
 const pairs={};["u","t","s","r","q","a","b","p"].forEach((n,i)=>pairs[n]=rows[i]);
 pairs.T=next(pairs.p);pairs.g=next(pairs.T);pairs.e=next(pairs.g);pairs.h=next(pairs.e);pairs.k=next(pairs.h);pairs.m=next(pairs.k);
 const cuts=Object.fromEntries(Object.entries(pairs).map(([n,a])=>[n,carry(a)]));
 const get=(a,i)=>a[i]??0;
 const canonical=ds.every((d,i)=>d.length===widths[i]&&d.length>0&&d.at(-1)>0&&d.every(x=>0<=x&&x<=9)&&val(d)===nums[i]);
 const represented=rows.every((r,t)=>r.length===widths[t]&&r.every((x,i)=>x===ds[t][i]+ds[t][ds[t].length-1-i]));
 const admissible=rows.every(r=>r.length>0&&r[0]>0&&r.every((x,i)=>0<=x&&x<=18&&x===r[r.length-1-i])&&(r.length%2===0||r[(r.length-1)/2]%2===0));
 const fullJoins=rows.slice(0,13).every((r,i)=>carry(r).at(-1)===clocks[i]&&widths[i]+clocks[i]===widths[i+1]&&eq(next(r),rows[i+1]));
 const actual=[nums[0]];for(let i=0;i<14;i++)actual.push(step(actual.at(-1)));
 function atom(s) {
   let m;
   if(m=s.match(/^carry (\w+) (\d+) = (\d+)$/))
     return {actual:get(cuts[m[1]],+m[2]),expected:+m[3]};
   if(m=s.match(/^nextWidth (\w+) (\d+) = (\d+)$/))
     return {actual:+m[2]+get(cuts[m[1]],+m[2]),expected:+m[3]};
   if(m=s.match(/^(\w+) (\d+) = (\d+)$/))
     return {actual:get(pairs[m[1]],+m[2]),expected:+m[3]};
   return null;
 }
 const result=fields.map((f,index)=>{
  const s=f.statement.trim();let pass,detail=null,m;
  if(["canonical","full_joins","numeric","moduli","first_palindrome"].includes(f.group)) {
    if(s.includes("Canonical (reachedNumber"))pass=canonical;
    else if(s.includes("columnSum"))pass=represented;
    else if(s.includes("Admissible"))pass=admissible;
    else if(f.group==="full_joins")pass=fullJoins;
    else if(f.group==="numeric"&&s.includes("step (reachedNumber"))pass=nums.slice(0,13).every((n,i)=>step(n)===nums[i+1]);
    else if(f.group==="numeric"&&s.includes("orbit"))pass=actual.slice(0,14).every((n,i)=>n===nums[i]);
    else if(f.group==="numeric"&&s.includes("DecimalDigits.value"))pass=rows.slice(0,13).every((r,i)=>val(r)===nums[i+1]);
    else if(f.group==="moduli")pass=(s.includes("DecimalDigits.value")?rows.map(val):nums).every(n=>n%11n===0n&&n%3n!==0n);
    else if(f.group==="first_palindrome"&&s.includes("¬ Palindrome"))pass=actual.slice(0,14).every(n=>!pal(n));
    else if(f.group==="first_palindrome")pass=pal(actual[14]);
    detail={finiteDomain:f.group==="full_joins"||s.includes("t < 13")?13:14};
  } else if(f.group==="literal_sequences") {
    m=s.match(/=\s*\[([\s\S]+)\]$/);if(!m)throw Error("sequence parse");
    const values=m[1].split(",").map(x=>x.trim());
    pass=s.includes("map controlWidth")?eq(values.map(Number),widths):
      s.includes("map controlClock")?eq(values.map(Number),clocks):
      values.every((n,i)=>BigInt(n)===nums[i])&&values.length===14;
    detail={length:values.length};
  } else if(f.group==="seed") {
    m=s.match(/^reachedNumber 0 = (\d+)$/);if(!m)throw Error("seed parse");
    pass=nums[0]===BigInt(m[1]);detail={actual:String(nums[0])};
  } else if(f.group==="earlier_edges"&&s.startsWith("(∀")) {
    m=s.match(/^\(∀ i, i < (\d+) → nextColumns (\w+) (\d+) i = (\w+) i\)$/);
    if(!m)throw Error("join parse "+s);
    const actual=next(pairs[m[2]]),wanted=pairs[m[4]];
    pass=pairs[m[2]].length===+m[3]&&actual.length===+m[1]&&Array.from({length:+m[1]},(_,i)=>get(actual,i)===get(wanted,i)).every(Boolean);
    detail={source:m[2],target:m[4],columns:+m[1]};
  } else if(f.group==="same_continuation_rows") {
    m=s.match(/^\(∀ i, i < (\d+) → (\w+) i = controlRow (\d+) i\)$/);if(!m)throw Error("same row parse");
    pass=Array.from({length:+m[1]},(_,i)=>get(pairs[m[2]],i)===get(rows[+m[3]],i)).every(Boolean);
    detail={actualRow:m[2],literalRow:+m[3],columns:+m[1]};
  } else if(f.group==="final_small") {
    m=s.match(/^\(∀ i, i < (\d+) → (\w+) i ≤ (\d+)\)$/);if(!m)throw Error("small parse");
    pass=Array.from({length:+m[1]},(_,i)=>get(pairs[m[2]],i)<=+m[3]).every(Boolean);
    detail={columns:+m[1],maximum:Math.max(...pairs[m[2]])};
  } else if((f.group==="target"||f.group==="f8")&&s.startsWith("(∀")) {
    m=s.match(/^\(∀ i, (\d+) ≤ i → i < (\d+) → (\w+) i = (\d+)\)$/);if(!m)throw Error("interval parse");
    pass=Array.from({length:+m[2]-+m[1]},(_,k)=>get(pairs[m[3]],+m[1]+k)===+m[4]).every(Boolean);
    detail={from:+m[1],toExclusive:+m[2],row:m[3],value:+m[4]};
  } else if(f.group==="geometry") {
    m=s.match(/^\((\d+) : Nat\) (≤|=) ([\d*+]+)$/);if(!m)throw Error("geometry parse "+s);
    const rhs=m[3].split("+").reduce((sum,term)=>sum+term.split("*").reduce((p,x)=>p*+x,1),0);
    pass=m[2]==="="?+m[1]===rhs:+m[1]<=rhs;detail={left:+m[1],relation:m[2],right:rhs};
  } else if(f.group==="dynamic_f8_header") {
    const X=pairs.T.length+carry(pairs.T).at(-1);
    const E=next(pairs.g),N=pairs.g.length+carry(pairs.g).at(-1);
    const h=next(E),k=next(h),last=next(k);
    pass=X===53&&N===54&&carry(E).at(-1)===0&&carry(h).at(-1)===0&&carry(k).at(-1)===0&&last.every(x=>x<=9)&&
      E[20]===8&&E[21]===9&&E.slice(21,26).every(x=>x===9)&&E[26]===10;
    detail={X,N,marker:19,exit:26,finalMaximum:Math.max(...last)};
  } else {
    detail=atom(s);if(!detail)throw Error("unhandled field "+(index+1)+" "+f.group+" "+s);
    pass=detail.actual===detail.expected;
  }
  if(typeof pass!=="boolean"||!pass)throw Error("field "+(index+1)+" "+s);
  return {field:index+1,group:f.group,statement:s,pass,detail};
 });
 return {schema:"p196-third-growth-j19-all136-fields-direct-v1",
  status:"ALL_136_FIELDS_DIRECTLY_TRUE_LEAN_NATIVE_PENDING",
  count:result.length,fields:result,firstPalindromeTime:14,
  firstPalindrome:String(actual[14]),actual196_membership:"NOT_ASSERTED"};
}

function evaluateIncoming149Fields(fields,source,parentSource) {
 const decl=(s,n)=>{const m=new RegExp("^def "+n+"\\b[\\s\\S]*?\\n\\n","m").exec(s);if(!m)throw Error(n);return m[0];};
 const arrays=n=>{const out=[];for(const m of decl(parentSource,n).matchAll(/\| (\d+) => \(#\[([^\]]*)\]/g))out[+m[1]]=m[2].split(",").map(Number);return out;};
 const vector=(s,n)=>decl(s,n).match(/#\[([^\]]*)\]/)[1].split(",").map(Number);
 const nums=[];for(const m of decl(parentSource,"controlNumber").matchAll(/\| (\d+) => (\d+)\n/g))nums[+m[1]]=m[2];
 const rd=vector(source,"reachedDigits"),ad=vector(source,"ancestorDigit"),ar=vector(source,"ancestorColumn");
 nums[0]=decl(source,"reachedNumber").match(/\| 0 => (\d+)/)[1];
 const ds=arrays("controlDigit");ds[0]=rd;
 const parsed={literalArrays:{rows:arrays("controlRow"),ds},numbers:nums,widths:vector(parentSource,"controlWidth"),clocks:vector(parentSource,"controlClock")};
 const first=evaluateIncomingInheritedFields(fields.slice(0,136),parsed);
 const ancestor=BigInt(decl(source,"ancestor").match(/:= (\d+)/)[1]);
 const val=a=>a.reduceRight((n,d)=>10n*n+BigInt(d),0n);
 const carry=a=>{const c=[0];for(const x of a)c.push(Math.floor((x+c.at(-1))/10));return c;};
 const pair=d=>d.map((x,i)=>x+d[d.length-1-i]);
 const next=a=>{const c=carry(a),d=a.map((x,i)=>(x+c[i])%10);if(c.at(-1))d.push(c.at(-1));return pair(d);};
 const rev=n=>BigInt(String(n).split("").reverse().join(""));
 const pal=n=>n===rev(n),step=n=>n+rev(n);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const actual=[ancestor];for(let i=0;i<15;i++)actual.push(step(actual.at(-1)));
 const predicates=[
  ad.length===50&&ad.at(-1)>0&&ad.every(x=>0<=x&&x<=9)&&val(ad)===ancestor,
  eq(pair(ad),ar),
  ar.length===50&&ar[0]>0&&ar.every((x,i)=>0<=x&&x<=18&&x===ar[49-i]),
  carry(ar).at(-1)===0,
  ar.length+carry(ar).at(-1)===50,
  eq(next(ar),parsed.literalArrays.rows[0]),
  step(ancestor)===BigInt(nums[0]),
  ancestor%11n===0n,
  ancestor%3n!==0n,
  !pal(ancestor),
  nums.every((n,i)=>actual[i+1]===BigInt(n)),
  actual.slice(0,15).every(n=>!pal(n)),
  pal(actual[15])
 ];
 if(fields.length!==149||predicates.some(x=>!x)||first.count!==136)throw Error("incoming149 field failure");
 const extra=fields.slice(136).map((f,i)=>({field:137+i,group:f.group,statement:f.statement,pass:predicates[i]}));
 return {schema:"p196-j19-one-incoming-all149-direct-v1",status:"ALL_149_FIELDS_DIRECTLY_TRUE_LEAN_NATIVE_PENDING",count:149,fields:[...first.fields,...extra],firstPalindromeTime:15,firstPalindrome:String(actual[15]),canonicalNumbersThroughPalindrome:actual.map(String),scope:{graphCensus:false,native:false,actual196Membership:"NOT_ASSERTED",arbitraryInsertionHistory:"NOT_ASSERTED"}};
}
