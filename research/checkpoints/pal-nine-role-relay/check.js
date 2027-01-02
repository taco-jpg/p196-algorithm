// Exact BigInt sanity checks for all three independent safe Pal-rank1 relay edges.
const rev=n=>BigInt(String(n).split('').reverse().join(''));
const f=n=>n+rev(n),safe=n=>n>0n&&n!==rev(n);
const q=n=>{const s=String(n);return Array.from(s,(d,i)=>Number(d)+Number(s[s.length-1-i])).join(',')};
const assert=(p,m)=>{if(!p)throw Error(m)};
let cases=0,clocks=0,safeRows=0,aliases=0;
for(let h=7;h<=50;h++){
 const P9=BigInt('996'+'3'.repeat(h)+'699');
 const P1=BigInt('18657'+'3'.repeat(h-2)+'75681');
 const P4=BigInt('4889475'+'3'.repeat(h-5)+'5749884');
 const P9b=BigInt('9204882'+'6'.repeat(h-4)+'2884029');
 let n=10n*P9;
 const widths=[String(n).length];
 for(let [target,count] of [[10n*P1,2],[10n*P4,4],[10n*P9b,3]]){
  assert(safe(n),'source');safeRows++;
  for(let i=0;i<count;i++){n=f(n);clocks++;assert(safe(n),'literal age');safeRows++;}
  assert(safe(target)&&q(n)===q(target),'full actual samefold');safeRows++;aliases++;
  assert(f(n)===f(target)&&safe(f(target)),'safe common next');safeRows++;
  widths.push(String(target).length);
  n=target;
 }
 assert(widths[1]===widths[0]+2&&widths[2]===widths[1]+1&&widths[3]===widths[2]+1,'widths');
 n=11n*P9;
 assert(safe(n),'directed source');safeRows++;
 for(let i=0;i<9;i++){n=f(n);clocks++;assert(safe(n),'directed age');safeRows++;}
 assert(n===11n*P9b,'literal return to new cap');
 assert(String(n).length===String(11n*P9).length+4,'actual width gain');
 cases++
}
console.log({cases,clocks,safeRows,aliases})
