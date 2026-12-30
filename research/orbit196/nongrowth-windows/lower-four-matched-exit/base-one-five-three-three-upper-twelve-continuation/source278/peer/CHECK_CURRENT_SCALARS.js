function scalarReview278(source,readerText,H){
 const R=new Function(readerText+";return makeTypeReader;")()();
 function ev(a,E){
  if(a[0]==="num")return Number(a[1]);
  if(a[0]==="id"){if(Object.hasOwn(E,a[1]))return E[a[1]];throw Error("Unbound "+a[1]);}
  if(a[0]!=="op")throw Error("Unexpected AST "+a[0]);
  const x=ev(a[2],E),y=ev(a[3],E);
  switch(a[1]){case"+":return x+y;case"-":return Math.max(0,x-y);case"*":return x*y;case"/":return Math.floor(x/y);case"%":return x%y;case"=":return x===y;case"≠":return x!==y;case"≤":return x<=y;case"<":return x<y;case"≥":return x>=y;case">":return x>y;case"∧":return x&&y;case"∨":return x||y;case"→":return !x||y;default:throw Error(a[1]);}
 }
 const groups=[],failures=[];
 function run(name,assignments,coverage){
  const d=R.declaration(source,name),hyp=d.groups.filter(g=>g.type.trim()!=="Nat");
  const records=assignments.map(E=>{
   const hypotheses=hyp.map(g=>({name:g.name,value:ev(g.ast,E)})),applies=hypotheses.every(h=>h.value),conclusion=ev(d.resultAst,E),pass=!applies||conclusion;
   if(!pass)failures.push({helper:name,assignment:E,hypotheses,conclusion});
   return{assignment:E,applies,conclusion,pass};
  });
  groups.push({helper:name,header:H.fingerprint(d.header),cases:records.length,applicable:records.filter(r=>r.applies).length,passed:records.filter(r=>r.pass).length,coverage,records});
 }
 const first=[];for(let u=0;u<=9;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){const t=2*u+a,r=Math.max(0,2*t+1+b-20);first.push({u,t,r,a,b,c});}
 run("three_three_linear",first,"The q equality forces r<=11; r+20=2*t+1+b forces t<=15; t=2*u+a forces u<=7. The enumerated u0..9 contains this entire derived domain, with exact nonnegative t/r candidates.");
 const br=[];for(let d=0;d<=1;d++)br.push({v:3%10+3+Math.floor((3+d)/10),d});
 run("three_three_B",br,"All reflected d bits; the row uniquely determines v.");
 const cr=[];for(let e=0;e<=1;e++)cr.push({v:7+(6+e)%10,e});
 run("current_C_range",cr,"All e bits; v is uniquely determined by the stated row.");
 const carry=[];for(const v of [13,14])for(let a=0;a<=1;a++)carry.push({v,a});
 run("current_C_carry",carry,"Both permitted C values and both actual incoming carry bits.");
 const short=[];for(let u=0;u<=12;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){const t=u%10+(u+a)%10,r=(t+1)%10+(t+b)%10,q=(r+1)%10+(r+c)%10;short.push({u,t,r,q,a,b,c});}
 run("low011_high101_short_support",short,"All u0..12 from the explicit bound, all a/b/c bits, and the exact uniquely determined T/R/Q rows. All three reflected-high hypotheses are evaluated literally.");
 const twelve=[];for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){const r=5+(4+b)%10,q=(r+1)%10+(r+c)%10;twelve.push({r,q,b,c});}
 run("twelve_zero_reflected_rows",twelve,"All b/c bits with T4; both rHigh and q-nonzero remain hypotheses.");
 const b12=[];for(const q of [1,2])for(let d=0;d<=1;d++)b12.push({q,d,v:q%10+3+Math.floor((q+d)/10)});
 run("one_two_B",b12,"Both actual Q alternatives and all d bits.");
 const c12=[];for(const q of [1,2])for(let e=0;e<=1;e++)for(let f=0;f<=1;f++)c12.push({q,e,f,v:(q+3)%10+(q+3+e)%10});
 run("one_two_C",c12,"All Q1/2 and e/f bits; the actual incoming C carry1 and the exact D-small inequality are retained.");
 const ranges=[];for(const old of [1,2])for(let u=4;u<=9;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){const t=(u+1)%10+(u+a)%10,r=t%10+(t+b)%10;ranges.push({old,u,t,r,a,b,c});}
 run("upper_next_correlated_range",ranges,"The exact statement gives old1/2 and u4..9; all a/b/c bits are covered. No unlisted high-U or high-T premise is added to this helper check.");
 const nine=[];for(const old of [1,2])for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){const t=(9+1)%10+(9+a)%10,r=t%10+(t+b)%10,q=(r+1)%10+(r+c)%10;nine.push({old,t,r,q,a,b,c});}
 run("upper_nine_rows",nine,"Both old Q alternatives and all three bits; all reflected-high hypotheses are evaluated.");
 const withoutHeadTen=[];
 for(const c of [0,1]){const u=12,a=1,b=0,d=0,e=0,f=0,t=u%10+(u+a)%10,r=(t+1)%10+(t+b)%10,q=(r+1)%10+(r+c)%10,B=q%10+3+Math.floor((q+d)/10),C=B%10+(B+e)%10,D=(C+1)%10+(C+f)%10;withoutHeadTen.push({u,t,r,q,a,b,c,d,e,f,B,C,D,local_high101:Math.floor((u+a)/10)===1&&Math.floor((t+b)/10)===0&&Math.floor((r+c)/10)===1,local_small:D<=9,headten_zero:false,qualification:"Necessary local row only; the actual accepted HeadTen13 theorem excludes this reflected-U1 option. No admissible global trajectory is asserted."});}
 return{schema:"p196-source278-independent-closed-scalar-evidence-v1",source:H.fingerprint(source),cases:groups.reduce((n,g)=>n+g.cases,0),applicable:groups.reduce((n,g)=>n+g.applicable,0),passed:groups.reduce((n,g)=>n+g.passed,0),failed:failures.length,groups,failures,without_headten_supplier_local_counterrows:withoutHeadTen,qualification:"Independent DATA over the current stated finite implications only. This is not Lean acceptance or a complete trajectory. No author compatibility inventory, historical suite, provider or native work was executed."};
}
