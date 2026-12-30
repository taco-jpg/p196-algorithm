function scalarSource279(current,parent,readerText,H){
 const R=new Function(readerText+";return makeTypeReader;")()();
 const defs={FiveNonzeroScalarPorts:R.defFrom(parent,"FiveNonzeroScalarPorts")};
 function ev(a,E){if(a[0]==="num")return +a[1];if(a[0]==="id"){if(a[1]==="False")return false;if(a[1]==="True")return true;if(Object.hasOwn(E,a[1]))return E[a[1]];throw Error(a[1]);}
 if(a[0]==="op"){const x=ev(a[2],E),y=ev(a[3],E);switch(a[1]){case"+":return x+y;case"-":return Math.max(0,x-y);case"*":return x*y;case"/":return Math.floor(x/y);case"%":return x%y;case"=":return x===y;case"≠":return x!==y;case"≤":return x<=y;case"<":return x<y;case"≥":return x>=y;case">":return x>y;case"∧":return x&&y;case"∨":return x||y;case"→":return !x||y;default:throw Error(a[1]);}}
 if(a[0]==="app"){let args=[],h=a;while(h[0]==="app"){args.unshift(h[2]);h=h[1];}const d=defs[h[1]];if(h[0]!=="id"||!d||args.length!==d.params.length)throw Error("app");const e={};d.params.forEach((n,i)=>e[n]=ev(args[i],E));return ev(d.ast,e);}throw Error("AST "+a[0]);}
 const groups=[],failures=[];
 function run(name,assignments,coverage,contradiction=false){const d=R.declaration(current,name),records=[];for(const E of assignments){const hyp=d.groups.filter(g=>g.type.trim()!=="Nat").map(g=>({name:g.name,value:ev(g.ast,E)}));const applied=hyp.every(g=>g.value),conclusion=ev(d.resultAst,E);let pass;
 if(contradiction){pass=hyp.filter(g=>g.name!=="small").every(g=>g.value)&&hyp.find(g=>g.name==="small").value===false;}
 else pass=!applied||conclusion;
 const row={assignment:E,applies:applied,conclusion,pass,...(contradiction?{all_other_hypotheses:true,small_is_false:!hyp.find(g=>g.name==="small").value}: {})};records.push(row);if(!pass)failures.push({helper:name,...row,hypotheses:hyp});}
 groups.push({helper:name,coverage,mode:contradiction?"all_other_premises_force_small_false":"implication",cases:records.length,applicable:records.filter(x=>x.applies).length,passed:records.filter(x=>x.pass).length,header:H.fingerprint(d.header),records});}
 const first=[];for(let u=12;u<=14;u++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){const t=2*u+a-20,r=2*t+1+b;first.push({u,t,r,a,b,c});}
 run("five_fifteen_current",first,"The old5 ports bound u12..14 and uniquely determine t/r. All a/b/c bits are enumerated with literal q15.");
 function utr(lo,hi){const out=[];for(let u=lo;u<=hi;u++)for(let a=0;a<2;a++)for(let b=0;b<2;b++){const t=(u+1)%10+(u+a)%10,r=t%10+(t+b)%10;out.push({u,t,r,a,b});}return out;}
 run("nine_from_two_high_zero",utr(8,9),"8<=u and highU0 force u8 or9. All a/b bits and uniquely fixed t/r are covered.");
 run("return_candidates",utr(0,9),"HighU0 implies u<=9. All natural u0..9 and actual a/b bits are covered; t/r are uniquely fixed by the rows.");
 run("seventeen_row",[0,1].map(c=>({q:19%10+(18+c)%10,c})),"The bit c determines the exact row q.");
 function bad(qs,terminal){const out=[];for(const v0 of qs)for(let d=0;d<2;d++)for(let e=0;e<2;e++)for(let f=0;f<2;f++)for(let g=0;g<2;g++){
 const q=terminal?13:v0,previous=terminal?v0:18,z=(q+1)%10+(previous+Math.floor((q+d)/10))%10,v=(z+1)%10+(z+e)%10;
 out.push(terminal?{previous,z,v,d,e,f,g}:{q,z,v,d,e,f,g});}return out;}
 run("large_return_not_small",bad([17,18],false),"All q17/18 and all four remaining bits. Exact rows determine B/C; every row contradicts the stated D-small inequality.",true);
 run("terminal_return_not_small",bad([17,18],true),"All previous Q17/18 and all four remaining bits at literal current Q13. Exact B/C rows always contradict D-small.",true);
 run("small_return_rows",utr(0,3),"All u0..3 and a/b bits. The actual modular rows imply the exported affine T/R rows and T<=8.");
 const corr=[];for(let u=0;u<=3;u++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){const t=2*u+1+a,r=2*t+b,high=Math.floor((r+c)/10),q=17+high;corr.push({u,t,r,a,b,c,high,q});}
 run("small_return_correlations",corr,"All u0..3 and a/b/c bits, with actual reflected R carry and prior Q uniquely fixed by the hypotheses.");
 run("terminal_one_q",[{u:1,t:3,r:6,q:13,a:0,b:0,c:0}],"Terminal Matched1 plus exact head-low000 fixes the only numerical row; no terminal history is asserted.");
 return {schema:"p196-source279-current-closed-scalar-evidence-v1",source:H.fingerprint(current),cases:groups.reduce((n,g)=>n+g.cases,0),passed:groups.reduce((n,g)=>n+g.passed,0),failed:failures.length,groups,failures,qualification:"New author DATA over finite scalar statements only; no Lean execution or full trajectory assertion. All old author/reviewer suites remain unexecuted."};
}