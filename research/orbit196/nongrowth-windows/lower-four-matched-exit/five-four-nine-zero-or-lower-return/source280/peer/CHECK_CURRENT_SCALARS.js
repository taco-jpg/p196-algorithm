function scalarReview280(current,parent,readerText,H){
 const R=new Function(readerText+";return makeTypeReader;")()(),defs={FiveNonzeroScalarPorts:R.defFrom(parent,"FiveNonzeroScalarPorts")};
 function ev(a,E){if(a[0]==="num")return Number(a[1]);if(a[0]==="id"){if(Object.hasOwn(E,a[1]))return E[a[1]];throw Error("Unbound "+a[1]);}
  if(a[0]==="app"){let args=[],head=a;while(head[0]==="app"){args.unshift(head[2]);head=head[1];}const d=defs[head[1]];if(!d||args.length!==d.params.length)throw Error("Application");const env={};d.params.forEach((n,i)=>env[n]=ev(args[i],E));return ev(d.ast,env);}
  if(a[0]!=="op")throw Error("AST "+a[0]);const x=ev(a[2],E),y=ev(a[3],E);
  switch(a[1]){case"+":return x+y;case"-":return Math.max(0,x-y);case"*":return x*y;case"/":return Math.floor(x/y);case"%":return x%y;case"=":return x===y;case"≠":return x!==y;case"≤":return x<=y;case"<":return x<y;case"≥":return x>=y;case">":return x>y;case"∧":return x&&y;case"∨":return x||y;case"→":return !x||y;default:throw Error(a[1]);}
 }
 const groups=[],failures=[];
 function run(name,assignments,coverage){const d=R.declaration(current,name),props=d.groups.filter(g=>g.type.trim()!=="Nat");const records=assignments.map(E=>{const hypotheses=props.map(g=>({name:g.name,value:ev(g.ast,E)})),applies=hypotheses.every(h=>h.value),conclusion=ev(d.resultAst,E),pass=!applies||conclusion;if(!pass)failures.push({name,assignment:E,hypotheses,conclusion});return{assignment:E,applies,conclusion,pass};});groups.push({helper:name,header:H.fingerprint(d.header),cases:records.length,applicable:records.filter(r=>r.applies).length,passed:records.filter(r=>r.pass).length,coverage,records});}
 const selected=[];for(let u=10;u<=11;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){const t=2*u+a-20,r=2*t+1+b;selected.push({u,t,r,a,b,c});}
 run("four_nine_current",selected,"Old4 selects exactly the middle disjunct of the literal parent ports and bounds u10..11. Its equations determine t/r; all actual bits are enumerated with literal Q9.");
 const first=[];for(let u=9;u<=15;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){const t=(u+1)%10+(u+a)%10,r=t%10+(t+b)%10,q=r%10+(r+c)%10;first.push({u,t,r,q,a,b,c});}
 run("high111_low100_fourteen",first,"The stated u<=15 and highU1 with a<=1 imply9<=u. All such u and a/b/c bits are covered; T/R/Q are the exact physical rows.");
 const nine=[];for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){const t=0+(9+a)%10,r=t%10+(t+b)%10,q=r%10+(r+c)%10;nine.push({t,r,q,a,b,c});}
 run("high011_low100_nine",nine,"All actual a/b/c bits at literal U9; every reflected-high hypothesis is retained.");
 const lower=[];for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){const t=18,r=t%10+(t+b)%10,q=r%10+(r+c)%10;lower.push({t,r,q,b,c});}
 run("lower_eight_rows",lower,"The head-reflected-one premise has already fixed a1 in this statement. All remaining b/c bits and their exact physical rows are covered.");
 const residues=[];for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){const q=12+2*b+c,v=q%10;residues.push({q,v,b,c});}
 run("lower_eight_small_support",residues,"All b/c bits; the actual B=Q%10 and B%5 residue0/1/4 are evaluated exactly.");
 const bj=[];for(let d=0;d<=1;d++)bj.push({d,v:9%10+4+Math.floor((9+d)/10)});
 run("four_nine_b",bj,"Both d bits; the actual inherited smallness residue fixes d1 and B14.");
 const qhigh=[];for(let d=0;d<=1;d++)qhigh.push({d});
 run("nine_reflected_one",qhigh,"Both actual reflected Q carry bits with the literal high1 equation.");
 const u=8,a=0,b=0,c=1,t=(u+1)%10+(u+a)%10,r=t%10+(t+b)%10,q=r%10+(r+c)%10,B=q%10; const localWithoutHeadten={u,t,r,q,a,b,c,B,high011:Math.floor((u+a)/10)===0&&Math.floor((t+b)/10)===1&&Math.floor((r+c)/10)===1,B_residue4:B%5===4,headten_lower_reflected_one:a===1,qualification:"This satisfies only the listed local row/phase-residue constraints. It is not a full admissible history; the actual accepted HeadTen13 supplier excludes a0."};
 return{schema:"p196-source280-independent-closed-scalar-evidence-v1",source:H.fingerprint(current),parent:H.fingerprint(parent),cases:groups.reduce((n,g)=>n+g.cases,0),applicable:groups.reduce((n,g)=>n+g.applicable,0),passed:groups.reduce((n,g)=>n+g.passed,0),failed:failures.length,groups,failures,without_headten_local_counterrow:localWithoutHeadten,qualification:"Current independent AST evaluation of the explicitly bounded scalar statements. The author's156-cell screen was not rerun. No full trajectory, Lean acceptance, or native/provider execution is asserted."};
}
