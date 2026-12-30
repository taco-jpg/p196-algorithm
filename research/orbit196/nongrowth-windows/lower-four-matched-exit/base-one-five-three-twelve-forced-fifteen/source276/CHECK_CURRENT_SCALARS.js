function scalarReview276(source,readerText,H){
 const R=new Function(readerText+";return makeTypeReader;")()();
 const defs={FiveNonzeroScalarPorts:R.defFrom(source.parent,"FiveNonzeroScalarPorts")};
 function ev(a,E){const k=a[0];if(k==="num")return Number(a[1]);if(k==="id"){if(Object.hasOwn(E,a[1]))return E[a[1]];throw Error("unbound "+a[1]);}
   if(k==="op"){const x=ev(a[2],E),y=ev(a[3],E);switch(a[1]){case"+":return x+y;case"-":return Math.max(0,x-y);case"*":return x*y;case"/":return Math.floor(x/y);case"%":return x%y;case"=":return x===y;case"≠":return x!==y;case"≤":return x<=y;case"<":return x<y;case"≥":return x>=y;case">":return x>y;case"∧":return x&&y;case"∨":return x||y;case"→":return !x||y;default:throw Error(a[1]);}}
   if(k==="app"){let args=[],h=a;while(h[0]==="app"){args.unshift(h[2]);h=h[1];}const d=defs[h[1]];if(h[0]!=="id"||!d||args.length!==d.params.length)throw Error("app");const env={};d.params.forEach((n,i)=>env[n]=ev(args[i],E));return ev(d.ast,env);}throw Error("AST "+k);
 }
 const groups=[],failures=[],upperCounterrows=[];
 function run(name,assignments,coverage){const d=R.declaration(source.current,name);let applicable=0,pass=0;const witnesses=[];
   for(const E of assignments){const propositions=d.groups.filter(g=>g.type.trim()!=="Nat");const hypotheses=propositions.map(g=>({name:g.name,value:ev(g.ast,E)}));const applies=hypotheses.every(x=>x.value);const conclusion=ev(d.resultAst,E);
     if(applies){applicable++;witnesses.push({...E,conclusion});if(!conclusion)failures.push({name,assignment:E,hypotheses,conclusion});}
     if(!applies||conclusion)pass++;
     if(name==="fifteen_forced_by_reflected_b"&&hypotheses.filter(x=>x.name!=="_upperPort").every(x=>x.value)&&!conclusion)upperCounterrows.push({...E,upperPort:ev(propositions.find(x=>x.name==="_upperPort").ast,E),conclusion});
   }
   groups.push({helper:name,checked:assignments.length,applicable,passed:pass,failed:assignments.length-pass,coverage,applicable_rows:witnesses,header_fingerprint:H.fingerprint(d.header)});
 }
 const three=[];for(let u=7;u<=9;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){const t=2*u+a,r=2*t+1+b-20;three.push({u,t,r,a,b,c});}
 run("three_twelve_current",three,"The ports hypothesis with old=3 eliminates its old=4/5 disjuncts and bounds u in7..9. Its equalities uniquely fix t and r. Every actual a/b/c bit is enumerated; q is the literal12 in the statement.");
 function rows(bound){const out=[];for(let u=0;u<=bound;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){const t=u%10+(u+a)%10,r=(t+1)%10+(t+b)%10;out.push({u,t,r,a,b});}return out;}
 run("thirteen_high_eleven",rows(13),"All natural u allowed by u<=13 and every a/b bit. The two row equalities uniquely determine t,r; no bound on an unenumerated free variable is assumed.");
 run("sixteen_high_eleven_small_r",rows(16),"All natural u allowed by u<=16 and every a/b bit, with t,r uniquely defined by the statement's rows.");
 const small=[];for(let e=0;e<=1;e++)for(let f=0;f<=1;f++)small.push({e,f,z:4%10+(4+e)%10});
 run("four_small_c_nine",small,"All e/f bits; the row equality uniquely fixes z. The actual D-small inequality is evaluated as stated.");
 const final=[];for(let u=0;u<=16;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let d=0;d<=1;d++)for(let e=0;e<=1;e++){const t=u%10+(u+a)%10,r=(t+1)%10+(t+b)%10,q=r%10+(r+c)%10,z=q%10+1+Math.floor((q+d)/10);final.push({u,t,r,q,z,a,b,c,d,e});}
 run("fifteen_forced_by_reflected_b",final,"All u in0..16 and all five a/b/c/d/e bits. Exact t/r/q/B rows uniquely determine the remaining natural variables; the actual upperPort implication is retained.");
 return {schema:"p196-source276-independent-scalar-implications-v1",source:H.fingerprint(source.current),parent:H.fingerprint(source.parent),total_cases:groups.reduce((n,g)=>n+g.checked,0),applicable_cases:groups.reduce((n,g)=>n+g.applicable,0),passed:groups.reduce((n,g)=>n+g.passed,0),failed:failures.length,groups,failures,without_upper_supplier_counterrows:upperCounterrows,qualification:"New closed arithmetic checks only. These rows verify the scalar implications over the explicitly justified finite domains; they are neither complete trajectories nor Lean kernel acceptance. The author's22 rows and all historical suites were not rerun.",native_executions:0};
}