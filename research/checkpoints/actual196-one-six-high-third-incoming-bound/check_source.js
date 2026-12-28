function checkHighThirdBound(I,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),S=I.source,A=I.audit;
 const decls=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index);return{name:m[3],private:!!m[1],full:s.slice(m.index,end).trimEnd()+"\n"};});};
 const ds=decls(S),ps=ds.filter(d=>!d.private),dd=decls(I.helper_source),sd=decls(I.scalar_source);
 const raw=ps.map(d=>d.full.slice(("theorem "+d.name).length,d.full.indexOf(":="))),examples=[...A.matchAll(/^example\b/gm)].map(m=>A.slice(m.index+7,A.indexOf(":=",m.index)));
 add("source full pin",same(H(S),I.source_pin)&&H(S).bytes===8698);
 add("audit full pin",same(H(A),I.audit_pin)&&H(A).bytes===980);
 add("two public endpoints",same(ps.map(d=>d.name),I.names));
 add("complete source/audit raw types",same(raw,I.raw_types)&&same(raw,examples)&&same(raw.map(r=>H(r).bytes),[227,239]));
 for(let i=0;i<2;i++){const head=raw[i].slice(0,raw[i].indexOf(" :\n")),args=[...head.matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));add("complete caller "+i,same(args,I.callers[i])&&A.includes("exact "+I.module+"."+I.names[i]+" "+args.join(" ")));}
 const API=JSON.parse(I.api_file);
 for(const k of["raw_public_types","raw_expanded_types"])add(k,same(Object.values(API[k]),raw));
 for(const k of["full_public_types","full_expanded_types"])add(k,same(Object.values(API[k]),raw.map(r=>r.trim())));
 add("API callers",same(Object.values(API.argument_order),I.callers));
 add("exact two direct imports",same(S.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 add("no untrusted proof command",![S,A].some(s=>/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|run_tac)\b/.test(s)));
 for(const n of I.helper_names)add("literal helper "+n,ds.find(d=>d.name===n)?.full===dd.find(d=>d.name===n)?.full);
 add("literal earlier second scalar",ds.find(d=>d.name==="one_six_second_scalar").full===sd.find(d=>d.name==="one_six_second_scalar").full);
 add("accepted no-growth head bound reused",ps[0].full.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two p L ha hng"));
 add("third cap uses unbounded residue",S.includes("have _hmod : (x+a)%10 < 10 := Nat.mod_lt _ (by decide)"));
 add("same-source maximal four ports",ps[0].full.includes("one_six_third_maximal (p 2) a b c hx2 hab hbb hcb hback2 hemax"));
 add("fourth equation uses same p",ps[0].full.includes("nextColumns p L 3 = (p 3+carry p 3)%10+(p 2+c)%10")&&ps[0].full.includes("[hp2,hl3,hc1,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]"));
 add("actual canonical predecessor and full map",ps[1].full.includes("actual_predecessor k W d hk hcanon hW")&&ps[1].full.includes("hjoin2.trans hthird")&&ps[1].full.includes("simpa only [hjoin3] using hprev3"));
 for(const [key,pin]of[["foundation_source",I.foundation_pin],["prefix_source",I.prefix_pin],["helper_source",I.helper_pin],["scalar_source",I.scalar_pin]])add("complete dependency "+key,same(H(I[key]),pin.hash));
 let capBad=[],maximal=[],second=[];
 for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++){
  const y=(x+a)%10+(5+9*a+b)%10;
  if(y>15)capBad.push([x,a,b,y]);
  if(a===Math.floor((x+b)/10)&&6===(x+1)%10+(10+a)%10)second.push([x,a,b]);
  for(let c=0;c<2;c++)if(b===Math.floor((x+c)/10)&&y===15)maximal.push([x,a,b,c]);
 }
 add("bounded third cap",capBad.length===0&&same(capBad,I.scalar_evidence.cap_bad));
 add("second scalar reused exactly",same(second,[[5,0,0],[5,0,1],[14,1,0],[14,1,1]])&&same(second,I.scalar_evidence.second_scalar_solutions));
 add("maximal third uniquely9/0/1/1",same(maximal,[[9,0,1,1]])&&same(maximal,I.scalar_evidence.third_maximal_solutions));
 add("fourth becomes a single residue",Array.from({length:19},(_,x)=>x%10+(9+1)%10).every(y=>y<=9));
 add("physical width4 and actual width5 retained",raw[0].includes("(_hL : 4 ≤ L)")&&raw[1].includes("(hW : 5 ≤ W)")&&raw[1].includes("Canonical (orbit 196 k) d W"));
 add("native pending and no graph census",I.native_acceptance===false&&I.scalar_evidence.no_graph_census===true);
 return{checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,native_acceptance:false,new_census_executions:0};
}
