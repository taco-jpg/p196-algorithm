"use strict";
const {H,U}=new Function(input.engine+"return {H,U};")();
const checks=[];
function check(name,pass,evidence=null){checks.push({name,pass:!!pass,evidence});if(!pass)throw Error(name);}
const clean=s=>s.replace(/\/\*[\s\S]*?\*\//g,"").replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
const compact=s=>s.replace(/\s+/g,"");
function span(s,n){const a=s.indexOf("private theorem "+n);if(a<0)throw Error(n);const tail=s.slice(a);const m=/\n(?:private )?(?:theorem|def) |\n#print |\nend /.exec(tail.slice(1));return(m?tail.slice(0,m.index+1):tail).trimEnd();}
for(const [k,s] of Object.entries(input.bodies))check("Whole input "+k,JSON.stringify(H.textPin(s))===JSON.stringify(input.pins[k]),input.pins[k]);
const s=input.bodies.source,a=input.bodies.audit,current=input.bodies.current_source;
check("Original source authority",H.textPin(s).git_blob==="1985d761c1cc03f639f26c76a1a777c8eeffe9f9");
check("Current source authority",H.textPin(current).git_blob==="cc2c57961c25757cc0f0c90749165072df197a0f");
const name="physical_fifteen_forward_necessity",d=U.signature(s,name),da=U.signature(a,"audit","example");
const dc=U.signature(current,name),ca=U.signature(input.bodies.current_audit,"audit","example");
check("Entire full25 declaration and proof literal in successor",U.decl(s,name).trim()===U.decl(current,name).trim());
check("Complete25 binder names",d.names.length===25&&d.names.join(",")==="m,k,j,c,N,hm,hk,hj,hc,hRoom,hMGrow,hKZero,hJZero,hCZero,hMK,hKJ,hJC,hM5,hMLow,hKLow,hJLow,hCLow,hKBack,hJBack,hCBack",d.names);
check("Current full25 header exact",d.header===dc.header);
check("Initial full literal audit binder identity",compact(d.binderText)===compact(da.binderText));
check("Initial full literal audit result identity",compact(d.returnType)===compact(da.returnType));
check("Successor full25 literal audit binder identity",compact(d.binderText)===compact(ca.binderText));
check("Successor full25 literal audit result identity",compact(d.returnType)===compact(ca.returnType));
check("Foundation only",s.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
check("Single initial endpoint",(s.match(/^theorem /gm)||[]).length===1);
check("Current second endpoint separately scoped",(current.match(/^theorem /gm)||[]).length===2);
check("Exact initial audit application",compact(a).includes(compact("exact "+input.full_name+" "+d.names.join(" "))));
for(const o of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("Source/audit option "+o,s.includes("set_option "+o)&&a.includes("set_option "+o));
check("No admission, unsafe or native evaluator",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean(s).replace(/#print axioms[^\n]*/g,"")));
check("Explicit DecimalZeroGap scope",s.includes("CarryHistory DecimalZeroGap"));
for(const n of input.copied_group3_helpers)check("Literal previously reviewed group3 helper "+n,span(s,n)===span(input.bodies.group3,n),H.textPin(span(s,n)));
check("Literal reviewed back-five helper",span(s,"back_five_bounds")===span(input.bodies.forward,"back_five_bounds"),H.textPin(span(s,"back_five_bounds")));
for(const n of ["column_equation","back_column_equation","carry_bounded","output_bounded","folded_emission_overflow","folded_carry_transition"])check("Foundation declaration "+n,new RegExp("(?:theorem|def)\\s+"+n+"\\b").test(input.bodies.foundation));
check("Exact admitted Foundation source pin",H.textPin(input.bodies.foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
check("No M back6 public premise",!d.names.some(n=>/^hMBack/.test(n)));
check("Public room remains six-column",compact(d.groups.find(g=>g.startsWith("(hRoom ")))==="(hRoom:6<N)");
check("All three SAME point edges",["hMK","hKJ","hJC"].every(n=>d.names.includes(n)));
check("No seventh-column map premise",!d.groups.some(g=>/nextColumns.* 7/.test(g)));
check("M back5 derived",s.includes("have hMBack5 : backCarry m N 5=1"));
check("K and C low7 derived",s.includes("have hKLow7 : carry k 7=1")&&s.includes("have hCLow7 : carry c 7=1"));
check("Growing index bridge explicit",s.includes("have hind : L - 6 = L - 1 - 5 := by omega"));
check("Numeral successor normalization explicit",s.includes("simp only [Nat.reduceAdd] at ef eb"));
const grown=[];
for(let q=0;q<=18;q++)for(let inner=0;inner<=1;inner++){
 const lo=Math.floor((q+1)/10),back=Math.floor((q+inner)/10),out=q+6+back-10*lo;
 check("Growing window instance "+q+"/"+inner,out>=0&&out<=15&&(out!==14||(q===8&&back===0&&lo===0)||(q===17&&back===1&&lo===1)));
 grown.push({q,inner,lo,back,out});
}
const corners=[];
for(let k=0;k<=15;k++)for(let j=9;j<=12;j++)for(let c=9;c<=25;c++)for(let bk=0;bk<=1;bk++)for(let bj=0;bj<=1;bj++){
 const lj=Math.floor(j/10);
 if(j+bj<10||j+20!==2*k+1+bk||c+10*(lj+1)!==2*j+bj)continue;
 corners.push({k,j,c,bk,bj,lj});
}
check("Corner equations have one complete bounded tuple",JSON.stringify(corners)===JSON.stringify([{k:14,j:9,c:9,bk:0,bj:1,lj:0}]),corners);
const rows=[];
for(const z of grown)for(let kb=0;kb<=1;kb++)for(let jb=0;jb<=1;jb++)for(let cb=0;cb<=1;cb++){
 const k=z.out;if(k<0||k>18||Math.floor((k+kb)/10)!==1)continue;
 const kl=Math.floor((k+1)/10),j=2*k+1+kb-10*(kl+1);if(j<0||j>18||Math.floor((j+jb)/10)!==1)continue;
 const jl=Math.floor(j/10),c=2*j+jb-10*(jl+1);if(c<0||c>18||Math.floor((c+cb)/10)!==1)continue;
 const cl=Math.floor((c+1)/10),out=2*c+1+cb-10*(cl+1);
 check("Correlated actual-balance tuple "+rows.length,k===14&&j===9&&c===9&&out===0&&kb===0&&jb===1&&cb===1&&(z.q===8||z.q===17));
 rows.push({m:z.q,low_m7:z.lo,back_m6:z.back,free_back_m7:z.inner,k,j,c,next_c6:out,back_k7:kb,back_j7:jb,back_c7:cb});
}
check("Both M alternatives retain both inner bits",rows.length===4&&[8,17].every(q=>[0,1].every(b=>rows.some(z=>z.m===q&&z.free_back_m7===b))),rows);
check("Full result includes next C zero",compact(d.returnType).includes("nextColumnsc(N+1)6=0"));
check("Full result includes all three next back cuts",["backCarryk(N+1)7=0","backCarryj(N+1)7=1","backCarryc(N+1)7=1"].every(x=>compact(d.returnType).includes(x)));
const authorResult=new Function("input",input.author_program)(JSON.parse(input.author_input));
const authorRaw=U.json(authorResult);
check("Prior author87 report reproduced as separate evidence",authorRaw===input.author_report,H.textPin(authorRaw));
check("Prior author scope87+13",authorResult.check_count===87&&authorResult.finding_count===13);
const findings=[
 "Independent review is limited to the common full25 declaration and its required private helpers, literal in current cc2c.",
 "The added full44 endpoint in cc2c is not invoked or reviewed here.",
 "The original complete25 argument domain contains no M-back6 or M-back7 premise.",
 "The actual growing-six emission uses the previous reflected fifth column, with an explicit subtraction identity.",
 "The M5=15 recurrence derives backM5=1; no caller low/back substitution is assumed.",
 "The growing window bounds K6 by15 while retaining both M6=8/17 correlated carry arms.",
 "K/J/C reflected-one and K/C lower-one cuts force K6=14, J6=C6=9.",
 "The entire C-next6=0 consequence and K/J/C reflected-seven cuts are present in the public result.",
 "The complete four scalar rows retain both M reflected-seven bits in both M alternatives.",
 "All seven reused arithmetic helpers match their pinned reviewed source bodies literally.",
 "Foundation APIs and explicit DecimalZeroGap scope are bound to the exact source, not inferred from namespace names.",
 "The initial and successor imported audits preserve all25 binders and the entire literal result.",
 "The supplied87+13 author report was reproduced separately; it is not the independent verdict.",
 "Bounded arithmetic checks corroborate the displayed analytic proof obligations; they establish no actual196 occurrence.",
 "No new source correction was identified in this reviewed full25 body.",
 "Source readiness remains separate from Lean elaboration, native acceptance and original evidence.",
 "No host, native, provider-original or ref action occurred."
];
return {schema:"p196-independent-common-fifteen-forward-review-v1",status:"PASS_SOURCE_ONLY",scope:{initial_source:input.pins.source,current_source:input.pins.current_source,initial_audit:input.pins.audit,current_audit:input.pins.current_audit,used_endpoint:input.full_name,full_arguments:25,unused_current_endpoint_arguments:44},checks,check_count:checks.length,findings,finding_count:findings.length,arithmetic:{growing_instances:grown.length,corners,correlated_rows:rows},source_and_audit:{complete_header:d.header,complete_literal_audit:da.header},limitations:{native:0,host:0,provider_original:0,refs:0,full44_reviewed:false,actual_orbit_realizability:false},prior_author_reproduction:{pin:H.textPin(authorRaw),checks:87,findings:13}};
