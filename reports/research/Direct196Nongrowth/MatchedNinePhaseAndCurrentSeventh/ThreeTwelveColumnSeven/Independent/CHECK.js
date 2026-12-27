const H=new Function(input.hashSource)();
const P=new Function(input.parser+";return {compact,declaration,firstConj,privatePart,between,argumentsOf};")();
const checks=[];function check(name,ok,detail=null){checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);}
for(const[key,pin]of Object.entries(input.pins)){const q=H.textPin(input.bodies[key]);check("whole input "+key,q.bytes===pin.bytes&&q.sha256===pin.sha256&&q.git_blob===pin.git_blob);}
const s=input.bodies.source,a=input.bodies.audit,c=input.bodies.consumer,ca=input.bodies.consumer_audit;
const pub=P.declaration(s,"theorem physical_three_twelve_column_seven"),aud=P.declaration(a,"example");
const con=P.declaration(c,"theorem residual_third_f6_three_twelve_next"),conA=P.declaration(ca,"example");
const old=P.declaration(input.bodies.root66,"theorem residual_third_f6_three_twelve"),oldA=P.declaration(input.bodies.root66_audit,"example");
check("full35 source and audit",pub.args.length===35&&aud.args.length===35);
check("full35 typed binders exact",JSON.stringify(pub.groups)===JSON.stringify(aud.groups));
check("full35 result exact",P.compact(pub.result)===P.compact(aud.result));
check("full66 original typed domain exact",con.args.length===66&&JSON.stringify(con.groups)===JSON.stringify(old.groups));
check("full66 original audit domain exact",conA.args.length===66&&JSON.stringify(conA.groups)===JSON.stringify(oldA.groups));
const pcon=P.firstConj(con.result),pconA=P.firstConj(conA.result);
check("whole old66 result exact",pcon.first===old.result);
check("whole old66 audit result exact",pconA.first===oldA.result);
const replacement=pub.result.replace(/\bN\b/g,"Q");
check("complete generic result appended",P.compact(pcon.tail.replace(/^∧\s*/,"").replace(/^\(([\s\S]*)\)$/,"$1"))===P.compact(replacement));
check("complete generic audit result appended",P.compact(pconA.tail.replace(/^∧\s*/,"").replace(/^\(([\s\S]*)\)$/,"$1"))===P.compact(replacement));
check("one public endpoint each",(s.match(/^theorem /gm)||[]).length===1&&(c.match(/^theorem /gm)||[]).length===1);
check("no proof escape",!/\bsorry\b|\badmit\b|^\s*(?:private\s+)?axiom\s|\bnative_decide\b|\bunsafe\b/m.test(s+c));
check("generic exact import",JSON.stringify(s.match(/^import .*$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.OlderThirdZeroDepartureNineBlock"]));
check("consumer exact imports",JSON.stringify(c.match(/^import .*$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.ResidualThirdForwardZeroExclusion","import P196.Direct196Nongrowth.ResidualThirdThreeTwelveColumnSeven"]));
check("F admissibility not introduced",!pub.groups.some(g=>/Admissible.*\bf\b/.test(g)));
check("no F A E scalar caller",!pub.groups.some(g=>/\(h[FfAaEe]\w*\s*:/.test(g)));
check("M3 or12 explicit",P.compact(pub.groups.at(-1))===P.compact("(hM6 : m 6=3 ∨ m 6=12)"));
for(const name of input.copies)check("entire inherited helper "+name,P.privatePart(s,name)===P.privatePart(input.bodies.common,name));
const gc=P.declaration(input.bodies.common,"theorem physical_zero_one_zero_one_forward_cases");
const callName="OlderThirdZeroDepartureNineBlock.physical_zero_one_zero_one_forward_cases";
const callStart=s.indexOf(callName,s.indexOf(":= by",s.indexOf("theorem physical_three")));
const callEnd=s.indexOf("\n  have hFrame",callStart);
const call=P.argumentsOf(s.slice(callStart+callName.length,callEnd));
const expected=["m","k","j","c","b","N","g","hm","hk","hj","hc","hb","(by omega)","hMGrow","hKZero","hJZero","hCZero","(hMK 6 h6)","(hKJ 6 h6)","(hJC 6 h6)","(hCB 6 h6)","hM5","hMLow6","hKLow6","hJLow6","hCLow6","hKBack6","hJBack6","hCBack6","hBBack6"];
check("exact30 inherited call",call.length===30&&JSON.stringify(call.map(P.compact))===JSON.stringify(expected.map(P.compact)));
check("old66 reused once",c.split("ResidualThirdForwardZeroExclusion.residual_third_f6_three_twelve\n").length-1===1);
check("old66 all callers unchanged",c.includes("residual_third_f6_three_twelve\n    "+old.args.join(" ")));
const stepStart=c.indexOf("ResidualThirdThreeTwelveColumnSeven.physical_three_twelve_column_seven\n");
const stepEnd=c.indexOf("\n  exact ⟨hOld,hStep⟩",stepStart);
const step=P.argumentsOf(c.slice(stepStart+"ResidualThirdThreeTwelveColumnSeven.physical_three_twelve_column_seven".length,stepEnd));
const stepExpected=["m","k","j","c","b","f","Q","1","hm","hk","hj","hc","hb","(by omega)","hMGrow","hKZero","hJZero","hCZero","hBZero","hMK","hKJ","hJC","hCB","hBF","hM5Form","hMLow6","hKLow6","hJLow6","hCLow6","hBLow6","hKBack6","hJBack6","hCBack6","hBBack6","hOld.2"];
check("exact35 continuation call",step.length===35&&JSON.stringify(step.map(P.compact))===JSON.stringify(stepExpected.map(P.compact)));
check("M-low6 derived internally",c.includes("have hMLow6 : carry m 6=1 := by")&&c.includes("carry_bounded m Q hm.2.2.1 5 (by omega)")&&c.includes("rw [hm5] at heq"));
check("whole old result retained in proof",c.includes("exact ⟨hOld,hStep⟩"));
const rebuilt=new Function("input",input.bodies.builder)(JSON.parse(input.bodies.build_input));
for(const [name,expected]of Object.entries(input.outputBodies))check("whole constructed "+name,rebuilt.outputs[name]===expected);

function evalFormula(text,env){
 let s=text;for(const [term,value]of Object.entries(env).sort((a,b)=>b[0].length-a[0].length))s=s.split(term).join(String(value));
 const ts=s.match(/\d+|[()=≠≤<∧∨→+*]/g)||[];if(ts.join("")!==s.replace(/\s+/g,""))throw Error("unparsed formula "+s);
 let p=0;
 function atom(){if(ts[p]==="("){p++;const v=implies();if(ts[p++]!==")")throw Error("paren");return v;}const x=ts[p++];if(!/^\d+$/.test(x))throw Error("atom");return Number(x);}
 function product(){let x=atom();while(ts[p]==="*"){p++;x*=atom();}return x;}
 function sum(){let x=product();while(ts[p]==="+"){p++;x+=product();}return x;}
 function cmp(){const x=sum(),op=ts[p];if(["=","≠","≤","<"].includes(op)){p++;const y=sum();return op==="="?x===y:op==="≠"?x!==y:op==="≤"?x<=y:x<y;}return x;}
 function and(){let x=cmp();while(ts[p]==="∧"){p++;const y=cmp();x=Boolean(x)&&Boolean(y);}return x;}
 function or(){let x=and();while(ts[p]==="∨"){p++;const y=and();x=Boolean(x)||Boolean(y);}return x;}
 function implies(){const x=or();if(ts[p]==="→"){p++;const y=implies();return !Boolean(x)||Boolean(y);}return x;}
 const out=implies();if(p!==ts.length)throw Error("remaining formula tokens");return out===true;
}
const bits=[0,1],states=[],ports=new Map(),rejected={M:0,K:0,J:0,C:0,B:0,F:0};
for(const g of bits)for(const M6 of[3,12])for(let M7=0;M7<=18;M7++)for(const Mback8 of bits){
 const Mlow7=Math.floor((M6+g)/10),Mlow8=Math.floor((M7+Mlow7)/10),Mback7=Math.floor((M7+Mback8)/10),Mback6=Math.floor((M6+Mback7)/10),Mback5=Math.floor((6+9*g+Mback6)/10);
 const K6=M6+g+(6+9*g)+Mback6-10*(Mlow7+Mback5),K7=M7+Mlow7+M6+Mback7-10*(Mlow8+Mback6);
 if(K6!==9||K7<0||K7>18){rejected.M++;continue;}
 for(const kb8 of bits){const kl8=Math.floor((K7+1)/10);if(Math.floor((K7+kb8)/10)!==0){rejected.K++;continue;}
 const J7=2*K7+1+kb8-10*kl8;if(J7<0||J7>18){rejected.J++;continue;}
 for(const jb8 of bits){const jl8=Math.floor(J7/10);if(Math.floor((J7+jb8)/10)!==1){rejected.J++;continue;}
 const C7=2*J7+jb8-10*(jl8+1);if(C7<0||C7>18){rejected.C++;continue;}
 for(const cb8 of bits){const cl8=Math.floor((C7+1)/10);if(Math.floor((C7+cb8)/10)!==0){rejected.C++;continue;}
 const B7=2*C7+1+cb8-10*cl8;if(B7<0||B7>18){rejected.B++;continue;}
 for(const bb8 of bits){const bl8=Math.floor(B7/10);if(Math.floor((B7+bb8)/10)!==1){rejected.B++;continue;}
 const F7=2*B7+bb8-10*(bl8+1);if(F7<0||F7>18){rejected.F++;continue;}
 const r={g,M6,M7,Mlow7,Mlow8,Mback5,Mback6,Mback7,Mback8,K6,K7,J7,C7,B7,F7,KJCBlow8:[kl8,jl8,cl8,bl8],KJCBback8:[kb8,jb8,cb8,bb8]};
 const env={"m 6":M6,"m 7":M7,"carry m 8":Mlow8,"backCarry m N 7":Mback7};
 for(const [q,j]of[["k",0],["j",1],["c",2],["b",3]]){env[q+" 6"]=9;env[q+" 7"]=[K7,J7,C7,B7][j];env["carry "+q+" 7"]=[1,0,1,0][j];env["carry "+q+" 8"]=r.KJCBlow8[j];env["backCarry "+q+" (N+1) 7"]=[0,1,0,1][j];env["backCarry "+q+" (N+1) 8"]=r.KJCBback8[j];}
 env["f 6"]=9;env["f 7"]=F7;r.whole_source_result=evalFormula(pub.result,env);r.whole_audit_result=evalFormula(aud.result,env);states.push(r);
 const port={M6,M7,KJCBF7:[K7,J7,C7,B7,F7],Mlow7,Mback6,Mlow8,Mback7,Mback8,KJCBlow8:r.KJCBlow8,KJCBback8:r.KJCBback8};
 ports.set(JSON.stringify(port),port);
 }}}}
}
check("nonempty complete local states",states.length>0);
check("every whole source conclusion",states.every(r=>r.whole_source_result),states.filter(r=>!r.whole_source_result));
check("every whole literal audit conclusion",states.every(r=>r.whole_audit_result),states.filter(r=>!r.whole_audit_result));
check("both g and M alternatives retained",bits.every(g=>[3,12].every(M6=>states.some(r=>r.g===g&&r.M6===M6))));
check("M-back8 is not discarded",bits.every(bit=>states.some(r=>r.Mback8===bit)));
const m7values=[...new Set(states.map(r=>r.M7))].sort((a,b)=>a-b),k7values=[...new Set(states.map(r=>r.K7))].sort((a,b)=>a-b);
check("all eight M7 values retained",JSON.stringify(m7values)==="[1,2,3,6,10,11,12,15]");
check("all four K7 values retained",JSON.stringify(k7values)==="[4,5,6,9]");
check("M7 zero and nine absent",states.every(r=>r.M7!==0&&r.M7!==9));
check("full next nine frame exact",states.filter(r=>r.K7===9).every(r=>r.J7===9&&r.C7===9&&r.B7===9&&r.F7===9&&JSON.stringify(r.KJCBlow8)==="[1,0,1,0]"&&JSON.stringify(r.KJCBback8)==="[0,1,0,1]"));
const data=JSON.parse(input.bodies.data),dataPorts=data.canonical_rows.map(({upstream_rows,...p})=>p),aKeys=[...ports.keys()].sort(),dKeys=dataPorts.map(p=>JSON.stringify(p)).sort();
check("complete independent port set equals retained DATA",JSON.stringify(aKeys)===JSON.stringify(dKeys),{independent:aKeys.length,retained:dKeys.length});
check("retained151 upstream rows not rerun",data.selected_upstream_rows===151||data.selected_upstream_rows?.length===151);
const scalar=P.declaration(s,"private theorem three_twelve_next_window"),scalarStates=[];
for(let q=0;q<=18;q++)for(const g of bits)for(const inner of bits){const lo=Math.floor((q+g)/10),back=Math.floor((q+inner)/10),out=q+3+back-10*lo;if(![4,5,6,9].includes(out))continue;
 const env={"inner":inner,"back":back,"out":out,"lo":lo,"q":q,"g":g};scalarStates.push({q,g,inner,lo,back,out,whole:evalFormula(scalar.result,env)});}
check("whole scalar window independently checked",scalarStates.length>0&&scalarStates.every(x=>x.whole));
const nineStates=[];for(const low of bits)for(const inner of bits){const back=1-low;if(Math.floor((9+inner)/10)!==back)continue;const nextLow=Math.floor((9+low)/10),out=18+low+inner-10*(nextLow+back);nineStates.push({low,back,inner,nextLow,out});}
check("generic nine propagation cases exact",nineStates.length===2&&nineStates.every(x=>x.inner===x.back&&x.nextLow===x.low&&x.out===9));

const prior66=JSON.parse(input.bodies.root66_review),prior48=JSON.parse(input.bodies.common_review),prior30=JSON.parse(input.bodies.common30_review);
check("prior160 reused",prior66.passed===160);
check("prior333 reused",prior48.passed===333);
check("prior270 reused",prior30.passed===270);
const findings=[
"The generic full35 domain preserves both g values and both M6 alternatives, with no F/A/E scalar premise.",
"The continuation retains every original66 typed caller and the entire prior result as its first conjunction component.",
"All original30 arguments are supplied exactly; M6=3/12 selects the correct lower/reflected M6 frame.",
"The complete K/J/C/B/F6 nine frame and lower7/reflected7 correlations are returned.",
"The growing-M balance reduces to K7+10*lowM8=M7+3+backM7 on both M6 branches.",
"Independent complete local balances evaluate the entire public theorem and entire literal audit on every surviving state.",
"The complete projected port set matches the previously published176 ports; the old151 upstream-row computation was not rerun.",
"All four correlated alternatives and all eight M7 values survive; no branch was silently dropped.",
"M-back8 remains free, and the K7=9 arm retains the complete next four-nine carry frame.",
"Small M7, threshold M7=9, and large M7 are independently covered by the scalar window.",
"Generic nine propagation reuses actual lower and reflected carry equations, not independently selected carry pairs.",
"Exact66 and exact35 applications preserve the SAME functions; no actual24 or global exhaustiveness claim is added.",
"All eight constructed outputs reproduce literally; inherited helpers remain complete copies.",
"Existing270,333 and160 source reviews are reused; no previously reviewed mathematical proof is rerun.",
"Native compilation, official replay, and full imported type/axiom audit remain pending."
];
return {schema:"p196-three-twelve-column-seven-root-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"Root370",passed:checks.length,findings,checks,source:H.textPin(s),audit:H.textPin(a),consumer:H.textPin(c),consumer_audit:H.textPin(ca),argument_counts:[35,66],complete_public_headers:[pub.groups.join("\n")+":\n"+pub.result,con.groups.join("\n")+":\n"+con.result],complete_literal_audits:[aud.groups.join("\n")+":\n"+aud.result,conA.groups.join("\n")+":\n"+conA.result],whole_parent_inverse:{source:pcon.first,audit:pconA.first,added_generic_result:replacement},call_maps:{common30:gc.args.map((name,i)=>({name,actual:call[i]})),continuation35:pub.args.map((name,i)=>({name,actual:step[i]}))},independent_states:states,independent_distinct_ports:[...ports.values()],scalar_states:scalarStates,nine_propagation_states:nineStates,rejected_stage_counts:rejected,summaries:{states:states.length,ports:ports.size,by_g:bits.map(g=>({g,count:states.filter(x=>x.g===g).length})),M7:m7values,K7:k7values},construction:{complete_outputs:8,source_corrections:0,prior_author550_not_rerun:true},qualification:"Cloud source and arithmetic review, no host/native/provider-original/ref action; no complete word realization or P196 resolution."};
