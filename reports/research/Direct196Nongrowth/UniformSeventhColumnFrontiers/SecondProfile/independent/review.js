return function reviewUniformSecond(input) {
 const H=new Function(input.hash_source)(),P=new Function(input.parser_source+";return {declaration,firstConj,compact};")();
 const checks=[];function ck(name,ok,detail=null){checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);}
 for(const[k,s]of Object.entries(input.bodies))ck("exact source "+k,JSON.stringify(H.textPin(s))===JSON.stringify(input.pins[k]),input.pins[k]);
 const b=input.bodies,physical=b.physical,pa=b.physical_audit,actual=b.actual,aa=b.actual_audit;
 const c=P.declaration(physical,"theorem physical_fifteen_forward_necessity"),cold=P.declaration(b.common_source,"theorem physical_fifteen_forward_necessity"),g=P.declaration(physical,"theorem physical_second_profile_fifteen_impossible");
 const ca=P.declaration(pa,"example"),secondExample=pa.indexOf("example",pa.indexOf("example")+7),ga=P.declaration(pa.slice(secondExample),"example");
 ck("physical full25+44",c.args.length===25&&g.args.length===44,[c.args.length,g.args.length]);
 ck("common full25 header unchanged",JSON.stringify(c)===JSON.stringify(cold));
 const commonBody=s=>s.slice(s.indexOf("theorem physical_fifteen_forward_necessity"),s.indexOf("\n#print axioms physical_fifteen_forward_necessity"));
 ck("common full25 proof literal",commonBody(physical)===commonBody(b.common_source));
 for(const[n,d,a]of[["common",c,ca],["uniform",g,ga]]){ck(n+" audit domain literal",JSON.stringify(d.groups)===JSON.stringify(a.groups));ck(n+" audit full result literal",d.result===a.result);ck(n+" audit full invocation",pa.includes((n==="common"?"physical_fifteen_forward_necessity":"physical_second_profile_fifteen_impossible")+" "+d.args.join(" ")));}
 ck("uniform conclusion False",g.result==="False");
 ck("one sole Foundation import",physical.match(/^import .+$/gm)?.join("\n")==="import P196.Foundations.LychrelDigitSums");
 ck("uniform room not fixed width",g.groups.includes("(hRoom : 9 ≤ N)")&&!g.groups.some(x=>/N=14|N = 14|T=13|T = 13/.test(x)));
 ck("no selected M-back6 caller",!g.groups.some(x=>/backCarry m N 6/.test(x)));
 ck("both X5 choices",g.groups.includes("(hX5 : x 5=8 ∨ x 5=17)"));
 ck("common retains both M6 arms",c.result.includes("m 6=8")&&c.result.includes("m 6=17"));
 ck("both upstream contradiction branches",physical.includes("rcases hUpstream with hEight | hSeventeen"));
 ck("M8 reflected S collision",physical.includes("exact eighteen_small_impossible _ hImpossible"));
 ck("M17 growing K collision",physical.includes("exact final_growth_collision"));
 ck("carry_congr_upto whole range matches",b.foundation.includes("∀ i, i ≤ L → carry q i = carry r i"));
 ck("orbit successor definition matches change",b.foundation.includes("| k + 1 => step (orbit n k)"));
 for(const[n,s]of[["physical",physical],["actual",actual]])ck(n+" no unproved bypass",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(s));
 const ad=P.declaration(actual,"theorem actual196_older_third_second_profile_fifteen_excluded"),aad=P.declaration(aa,"example"),pd=P.declaration(b.parent_source,"theorem actual196_older_third_four_nongrowing_history"),pad=P.declaration(b.parent_audit,"example");
 ck("actual full24 original domain",ad.args.length===24&&JSON.stringify(ad.groups)===JSON.stringify(pd.groups));
 ck("actual audit original24 domain",JSON.stringify(aad.groups)===JSON.stringify(pad.groups)&&JSON.stringify(aad.groups)===JSON.stringify(ad.groups));
 ck("whole actual parent first conjunct",P.compact(P.firstConj(ad.result).first)===P.compact(pd.result));
 ck("whole expanded audit parent first conjunct",P.compact(P.firstConj(aad.result).first)===P.compact(pad.result));
 const extension="N = T+1 ∧ L = T+5 ∧\n                  (wordPrefix (columnSum m N) 6 = [10,11,8,5,6,15] →\n                    columnSum f U 5 = 6)))";
 const oldEnd="N = T+1 ∧ L = T+5))";
 for(const[n,d,p]of[["source",ad,pd],["expanded audit",aad,pad]]){const newer=P.firstConj(d.result).tail,older=P.firstConj(p.result).tail;ck(n+" unique added guard",newer.split(extension).length===2);ck(n+" exact SAME-record inverse",newer.replace(extension,oldEnd)===older);}
 ck("full actual24 invocation",aa.includes("actual196_older_third_second_profile_fifteen_excluded "+ad.args.join(" ")));
 ck("internal actual time room",actual.includes("have ht27 : 27 ≤ t := by omega")&&actual.includes("DecimalWidthGrowth.numeric196_width_bounds t"));
 ck("canonical adjacent maps internal",actual.includes("have hKJ := same_canonical_next_columns")&&actual.includes("have hJC := same_canonical_next_columns"));
 ck("SAME next-column bridge literal",actual.includes(b.canonical_helper));
 ck("SAME eight canonical rows",["x T hx","w Q hw","v R hv","s P hs","m N hm","k K hk","j J hj","c C hc"].every(z=>actual.includes(z)));
 ck("uniform full44 application present",actual.includes("OlderThirdSecondProfileSeventhExclusion.physical_second_profile_fifteen_impossible"));
 ck("F6 retained and F15 eliminated internally",actual.includes("rcases hFCases with hSix | hFifteen")&&actual.includes("· exact hSix.1")&&actual.includes("exact False.elim hImpossible"));
 ck("all caller guards still local",actual.includes("intro hr6 hD5 hThird")&&actual.includes("intro hM11")&&actual.includes("intro hMPrefix"));
 ck("all width alignments explicit",["hP : P=N","hR : R=N","hQ : Q=N","hJN : J=N+1","hCN : C=N+1"].every(z=>actual.includes(z)));
 const common=[];
 for(let m=0;m<=18;m++)for(let bm7=0;bm7<=1;bm7++){
  const ml7=Math.floor((m+1)/10),bm6=Math.floor((m+bm7)/10),k=m+6+bm6-10*ml7;
  if(k<0||k>18)continue;
  for(let bk7=0;bk7<=1;bk7++){
   if(Math.floor((k+bk7)/10)!==1)continue;
   const kl7=Math.floor((k+1)/10),j=2*k+1+bk7-10*(kl7+1);if(j<0||j>18)continue;
   for(let bj7=0;bj7<=1;bj7++){
    if(Math.floor((j+bj7)/10)!==1)continue;
    const jl7=Math.floor(j/10),c=2*j+bj7-10*(jl7+1);if(c<0||c>18)continue;
    for(let bc7=0;bc7<=1;bc7++){
     if(Math.floor((c+bc7)/10)!==1)continue;
     const cl7=Math.floor((c+1)/10),out=2*c+1+bc7-10*(cl7+1);
     common.push({m,bm6,ml7,bm7,k,j,c,out,bk7,bj7,bc7});
    }
   }
  }
 }
 ck("common complete finite cuts",common.length===4&&common.every(r=>r.k===14&&r.j===9&&r.c===9&&r.out===0&&r.bk7===0&&r.bj7===1&&r.bc7===1&&((r.m===8&&r.bm6===0&&r.ml7===0)||(r.m===17&&r.bm6===1&&r.ml7===1))),common);
 const upstream=[];
 for(let w=0;w<=18;w++)for(let bw=0;bw<=1;bw++){
  if(Math.floor((w+bw)/10)!==1)continue;
  const wl=Math.floor((w+1)/10),v=2*w+1+bw-10*(wl+1);if(v<0||v>18)continue;
  for(let bv=0;bv<=1;bv++){if(Math.floor((v+bv)/10)!==0)continue;const vl=Math.floor(v/10),s=2*v+bv-10*vl;if(s<0||s>18)continue;
   for(let bs=0;bs<=1;bs++){if(Math.floor((s+bs)/10)!==1)continue;const sl=Math.floor(s/10),m=2*s+bs-10*(sl+1);if(m!==8&&m!==17)continue;upstream.push({w,v,s,m,bw,bv,bs,wl,vl,sl});}
  }
 }
 ck("exact two upstream profiles",JSON.stringify(upstream)===JSON.stringify([{w:13,v:7,s:14,m:8,bw:0,bv:0,bs:0,wl:1,vl:0,sl:1},{w:14,v:9,s:18,m:17,bw:0,bv:0,bs:1,wl:1,vl:0,sl:1}]),upstream);
 const xRows=[];
 for(const x5 of [8,17]){const low6=x5===8?0:1;for(let x6=0;x6<=18;x6++)for(let bx7=0;bx7<=1;bx7++){
  const bx6=Math.floor((x6+bx7)/10),low7=Math.floor((x6+low6)/10),w6=(x6+low6)%10+(x5+bx6)%10;
  if(w6!==13&&w6!==14)continue;
  for(let x7=0;x7<=18;x7++)for(let bx8=0;bx8<=1;bx8++){if(Math.floor((x7+bx8)/10)!==bx7)continue;const w7=(x7+low7)%10+(x6+bx7)%10;xRows.push({x5,x6,x7,bx7,bx8,w6,w7});}
 }}
 ck("shifted growing lower bound exhaustive",xRows.length>0&&xRows.every(r=>r.w6<=r.w7+9),{count:xRows.length,minW7:Math.min(...xRows.map(r=>r.w7))});
 let survivorCount=0,backCutCount=0;const traversed=[];
 for(const u of upstream){const ws=[...new Set(xRows.filter(x=>x.w6===u.w).map(x=>x.w7))];let cand=0;
  for(const w of ws)for(let bw=0;bw<=1;bw++)for(let bv=0;bv<=1;bv++)for(let bs=0;bs<=1;bs++)for(let bm=0;bm<=1;bm++)for(let bk=0;bk<=1;bk++){
   cand++;if(Math.floor((w+bw)/10)!==u.bw)continue;const v=(w+u.wl)%10+(w+bw)%10;
   if(Math.floor((v+bv)/10)!==u.bv)continue;const s=(v+u.vl)%10+(v+bv)%10;
   if(Math.floor((s+bs)/10)!==u.bs)continue;const m=(s+u.sl)%10+(s+bs)%10;
   const mb7=Math.floor((m+bm)/10),ml7=u.m===8?0:1,mb6=u.m===8?0:1;
   if(Math.floor((u.m+mb7)/10)!==mb6)continue;
   const k=(m+ml7)%10+(u.m+mb7)%10;backCutCount++;if(Math.floor((k+bk)/10)===0)survivorCount++;
  }traversed.push({M6:u.m,W6:u.w,possibleW7:ws,candidates:cand});
 }
 ck("uniform forward-backward join empty",survivorCount===0&&backCutCount>0,{survivorCount,backCutCount,traversed});
 const findings=["Foundation-only physical source contains complete full25 and44 endpoints; common25 is literal.","The common endpoint retains both M8/M17 and free reflected M7.","The upstream full44 column6 balances have exactly the two displayed cases.","X5=8 or17 gives W6<=W7+9, uniformly in width.","M8 contradicts reflected S7=0 once S7=18.","M17 produces M7>=17 and K7>=16, contradicting reflected K7=0.","Actual24 retains all original callers, full parent and SAME J/K/M/S/V/W/X.","The expanded imported audit separately retains every original literal finite set.","All original F6 alternatives remain; selected M-prefix excludes F15 internally.","Actual next-column maps follow representation_next plus canonical uniqueness, with t>=27 derived internally.","Supplemental bounded arithmetic is necessary local DATA, not actual196 realization.","All new sources remain uncompiled; no native or global admission is asserted."];
 return {schema:"p196-second-profile-uniform-independent-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING",checks_passed:checks.length,checks,findings_count:findings.length,findings,scope:{modules:2,full_arguments:[25,44,24]},physical:input.pins.physical,actual:input.pins.actual,data:{common,upstream,shifted_rows:xRows.length,traversed,survivorCount},prior_reviews_reused:["875+17","1048+19"],native:0,global_P196:"UNDECIDED"};
};
