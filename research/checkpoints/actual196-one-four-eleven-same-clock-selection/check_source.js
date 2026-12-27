function checkSelection(I,H){
 const C=[],add=(name,p)=>C.push({name,pass:!!p}),S=I.source,A=I.audit,names=Object.keys(I.raw_types);
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 add("complete source pin",same(H(S),I.source_pin));
 add("complete audit pin",same(H(A),I.audit_pin));
 add("complete parent source pin",H(I.parent_source).git_blob===I.parent_pin.git_blob&&H(I.parent_source).bytes===49317);
 add("complete obstruction source pin",H(I.obstruction_source).git_blob===I.obstruction_pin.git_blob&&H(I.obstruction_source).bytes===9192);
 add("two public endpoints",same([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),names));
 add("four direct imports",same(S.match(/^import .+$/gm),[
 "import P196.Foundations.LychrelDigitSums",
 "import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",
 "import P196.Actual196NongrowthAdjacency.TenThreeEightZeroObstruction",
 "import P196.Actual196NongrowthAdjacency.TwoFourteenFourteenSameHistoryClockFrontier"]));
 add("no holes or new axioms",!/\b(sorry|admit|unsafe|native_decide)\b|^\s*axiom\b|#eval/m.test(S+A));
 add("strict options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
 add("nine old helpers retained",I.helper_names.length===9&&S.includes(I.helpers));
 const decl=(s,n)=>{const all=[...s.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)],i=all.findIndex(x=>x[1]===n);return i<0?null:s.slice(all[i].index,all[i+1]?.index??s.length).trimEnd();};
 add("each helper literal old body",I.helper_names.every(n=>decl(S,n)===decl(I.parent_source,n)));
 const examples=[...A.matchAll(/example/g)].map(m=>A.slice(m.index+7,A.indexOf(":=",m.index)));
 names.forEach((n,i)=>{
  const b=S.indexOf("theorem "+n)+("theorem "+n).length,raw=S.slice(b,S.indexOf(":=",b));
  add("full source and audit type "+n,raw===I.raw_types[n]&&raw===examples[i]);
  add("exact imported caller "+n,A.includes("exact "+I.module+"."+n+"\n    "+I.callers[i].join(" ")));
  add("selected axiom prints "+n,[S,A].every(s=>s.includes("#print axioms "+I.module+"."+n)));
 });
 add("caller counts11 and9",I.callers[0].length===11&&I.callers[1].length===9);
 const old=I.parent_raw_type,now=I.raw_types[names[1]],f=I.frame;
 add("full parent raw type pinned",H(old).bytes===9251&&I.parent_source.includes("theorem "+I.parent_name+old+":="));
 add("one unique forward frame",old.split(f.before).length===2&&old.replace(f.before,f.after)===now);
 add("one unique inverse frame",now.split(f.after).length===2&&now.replace(f.after,f.before)===old);
 add("exact1097 added bytes",H(now).bytes===10348&&H(now).bytes-H(old).bytes===1097);
 const tail="      Canonical (orbit 196 (k-1)) p W";
 add("whole p q r tail literal",now.slice(now.indexOf(tail))===old.slice(old.indexOf(tail)));
 const g="             (carry (columnSum a L) L = 1",end="      Canonical (orbit 196 (k-1)) p W";
 add("whole v1 growing arm literal",now.slice(now.indexOf(g),now.indexOf(end))===old.slice(old.indexOf(g),old.indexOf(end)));
 const v1="      (v = 1 →";
 add("whole v0 history literal",now.slice(0,now.indexOf(v1))===old.slice(0,old.indexOf(v1)));
 add("complete original parent reused",S.includes("TwoFourteenFourteenSameHistoryClockFrontier.actual196_two_fourteen_fourteen_same_history_clock_frontier\n      k W d hcanon hW h0 h1 h2 h3"));
 add("same full parent tail returned",S.includes("hk16,hW11,p,q,r,v,h,t,hv,hh,ht,hzero,?_,hrest"));
 add("same c1 actual call",S.includes("actual196_one_four_eleven_seven_eight_incoming\n      (k-6) L h c1 hcanC (by omega) hh"));
 add("strict new clock",now.includes("(k-7) < (k-6)")&&now.includes("Canonical (orbit 196 (k-7)) e1 (L-1)"));
 add("same actual no-image call",S.includes("TenThreeEightZeroObstruction.actual196_no_ten_three_eight_zero\n      (k-1) (W-1) e hcanE (by omega) hp.1"));
 add("inner bit scopes explicit",now.includes("∃ uE bE wE zE tE : Nat")&&now.includes("∃ v h t : Nat")&&now.includes("∃ b z t : Nat"));
 add("original growing arm returned",S.includes("· exact Or.inr hgA"));
 const third=[],fourth=[];let valid=true;
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)
  if(b===Math.floor((x+c)/10)&&11===(x+a)%10+(3+9*a+b)%10){third.push({x,a,b,c});valid&&=x===8+9*b;}
 add("third scalar complete bounded equations",valid&&third.length===8&&same(third,I.scalar_evidence.third));
 valid=true;
 for(let x=0;x<=18;x++)for(let h=0;h<=1;h++)for(let b=0;b<=1;b++)for(let z=0;z<=1;z++)for(let t=0;t<=1;t++)for(let w=0;w<=1;w++)
  if(w===Math.floor((x+b)/10)&&z===Math.floor((x+t)/10)&&7+h===(x+b)%10+(8+9*b+z)%10){
   fourth.push({x,h,b,z,t,w});
   valid&&=x===9*w&&(h!==0||(b===1&&w===1&&z===0&&t===0))&&(h!==1||(w===z&&z<=b&&z<=t));
  }
 add("fourth scalar complete bounded equations",valid&&fourth.length===6&&same(fourth,I.scalar_evidence.fourth));
 const rows=I.scalar_evidence.retained_prior_ports;
 add("all12 saved ports satisfy proposed scalar family",rows.length===12&&rows.every(r=>same(r.prefix,[10,3+9*r.u,8+9*r.b,9*r.w])&&same(r.low,[0,1,r.u,r.b,r.w])&&same(r.high,[1,r.u,r.b,r.z,r.t])&&(r.h!==0||(r.b===1&&r.w===1&&r.z===0&&r.t===0))&&(r.h!==1||(r.w===r.z&&r.z<=r.b&&r.z<=r.t))));
 add("exact two no-image ports removed",I.scalar_evidence.removed_ports.length===2&&I.scalar_evidence.removed_ports.every(r=>r.h===1&&r.u===0&&r.b===0&&same(r.prefix,[10,3,8,0])));
 add("ten ports remain not excluded",I.scalar_evidence.surviving_ports.length===10);
 add("no finite width window",!S.includes("Fin ")&&!S.includes("first_steps")&&!S.includes("interval_cases"));
 add("native remains pending",I.native_acceptance===false&&!I.parent_pin.native_acceptance&&!I.obstruction_pin.native_acceptance);
 return {checks_passed:C.filter(x=>x.pass).length,checks_failed:C.filter(x=>!x.pass).length,checks:C,native_acceptance:false};
}

