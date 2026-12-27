"use strict";
const {H,U,T}=new Function(input.engine+input.tree_parser+"return {H,U,T};")();
const files=input.files,checks=[];
function check(name,pass,evidence=null){checks.push({name,pass:!!pass,evidence});if(!pass)throw Error(name);}
const compact=s=>s.replace(/\s+/g,"");
function sig(s,name,kind="theorem"){
 const re=kind==="example"?/^example\b/gm:new RegExp("^(?:private )?"+kind+" "+U.esc(name)+"\\b","gm"),m=re.exec(s);if(!m)throw Error("signature "+name);
 const start=m.index,after=start+m[0].length,st=[],cl={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
 for(let j=after;j<s.length;j++){const c=s[j];if(!st.length&&colon<0&&c===":"&&s[j+1]!=="=")colon=j;if(!st.length&&s.slice(j,j+2)===":="){end=j;break;}if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==cl[c])throw Error("header delimiters");}
 if(colon<0||end<0)throw Error("header boundary "+name);
 const binderText=s.slice(after,colon),groups=[],names=[];
 for(let j=0;j<binderText.length;){if(/\s/.test(binderText[j])){j++;continue;}const a=j,stack=[binderText[j++]];if(!"([{".includes(stack[0]))throw Error("binder token");while(stack.length&&j<binderText.length){const c=binderText[j++];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==cl[c])throw Error("binder delimiters");}const g=binderText.slice(a,j),at=g.indexOf(":");if(at<0)throw Error("binder type");groups.push(g);names.push(...g.slice(1,at).trim().split(/\s+/));}
 return{start,after,colon,end,header:s.slice(start,end),binderText,groups,names,returnType:s.slice(colon+1,end).trim()};
}
function body(s,n,kind="theorem"){const d=sig(s,n,kind),tail=s.slice(d.end+2),end=tail.search(/^#print|^end /m);return(end<0?tail:tail.slice(0,end)).trim();}
function defBody(s,n){const d=U.decl(s,n),at=d.indexOf(":=");if(at<0)throw Error("definition "+n);return d.slice(at+2).trim();}
function args(s){const out=[],close={")":"(","]":"[","}":"{"};let j=0;while(j<s.length){while(j<s.length&&/\s/.test(s[j]))j++;if(j===s.length)break;const a=j;if("([{".includes(s[j])){const st=[s[j++]];while(st.length&&j<s.length){const c=s[j++];if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==close[c])throw Error("call argument");}if(st.length)throw Error("unclosed argument");}else while(j<s.length&&!/\s/.test(s[j]))j++;out.push(s.slice(a,j));}return out;}

const packet=JSON.parse(input.packet_raw),f=files;
check("Exact shared-frontier packet",H.textPin(input.packet_raw).git_blob==="bd9418ce3d119148ab0e393aed7c94d963997f99",H.textPin(input.packet_raw));
check("Complete25 members",packet.files.length===25&&Object.keys(f).length===25);
for(const p of packet.files)check("Whole member "+p.path,typeof f[p.path]==="string"&&["bytes","sha256","git_blob"].every(k=>H.textPin(f[p.path])[k]===p[k]),p);
const g=f["P196/Direct196Nongrowth/ResidualThirdZeroNineFrontier.lean"],audit=f["audits/ResidualThirdZeroNineFrontierFull.lean"],old=f["history/original_zero_generic.lean"],oldAudit=f["history/original_zero_audit.lean"],actual=f["P196/Direct196Nongrowth/ActualElevenOlderThirdZeroNineFrontier.lean"],actualAudit=f["audits/ActualElevenOlderThirdZeroNineFrontierFull.lean"];
const prior=JSON.parse(input.prior_review_raw),priorPin=H.textPin(input.prior_review_raw);
check("Completed prior322+25 bound without rerun",priorPin.git_blob==="218000ddaa981b75bd2a8bdaa106d7d33ff6c95c"&&prior.passed===322&&prior.findings.length===25);
for(const [n,s] of [["generic_source",old],["generic_audit",oldAudit],["actual_source",actual],["actual_audit",actualAudit]])check("Prior322 exact "+n,["bytes","sha256","git_blob"].every(k=>prior.source_pins[n][k]===H.textPin(s)[k]));
const oldName="residual_third_zero_nine_frontier",newName="residual_third_six_seven_nine_frontier",mod="P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier";
const od=sig(old,oldName),retained=sig(g,oldName),fresh=sig(g,newName);
check("Whole old public26 declaration/proof literal",U.decl(old,oldName)===U.decl(g,oldName));
check("Old26 original public argument list",retained.names.length===26&&retained.header===od.header);
check("Whole old generic audit exact prefix",audit.startsWith(oldAudit));
check("Only one added full27 endpoint",fresh.names.length===27&&(g.match(/^theorem /gm)||[]).length===2);
const expectedNames=["x","w","v","s","m","P","Q","i","a","hx","hw","hv","hs","hwidth","hi0","hBefore","hxg","hwng","hvng","hsng","hxw","hwv","hvs","hsm","hW0","ha","hFrame"];
check("New27 exact argument order",JSON.stringify(fresh.names)===JSON.stringify(expectedNames),fresh.names);
check("New endpoint previous-column room only",fresh.groups.includes("(hBefore : i-1 < P)")&&!fresh.groups.some(x=>x==="(hi : i < P)"));
check("New endpoint positive cursor and actual W0",fresh.groups.includes("(hi0 : 0 < i)")&&fresh.groups.includes("(hW0 : w 0 = 1)"));
check("New endpoint high-base guard6/7",fresh.groups.includes("(ha : a = 6 ∨ a = 7)"));
check("No new M/forward dependency premise",!fresh.binderText.includes("Admissible Q m")&&!fresh.binderText.includes("backCarry m")&&!fresh.names.includes("k")&&!fresh.binderText.includes("nextColumns m"));
check("Generic import unchanged",JSON.stringify(g.match(/^import .+$/gm))===JSON.stringify(old.match(/^import .+$/gm)));
check("Generic elaboration/resource options unchanged",JSON.stringify(g.match(/^set_option .+$/gm))===JSON.stringify(old.match(/^set_option .+$/gm)));


const same=["Phase","NineStep","NinePair","ExitRows","ng_emission","low_bounds","back_bounds","ng_relation","growing_emission_at","nine_step_phase","following_room"];
for(const n of same)check("Exact retained declaration "+n,U.decl(g,n)===U.decl(old,n),H.textPin(U.decl(g,n)));
for(const n of ["phase_seven","phase_two","finite_frontier"])check("Exact old private interface "+n,sig(g,n).header===sig(old,n).header);
const declared=s=>([...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)].map(m=>m[1]));
const added=declared(g).filter(n=>!declared(old).includes(n));
check("Only seven planned declarations added",JSON.stringify(added)===JSON.stringify(["CyclePair","CycleExitRows","phase_high","phase_low","cycle_exit_seven","finite_cycle",newName]),added);
check("All old declarations retain their order",JSON.stringify(declared(g).filter(n=>declared(old).includes(n)))===JSON.stringify(declared(old)));
check("Lexical prefix before Phase unchanged",g.slice(0,g.indexOf("private def Phase"))===old.slice(0,old.indexOf("private def Phase")));
const clean=g.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"").replace(/#print axioms[^\n]*/g,"");
check("No sorry/axiom/native escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean));
check("No unsupported historical tactics",!clean.includes("by_contra")&&!clean.includes("Nat.strong_induction_on"));
const phase=defBody(g,"Phase"),step=defBody(g,"NineStep"),cyclePair=defBody(g,"CyclePair"),cycleExit=defBody(g,"CycleExitRows"),oldExit=defBody(old,"ExitRows");
check("Literal public frame equals private Phase",compact(fresh.groups.at(-1).slice("(hFrame :".length,-1))===compact(phase));
check("CyclePair preserves both complete bases",compact(cyclePair)==="NineStepxwvsmPQi(9-a)∧NineStepxwvsmPQ(i+1)a");
check("Parameterized14 exit uses14-a",cycleExit.includes("x i = 14-a + 9 * backCarry x P i"));
check("Seventeen exits require a=7",cycleExit.includes("(a = 7 ∧ (w i = 17"));
check("Both old zero exits still present",(cycleExit.match(/m i = 0/g)||[]).length===2);
const tail=audit.slice(oldAudit.length),audSig=sig(tail,"","example");
check("Exactly one appended literal example",(tail.match(/^example\b/gm)||[]).length===1);
check("New full27 audit domain exact",audSig.binderText===fresh.binderText);
const at=(s,idx,base)=>U.replaceNames(s,{i:"("+idx+")",...(base===undefined?{}:{a:base})});
const expandedExit=at(cycleExit,"i+2*n"),s1=at(step,"i+2*k","(9-a)"),s2=at(step,"(i+2*k)+1","a");
let expanded=U.one(fresh.returnType,"CycleExitRows x w v s m P Q (i+2*n) a","("+expandedExit+")","cycle exit expand");
expanded=U.one(expanded,"CyclePair x w v s m P Q (i+2*k) a","(("+s1+") ∧\n("+s2+"))","cycle pair expand");
check("Complete full27 literal expansion independently matches",compact(expanded)===compact(audSig.returnType));
check("No hidden new predicates in literal audit",!audSig.returnType.includes("CyclePair")&&!audSig.returnType.includes("CycleExitRows")&&!audSig.returnType.includes("NineStep")&&!audSig.returnType.includes("Phase"));
for(const q of ["#check @","#print ","#print axioms "])check("Appended qualified query "+q,tail.includes(q+mod+"."+newName));
check("Full27 audit direct application",compact(tail.slice(audSig.end+2))===compact(mod+"."+newName+" "+fresh.names.join(" ")));
const meta=JSON.parse(f["ENDPOINTS.json"]);
for(const [i,d] of [[0,retained],[1,fresh]]){check("Metadata complete header "+i,meta.generic.endpoints[i].complete_public_header===d.header);check("Metadata argument order "+i,JSON.stringify(meta.generic.endpoints[i].arguments)===JSON.stringify(d.names));}
check("Metadata exact full2/actualfull1",meta.generic.full===2&&meta.actual.full===1&&meta.actual.arguments===24&&meta.actual.unchanged===true);
check("Metadata current pins",["bytes","sha256","git_blob"].every(k=>meta.generic.source[k]===H.textPin(g)[k]&&meta.generic.audit[k]===H.textPin(audit)[k]&&meta.actual.source[k]===H.textPin(actual)[k]&&meta.actual.audit[k]===H.textPin(actualAudit)[k]));
function bdy(s,n){const d=U.decl(s,n),h=sig(d,n);return d.slice(h.end+2).trim();}


const high=U.decl(g,"phase_high"),low=U.decl(g,"phase_low"),finite=U.decl(g,"finite_cycle"),pub=bdy(g,newName);
check("Shared high/low26 and finite27 arities",sig(g,"phase_high").names.length===26&&sig(g,"phase_low").names.length===26&&sig(g,"finite_cycle").names.length===27);
check("High equation block exactly inherited before classification",bdy(g,"phase_high").split("  have hUpper")[0]===bdy(old,"phase_seven").split("  have hUpper")[0]);
check("Low equation block exactly inherited before classification",bdy(g,"phase_low").split("  have hUpper")[0]===bdy(old,"phase_two").split("  have hUpper")[0]);
for(const [name,text] of [["phase_high",high],["phase_low",low]])for(const span of ["back_column_equation x P (i-1)","have hind : i-1+1 = i := by omega","rw [hind] at eprev","growing_emission_at x P i hi0 hi hxg","ng_relation w Q i hw hiQ hwng","ng_relation v Q i hv hiQ hvng","ng_relation s Q i hs hiQ hsng"])check(name+" actual equation "+span,text.includes(span));
check("High bases explicit6/7",sig(g,"phase_high").groups.includes("(ha : a = 6 ∨ a = 7)"));
check("Low bases explicit2/3",sig(g,"phase_low").groups.includes("(ha : a = 2 ∨ a = 3)"));
check("High complete row alternatives",high.includes("w i = 9 ∨ w i = 14 ∨ w i = 17"));
check("W17 branch derives high base7",high.includes("have ha7 : a = 7 := by omega")&&high.includes("⟨ha7, h17, hx9, hxp0, hxi1, hxn1"));
check("Low branch forces only nine",low.includes("have hUpper : w i ≤ 13 := by omega")&&low.includes("have hw9 : w i = 9 := by omega")&&sig(g,"phase_low").returnType==="NineStep x w v s m P Q i (9-a)");
check("Seven specialization exact high call",bdy(g,"phase_seven").includes("phase_high x w v s m P Q i 7 hx hw hv hs hwidth hi0 hi\n    hxg hwng hvng hsng hxw hwv hvs hsm (Or.inr rfl) hPhase"));
check("Two specialization exact low call",bdy(g,"phase_two").includes("phase_low x w v s m P Q i 2 hx hw hv hs hwidth hi0 hi\n    hxg hwng hvng hsng hxw hwv hvs hsm (Or.inl rfl) hPhase"));
check("Seven exits restore complete original disjunction",compact(bdy(g,"cycle_exit_seven"))===compact("by rcases h with h14 | h17 · exact Or.inl h14 · exact Or.inr h17.2"));
check("Exactly one finite induction",(g.match(/induction d using Nat\.strongRecOn/g)||[]).length===1);
for(const span of [
 "P-j = d → 0 < j → j < P","Phase x w v s P Q j a",
 "nine_step_phase x w v s m P Q j (9-a) hNine",
 "following_room w P Q j hwidth hLow hj hPhaseTwo.2.2.2.2.2.1",
 "phase_low x w v s m P Q (j+1) (9-a)",
 "have hBaseReturn : 9-(9-a) = a := by omega","rw [hBaseReturn] at hSecond",
 "nine_step_phase x w v s m P Q (j+1) a hSecond",
 "following_room w P Q (j+1) hwidth hLow hj1 hPhaseSeven.2.2.2.2.2.1",
 "have hIndex : (j+1)+1 = j+2 := by omega","rw [hIndex] at hPhaseSeven hj2raw",
 "have hDecrease : P-(j+2) < d := by omega",
 "ih (P-(j+2)) hDecrease (j+2) rfl (by omega) hj2raw hPhaseSeven",
 "have hEnd : j+2*(n+1) = (j+2)+2*n := by omega",
 "change CyclePair x w v s m P Q j a","exact ⟨hNine, hSecond⟩",
 "have hEarlier : k-1 < n := by omega","have hShift : j+2*k = (j+2)+2*(k-1) := by omega",
 "exact hPast (k-1) hEarlier","refine ⟨0, ?_, ?_, ?_⟩","exact main (P-i) i rfl hi0 hi hPhase"
])check("Shared induction "+span,finite.includes(span));
check("Both complement arithmetic identities valid",6===9-(9-6)&&7===9-(9-7)&&[9-6,9-7].every(x=>x===2||x===3));
const finiteSpec=bdy(g,"finite_frontier");
check("Old finite interface specializes shared proof at7",finiteSpec.includes("finite_cycle x w v s m P Q i 7 hx hw hv hs hwidth hi0 hi\n      hxg hwng hvng hsng hxw hwv hvs hsm (Or.inr rfl) hLow hPhase"));
check("Old finite history remains complete by definitional Pair7 equality",finiteSpec.includes("cycle_exit_seven x w v s m P Q (i+2*n) he")&&finiteSpec.includes("intro k hk\n  exact hPast k hk"));
check("Old Pair7 specialization is definitional",compact(U.replaceNames(cyclePair,{a:"7"})).replace("(9-7)","2")===compact(defBody(old,"NinePair")));
for(const span of [
 "have hPhase : Phase x w v s P Q i a := hFrame",
 "have hLow : carry w 1 = 0 := by simp [carry, hW0]",
 "have hIndex : i-1+1 = i := by omega",
 "simpa only [hIndex] using hFrame.2.2.2.2.2.1",
 "following_room w P Q (i-1) hwidth hLow hBefore hBack",
 "simpa only [hIndex] using hRoom",
 "phase_high x w v s m P Q i a hx hw hv hs hwidth hi0 hi",
 "have hm0 : m i = 0 := hNine.2.2.2.1",
 "have hm0 : m i = 0 := h14.2.2.2.1",
 "rcases h17.2 with","have hm0 : m i = 0 := h14.2.2.1",
 "exact h15.2.2.2.2.2",
 "finite_cycle x w v s m P Q i a hx hw hv hs hwidth hi0 hi\n    hxg hwng hvng hsng hxw hwv hvs hsm ha hLow hPhase"
])check("New public proof "+span,pub.includes(span));
check("Frame backW actual projection",compact(T.at(phase,[2,2,2,2,2,1]))==="backCarrywQi=1");
check("Current room precedes all phase calls",pub.indexOf("have hi : i < P")<pub.indexOf("have hStep"));
check("No global contradiction/M17 exclusion asserted",!fresh.returnType.includes("False")&&!fresh.returnType.includes("m 6 ≠ 17"));


const digit=n=>Number.isInteger(n)&&0<=n&&n<=9,coeff=n=>Number.isInteger(n)&&0<=n&&n<=18,bits=[0,1];
function equationStates(base){
 const rows=[];
 for(const bp of bits)for(const b of bits)for(let X=0;X<=18;X++)for(const bn of bits)for(const lx of bits){
  const previous=base+9*bp,prevOut=previous+b-10*bp,loX=X+bp-10*lx,refX=X+bn-10*b;
  if(!digit(prevOut)||!digit(loX)||!digit(refX))continue;
  const W=loX+prevOut;if(!coeff(W))continue;
  for(const bw of bits)for(const lw of bits){
   const loW=W-10*lw,refW=W+bw-10;if(!digit(loW)||!digit(refW))continue;
   const V=loW+refW;if(!coeff(V))continue;
   for(const bv of bits)for(const lv of bits){
    const loV=V-10*lv,refV=V+bv-10;if(!digit(loV)||!digit(refV))continue;
    const S=loV+refV;if(!coeff(S))continue;
    for(const bs of bits)for(const ls of bits){
     const loS=S+1-10*ls,refS=S+bs-10;if(!digit(loS)||!digit(refS))continue;
     const M=loS+refS;
     rows.push({phase:"phase"+base,base,previous_X:previous,previous_back_X:bp,low_X:bp,back_X:b,X,W,V,S,M,next_low:{X:lx,W:lw,V:lv,S:ls},next_back:{X:bn,W:bw,V:bv,S:bs}});
    }
   }
  }
 }
 return rows;
}
function tuple(r){return[r.base,r.previous_X,r.previous_back_X,r.low_X,r.back_X,r.X,r.W,r.V,r.S,r.M,r.next_low.X,r.next_low.W,r.next_low.V,r.next_low.S,r.next_back.X,r.next_back.W,r.next_back.V,r.next_back.S];}
const canon=rows=>JSON.stringify(rows.map(r=>JSON.stringify(tuple(r))).sort());

const data=JSON.parse(f["LOCAL_DATA.json"]),dataInput=JSON.parse(f["LOCAL_DATA_INPUT.json"]),rows=[2,3,6,7].flatMap(equationStates);
check("All53 shared-phase states independently reproduce",rows.length===53&&canon(rows)===canon(data.rows));
const counts={},linearClasses=[];
for(const base of [2,3,6,7]){
 const own=rows.filter(r=>r.base===base),count={nine:0,exit14:0,exit17_zero:0,exit17_positive:0};
 for(const r of own){
  const l=r.next_low,b=r.next_back,prev=r.previous_back_X,mid=r.back_X;
  const nine=r.W===9&&r.V===9&&r.S===9&&r.M===0&&r.X===9-base+9*mid&&l.X===mid&&l.W===0&&l.V===0&&l.S===1&&b.W===1&&b.V===1&&b.S===1;
  const e14=r.W===14&&r.V===9&&r.S===9&&r.M===0&&r.X===14-base+9*mid&&l.X===mid&&l.W===1&&l.V===0&&l.S===1&&b.W===1&&b.V===1&&b.S===1;
  const frame17=base===7&&r.W===17&&r.X===9&&prev===0&&mid===1&&b.X===1&&l.X===0&&l.W===1&&l.V===1&&l.S===1;
  const e170=frame17&&r.V===14&&r.S===9&&r.M===0&&b.W===0&&b.V===1&&b.S===1;
  const e17p=frame17&&r.V===15&&r.S===10+b.V&&r.M===1+2*b.V+b.S&&b.W===1&&1<=r.M&&r.M<=4;
  const classes={nine,exit14:e14,exit17_zero:e170,exit17_positive:e17p},yes=Object.keys(classes).filter(k=>classes[k]);
  check("Shared correlated row "+JSON.stringify(tuple(r)),yes.length===1&&(base>3||yes[0]==="nine"),{row:r,classification:yes[0]});
  check("Shared row derived upper4 "+JSON.stringify(tuple(r)),r.M<=4);
  count[yes[0]]++;linearClasses.push({row:r,classification:yes[0]});
 }
 counts[base]={total:own.length,classes:count};
 check("Exact base"+base+" counts",JSON.stringify(counts[base])===JSON.stringify(data.counts[base]),counts[base]);
 check("Base"+base+" all8 continuing X reflected triples",new Set(own.filter(r=>r.W===9).map(r=>[r.previous_back_X,r.back_X,r.next_back.X].join(""))).size===8);
}
check("New phase6 only eight nine/eight exit14",counts[6].total===16&&counts[6].classes.nine===8&&counts[6].classes.exit14===8&&counts[6].classes.exit17_zero===0&&counts[6].classes.exit17_positive===0);
check("New phase3 only eight nine states",counts[3].total===8&&counts[3].classes.nine===8);
check("All phase6 current M values zero",rows.filter(r=>r.base===6).every(r=>r.M===0));
check("Old base7 zero and positive exits retained",counts[7].classes.exit14===8&&counts[7].classes.exit17_zero===1&&counts[7].classes.exit17_positive===4);
for(const [ix,z] of dataInput.initial_phase6.entries()){const r=z.prior;check("Existing M8 branch supplies complete initial Phase6 at8 "+ix,r.six.M6===8&&r.X7===6+9*r.six.back7.X&&r.low8.X===r.six.back7.X&&r.low8.W===0&&r.low8.V===0&&r.low8.S===1&&r.back8.W===1&&r.back8.V===1&&r.back8.S===1);}
check("Sixteen prior forward frames and four old zero frames",dataInput.initial_phase6.length===16&&dataInput.initial_phase7.length===4);
const forward=f["authority/forward_full34_source.lean"],fd=sig(forward,"residual_third_forward_seventh_frontier"),fr=JSON.parse(f["authority/forward_independent_review.json"]);
check("Bound forward399+20 reviewed source",fr.passed===399&&fr.findings.length===20&&H.textPin(forward).git_blob==="99c078fbd8fa40cf2faa2b5f4e694a65cfaa69a2");
for(const span of ["x 7 = 6 + 9 * backCarry x P 7","carry x 8 = backCarry x P 7","carry w 8 = 0 ∧ carry v 8 = 0 ∧ carry s 8 = 1","backCarry w Q 8 = 1 ∧ backCarry v Q 8 = 1 ∧ backCarry s Q 8 = 1"])check("Forward34 literal initial-frame field "+span,fd.returnType.includes(span));
check("Forward17 arm stays explicit and separate",fd.returnType.includes("m 6 = 17")&&packet.qualification.no_M17_exclusion===true);
check("Source generic does not import forward34",!g.includes("import P196.Direct196Nongrowth.ResidualThirdForwardSeventhFrontier"));
check("No new actual M8 attachment in delta",packet.qualification.no_actual_M8_wrapper_added===true);


const rebuilt=new Function(f["build_source.js"])()(JSON.parse(f["SOURCE_INPUT.json"]));
for(const [name,raw] of [["generic_source",g],["generic_audit",audit],["actual_source",actual],["actual_audit",actualAudit],["metadata",f["ENDPOINTS.json"]]])check("Whole constructed output "+name,rebuilt[name]===raw,H.textPin(raw));
const author=new Function(f["author_check.js"])()(JSON.parse(f["AUTHOR_INPUT.json"]));
check("Whole author260+18 separately reproduced",JSON.stringify(author,null,2)+"\n"===f["AUTHOR_REVIEW.json"]&&author.passed===260&&author.findings.length===18,H.textPin(f["AUTHOR_REVIEW.json"]));
const generated=new Function(f["analyze_phases.js"])()(dataInput);
check("Whole author53-state DATA output reproduced",JSON.stringify(generated,null,2)+"\n"===f["LOCAL_DATA.json"]);
const inv=JSON.parse(f["RETENTION.json"]),si=JSON.parse(f["SOURCE_INPUT.json"]);
check("Complete inverse base source/audit raw bodies retained",si.base_outputs.generic_source===old&&si.base_outputs.generic_audit===oldAudit&&si.base_outputs.actual_source===actual&&si.base_outputs.actual_audit===actualAudit);
for(const [label,s] of [["base_source",old],["current_source",g],["base_audit",oldAudit],["current_audit",audit]])check("Retention exact "+label,["bytes","sha256","git_blob"].every(k=>inv[label][k]===H.textPin(s)[k]));
check("Only declared three prior private proof replacements",inv.old_private_interfaces.length===3&&inv.old_private_interfaces.map(x=>x.name).join(",")==="phase_seven,phase_two,finite_frontier");
for(const p of inv.old_private_interfaces)check("Complete before/after private body "+p.name,compact(p.before_text)===compact(U.decl(old,p.name))&&compact(p.after_text)===compact(U.decl(g,p.name)));
check("All source-only/native qualifications retained",meta.status==="SOURCE_ONLY_UNCOMPILED"&&meta.new_native===0&&packet.qualification.native===0&&packet.qualification.admission===false);
const findings=[
 {topic:"Scope",finding:"The same generic module now has full2 endpoints26/27. The original actual full1/24 source and literal audit are byte-identical. This review is source/API/math only."},
 {topic:"Prior review",finding:"The completed zero-frontier322+25 report binds the exact old source/audit quartet and is reused without executing its checker again."},
 {topic:"Public compatibility",finding:"The complete old public26 declaration and proof are literal. The entire old generic imported audit is an exact prefix of the new full2 audit."},
 {topic:"Private retention",finding:"Eleven old predicates/helpers remain byte-identical. Only phase_seven, phase_two, and finite_frontier replace their old proof bodies, with all three complete interfaces unchanged."},
 {topic:"Single induction",finding:"One Nat.strongRecOn proof now serves high phases6 and7. The old finite frontier is a specialization at7, not a second copied induction."},
 {topic:"Shared arithmetic",finding:"The high/low phase equation blocks are literal from the reviewed7/2 proofs. Generalized guards and complementary bases are the changed arithmetic obligations."},
 {topic:"Independent local equations",finding:"Independent linear-output/carry equations reproduce all53 correlated states: bases2/3 have8 each, base6 has16, base7 has21. No complete-word or actual-orbit model search is performed."},
 {topic:"Phase6",finding:"Its eight continuing states and eight W14/V9/S9/M0 exits retain all carry correlations. The exit has X=8+9*backX."},
 {topic:"Phase3",finding:"All eight phase3 states are nine continuations returning to phase6. No reflected X bit is silently fixed."},
 {topic:"Phase7 compatibility",finding:"The old W14 zero exit and both W17 zero/positive exits remain, with the explicit a=7 guard on the W17 family."},
 {topic:"Complement identity",finding:"The second nine step uses9-a and the explicit natural-number equality9-(9-a)=a undera=6 or7. It restores the same phase parameter."},
 {topic:"Boundary",finding:"The unchanged following_room uses Q=P+1 and actual carryW1=0. Each continuing nine step forces another interior column."},
 {topic:"Rank",finding:"Two steps preserve the complete Phase frame and decrease P-j by2. Exact endpoint/history index identities retain every earlier full CyclePair."},
 {topic:"New27 domain",finding:"The new public endpoint exposes W0=1, a=6 or7, positive i, preceding-column room i-1<P, and the complete current frame. It derives i<P internally."},
 {topic:"Upper4",finding:"The new endpoint preserves M_i<=4 in all initial outcomes. Both zero-valued exits remain represented and no whole-group contradiction is asserted."},
 {topic:"Literal audit",finding:"The appended full27 audit independently expands CyclePair through NineStep and CycleExitRows completely; all qualified queries and the exact27-argument direct application are present."},
 {topic:"M8 application boundary",finding:"The reviewed forward34 M6=8 branch supplies the exact phase6 frame at8. Its separate M6=17 branch remains explicit; this delta adds no actual wrapper or exclusion."},
 {topic:"Free ports",finding:"No M admissibility, M-back6 assignment, J/C port, future selected-Q, or extra actual witness premise is introduced by the generic27 endpoint."},
 {topic:"Exact construction",finding:"All five source/audit/metadata outputs, whole author260+18 report, and whole local DATA output reproduce exactly. Author execution is reported separately."},
 {topic:"Inverse custody",finding:"Complete old raw sources/audits and every changed private before/after body are preserved. The original packet remains immutable."},
 {topic:"Readiness",finding:"No concrete source/API/math blocker was found. Native elaboration, official replay, imported audits, and resource behavior remain unexecuted here."}
];
return{
 schema:"p196-independent-shared-six-seven-nine-frontier-review-v1",
 status:"PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING",reviewer:"support_witness_lean",
 passed:checks.length,findings,checks,packet:H.textPin(input.packet_raw),
 source_pins:{generic_source:H.textPin(g),generic_audit:H.textPin(audit),actual_source:H.textPin(actual),actual_audit:H.textPin(actualAudit)},
 prior:{review:priorPin,passed:322,findings:25,reused_without_rerun:true},
 endpoints:[{name:oldName,arguments:retained.names,complete_public_header:retained.header,unchanged:true},{name:newName,arguments:fresh.names,complete_public_header:fresh.header,complete_literal_audit:audSig.header}],
 exact_delta:{old_public26_literal:true,old_audit_complete_prefix:true,actual24_literal:true,retained_declarations:same.map(n=>({name:n,pin:H.textPin(U.decl(g,n))})),changed_private_interfaces:inv.old_private_interfaces.map(x=>({name:x.name,before:H.textPin(U.decl(old,x.name)),after:H.textPin(U.decl(g,x.name)),header_unchanged:true})),added_declarations:added,single_strong_induction:true},
 independent_math:{method:"Independent complete local linear carry/output equations, without quotient/modulo in the enumeration.",counts,rows:linearClasses,phase6_zero_exit_retained:true,phase7_both_zero_exits_retained:true,free_M_back6:true,prior_forward399_review:H.textPin(f["authority/forward_independent_review.json"]),forward_review_not_rerun:true},
 reproduced_author:{review:H.textPin(f["AUTHOR_REVIEW.json"]),passed:260,findings:18,whole_report_exact:true,all_five_outputs_exact:true,local_data_exact:true},
 qualification:{source_only:true,native:0,host:0,provider_original:0,ref:0,admission:false,prior322_not_rerun:true,no_M17_exclusion:true,no_actual_M8_wrapper_added:true,no_full_word_realizability:true,fixed15_unchanged:true}
};
