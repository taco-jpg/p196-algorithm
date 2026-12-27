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
const packet=JSON.parse(input.packet_raw);
check("Exact packet identity",H.textPin(input.packet_raw).git_blob==="aed65172f0f064965fdef78400319f3313efda25",H.textPin(input.packet_raw));
check("All27 packet members supplied",packet.files.length===27&&Object.keys(files).length===27);
for(const p of packet.files){const raw=files[p.path];check("Complete immutable member "+p.path,typeof raw==="string"&&["bytes","sha256","git_blob"].every(k=>H.textPin(raw)[k]===p[k]),p);}
const G="P196/Direct196Nongrowth/ResidualThirdZeroNineFrontier.lean",GA="audits/ResidualThirdZeroNineFrontierFull.lean",A="P196/Direct196Nongrowth/ActualElevenOlderThirdZeroNineFrontier.lean",AA="audits/ActualElevenOlderThirdZeroNineFrontierFull.lean";
const g=files[G],ga=files[GA],a=files[A],aa=files[AA];
const pg=files["authority/ResidualThirdColumnSeven.lean"],pga=files["authority/ResidualThirdColumnSevenFull.lean"],pa=files["authority/ActualElevenOlderThirdColumnSeven.lean"],paa=files["authority/ActualElevenOlderThirdColumnSevenFull.lean"];
const gn="residual_third_zero_nine_frontier",an="actual196_older_third_zero_nine_frontier";
const gs=sig(g,gn),gas=sig(ga,"","example"),as=sig(a,an),aas=sig(aa,"","example");
const pgs=sig(pg,"residual_third_column_seven"),pgas=sig(pga,"","example"),pas=sig(pa,"actual196_older_third_column_seven"),paas=sig(paa,"","example");
check("Generic original26 arity",gs.names.length===26&&JSON.stringify(gs.names)===JSON.stringify(pgs.names),gs.names);
check("Generic original26 binder bytes",gs.binderText===pgs.binderText);
check("Generic room remains7<P",gs.groups.some(z=>compact(z)==="(hroom:7<P)"));
check("No new generic carry/forward premise",!gs.names.includes("hLow")&&!gs.names.includes("hPhase")&&!gs.names.includes("hm")&&!gs.names.includes("hMK"));
check("Actual original24 arity",as.names.length===24&&JSON.stringify(as.names)===JSON.stringify(pas.names),as.names);
check("Actual original24 binder bytes",as.binderText===pas.binderText);
check("Generic audit complete26 domain",compact(gas.binderText)===compact(gs.binderText));
check("Actual audit complete24 domain",compact(aas.binderText)===compact(as.binderText));
check("Generic one new public theorem",(g.match(/^theorem /gm)||[]).length===1);
check("Actual one new public theorem",(a.match(/^theorem /gm)||[]).length===1);
check("Generic sole prior import",(g.match(/^import .+$/gm)||[]).join("\n")==="import P196.Direct196Nongrowth.ResidualThirdColumnSeven");
check("Actual exact two imports",JSON.stringify(a.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.ActualElevenOlderThirdColumnSeven","import P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier"]));
const gp=T.split(gs.returnType,"∧"),ap=T.split(as.returnType,"∧"),aap=T.split(aas.returnType,"∧");
check("Generic result has old and new conjuncts",gp.length===2);
check("Complete generic parent result retained",T.strip(gp[0])===pgs.returnType);
check("Complete actual parent result retained",ap.length===2&&T.strip(ap[0])===pas.returnType);
check("Complete actual expanded audit retained",aap.length===2&&T.strip(aap[0])===paas.returnType);
for(const n of ["ng_emission","low_bounds","back_bounds","ng_relation"])check("Exact generic helper "+n,U.decl(g,n)===U.decl(pg,n),H.textPin(U.decl(g,n)));
for(const n of ["fourth_quadruple","fourth_x_last"])check("Exact actual helper "+n,U.decl(a,n)===U.decl(pa,n),H.textPin(U.decl(a,n)));
for(const [label,s,parent] of [["generic",g,pg],["actual",a,pa]])for(const o of ["autoImplicit false","maxRecDepth 100000","maxHeartbeats 4000000"])check(label+" unchanged option "+o,s.includes("set_option "+o)&&parent.includes("set_option "+o));
check("Current modules explicitly disable async elaboration",g.includes("set_option Elab.async false")&&a.includes("set_option Elab.async false"));
check("Generic async option is an explicit addition to prior source",!pg.includes("set_option Elab.async false")&&pa.includes("set_option Elab.async false"));
for(const [label,s] of [["generic",g],["actual",a]]){
 const clean=s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"").replace(/#print axioms[^\n]*/g,"");
 check(label+" no admission/native escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean));
 check(label+" no unavailable by_contra/strong_induction_on",!clean.includes("by_contra")&&!clean.includes("Nat.strong_induction_on"));
 check(label+" explicit DecimalZeroGap",s.split("\n").some(z=>z.startsWith("open ")&&z.includes("DecimalZeroGap")));
}
const phase=defBody(g,"Phase"),step=defBody(g,"NineStep"),pair=defBody(g,"NinePair"),exit=defBody(g,"ExitRows");
check("Private Phase has exactly8 correlated fields",T.split(phase,"∧").length===8);
check("NineStep has all12 correlated fields",T.split(step,"∧").length===12);
check("NinePair orders bases2 then7",compact(pair)==="NineStepxwvsmPQ i2∧NineStepxwvsmPQ(i+1)7".replace(/ /g,""));
check("Three exit frames retained",exit.includes("w i = 14")&&exit.includes("w i = 17")&&exit.includes("v i = 14")&&exit.includes("v i = 15"));
check("Exit14 and exit17-zero retain M0",(exit.match(/m i = 0/g)||[]).length===2);
check("Exit17-positive retains1..4",exit.includes("1 ≤ m i ∧ m i ≤ 4"));
function atDef(b,i,aValue){const m={i:"("+i+")"};if(aValue!==undefined)m.a=String(aValue);return U.replaceNames(b,m);}
const exitAt=atDef(exit,"8+2*n"),step2=atDef(step,"8+2*k",2),step7=atDef(step,"(8+2*k)+1",7);
let expanded=U.one(gs.returnType,"ExitRows x w v s m P Q (8+2*n)","("+exitAt+")","exit expansion");
expanded=U.one(expanded,"NinePair x w v s m P Q (8+2*k)","(("+step2+") ∧\n("+step7+"))","pair expansion");
check("Entire generic literal audit independently expanded",compact(expanded)===compact(gas.returnType));
check("New audit contains no named predicates",!gas.returnType.includes("ExitRows")&&!gas.returnType.includes("NinePair")&&!aas.returnType.includes("ResidualThirdZeroNineFrontier.ExitRows")&&!aas.returnType.includes("ResidualThirdZeroNineFrontier.NinePair"));
const map={x:"(columnSum x T)",w:"(columnSum w Q)",v:"(columnSum v R)",s:"(columnSum s P)",m:"(columnSum m N)",P:"T",Q:"Q",n:"zeroCount",k:"zeroPair"};
const oldLeaf=U.replaceNames(pgs.returnType,map),oldAuditLeaf=U.replaceNames(pgas.returnType,map);
const newLeaf=U.replaceNames(gs.returnType,map).replace(/\bExitRows\b/g,"ResidualThirdZeroNineFrontier.ExitRows").replace(/\bNinePair\b/g,"ResidualThirdZeroNineFrontier.NinePair");
const newAuditLeaf=U.replaceNames(expanded,map);
const actualTail=T.strip(ap[1]),auditTail=T.strip(aap[1]);
check("Exactly one fresh SAME actual leaf",U.count(actualTail,"("+newLeaf+")")===1);
check("Exactly one fresh SAME expanded audit leaf",U.count(auditTail,"("+newAuditLeaf+")")===1);
check("Actual SAME-tail inverse exact",U.one(actualTail,"("+newLeaf+")",oldLeaf,"actual leaf inverse")===T.strip(T.split(pas.returnType,"∧").at(-1)));
check("Actual literal-tail inverse exact",U.one(auditTail,"("+newAuditLeaf+")",oldAuditLeaf,"audit leaf inverse")===T.strip(T.split(paas.returnType,"∧").at(-1)));
check("New counters renamed without canonical-k capture",actualTail.includes("∃ zeroCount : Nat")&&actualTail.includes("∀ zeroPair : Nat")&&!actualTail.includes("∀ k : Nat"));
const metadata=JSON.parse(files["ENDPOINTS.json"]);
for(const [j,ds,da,s,au] of [[0,gs,gas,g,ga],[1,as,aas,a,aa]]){
 const m=metadata.modules[j];check("Complete metadata public header "+j,m.complete_public_header===ds.header);check("Complete metadata literal header "+j,m.complete_literal_audit===da.header);
 check("Complete metadata argument order "+j,JSON.stringify(m.arguments)===JSON.stringify(ds.names));
 check("Complete metadata source/audit pins "+j,["bytes","sha256","git_blob"].every(k=>m.source[k]===H.textPin(s)[k]&&m.audit[k]===H.textPin(au)[k]));
 const full=m.module+"."+m.endpoint;
 for(const query of ["#check @","#print ","#print axioms "])check("Audit query "+j+" "+query,au.includes(query+full));
 check("Full direct audit application "+j,compact(au.slice(da.end+2))===compact(full+" "+ds.names.join(" ")));
}

const growing=U.decl(g,"growing_emission_at"),room=U.decl(g,"following_room"),phase7=U.decl(g,"phase_seven"),phase2=U.decl(g,"phase_two"),finite=U.decl(g,"finite_frontier");
check("General growing emission has explicit positive index",growing.includes("(hi0 : 0 < i)")&&growing.includes("(hi : i < L)"));
check("Growing reflected index derived explicitly",growing.includes("have hind : L-i = L-1-(i-1) := by omega")&&growing.includes("simpa only [hind, backOutput] using he"));
check("Both phases have24 precise parameters",sig(g,"phase_seven").names.length===24&&sig(g,"phase_two").names.length===24);
check("Finite helper adds only actual lowW1",sig(g,"finite_frontier").names.length===25&&sig(g,"finite_frontier").names.includes("hLow"));
for(const [label,p] of [["phase7",phase7],["phase2",phase2]]){
 for(const text of ["back_column_equation x P (i-1)","have hind : i-1+1 = i := by omega","rw [hind] at eprev","column_equation x i","back_bounds x P i hx hi","growing_emission_at x P i hi0 hi hxg","ng_relation w Q i hw hiQ hwng","ng_relation v Q i hv hiQ hvng","ng_relation s Q i hs hiQ hsng"])check(label+" actual equation "+text,p.includes(text));
 for(const n of ["bXp","bXi","bXn","dw","dv","ds"])check(label+" bounded actual reflected port "+n,p.includes("have "+n+" :="));
 check(label+" no M admissibility/upper premise",!sig(g,label==="phase7"?"phase_seven":"phase_two").binderText.includes("Admissible Q m"));
}
check("Phase7 complete W alternatives",phase7.includes("w i = 9 ∨ w i = 14 ∨ w i = 17"));
check("Phase2 only continuing nine",phase2.includes("have hw9 : w i = 9 := by omega")&&sig(g,"phase_two").returnType==="NineStep x w v s m P Q i 7");
check("Phase7 returns all named alternatives",sig(g,"phase_seven").returnType==="NineStep x w v s m P Q i 2 ∨ ExitRows x w v s m P Q i");
check("Next phase uses exact predecessor index",U.decl(g,"nine_step_phase").includes("have hind : i+1-1 = i := by omega"));
check("Boundary proof uses actual Q-P=1",room.includes("have hind : Q-P = 1 := by omega")&&room.includes("unfold backCarry\n    rw [hind, hLow]"));
check("Boundary contradiction retains incoming strict room",sig(g,"following_room").binderText.includes("(hi : i < P)")&&room.includes("have heq : i+1 = P := by omega"));
check("Finite proof uses supported strongRecOn",finite.includes("induction d using Nat.strongRecOn with\n    | ind d ih =>"));
check("Finite metric is SAME P-j",finite.includes("∀ d : Nat, ∀ j : Nat, P-j = d"));
check("First next room from same W",finite.includes("following_room w P Q j hwidth hLow hj hPhaseTwo.2.2.2.2.2.1"));
check("Second next room from same W",finite.includes("following_room w P Q (j+1) hwidth hLow hj1 hPhaseSeven.2.2.2.2.2.1"));
check("Phase backW projection exact",compact(T.at(phase,[2,2,2,2,2,1]))==="backCarrywQi=1");
check("Two-step cursor identity explicit",finite.includes("have hIndex : (j+1)+1 = j+2 := by omega")&&finite.includes("rw [hIndex] at hPhaseSeven hj2raw"));
check("Strict induction decrease exact",finite.includes("have hDecrease : P-(j+2) < d := by omega"));
check("Recursive call uses smaller actual distance",finite.includes("ih (P-(j+2)) hDecrease (j+2) rfl (by omega) hj2raw hPhaseSeven"));
check("Exit index transport explicit",finite.includes("have hEnd : j+2*(n+1) = (j+2)+2*n := by omega"));
check("First earlier pair reconstructs both complete steps",finite.includes("change NinePair x w v s m P Q j\n            exact ⟨hNine, hSecond⟩"));
check("All later earlier pairs use k-1",finite.includes("have hEarlier : k-1 < n := by omega")&&finite.includes("have hShift : j+2*k = (j+2)+2*(k-1) := by omega")&&finite.includes("exact hPast (k-1) hEarlier"));
check("Immediate exit uses zero count with empty history",finite.includes("refine ⟨0, ?_, ?_, ?_⟩")&&finite.includes("Nat.mul_zero, Nat.add_zero"));
check("Finite conclusion preserves every earlier complete pair",sig(g,"finite_frontier").returnType.includes("∀ k : Nat, k < n → NinePair x w v s m P Q (i+2*k)"));
const gb=body(g,gn),ab=body(a,an),oldab=body(pa,"actual196_older_third_column_seven");
check("Generic old26 call complete",gb.includes("x w v s m P Q hx hw hv hs hroom hwidth hxg hwng hvng hsng\n      hxw hwv hvs hsm hwp hvp hsp hm5 hxlast"));
check("Initial inherited zero-result projection",gb.includes("hOld.2.2.2.1 hZero"));
const zeroOld=T.at(pgs.returnType,[2,2,2,1]),zeroResult=T.split(T.strip(zeroOld),"→")[1];
check("Inherited zero boundary has16 complete fields",T.split(T.strip(zeroResult),"∧").length===16);
check("Original W0=1 derives actual low carry",gb.includes("have hw0 : w 0 = 1 := (List.cons.inj hwp).1")&&gb.includes("have hLow : carry w 1 = 0 := by simp [carry, hw0]"));
check("Eight room derived after zero antecedent",gb.indexOf("intro hZero")<gb.indexOf("have hInterior : 8 < P"));
check("Original7<P supplies initial boundary proof",gb.includes("following_room w P Q 7 hwidth hLow hroom hbw8"));
check("All four initial reflected-X port choices remain",!gs.binderText.includes("backCarry x P 8")&&!gs.binderText.includes("backCarry m"));
check("M8 bound includes both zero exits",gb.includes("have hm0 : m 8 = 0 := h14.2.2.2.1")&&gb.includes("have hm0 : m 8 = 0 := h14.2.2.1"));
check("Positive exit M upper is exact final projection",gb.includes("exact h15.2.2.2.2.2"));
check("Initial finite call retains same rows and room",gb.includes("finite_frontier x w v s m P Q 8 hx hw hv hs hwidth\n    (by decide) hInterior hxg hwng hvng hsng hxw hwv hvs hsm hLow hFrame"));


let oldProofRestored=ab;
const proofInverses=[
 ["ActualElevenOlderThirdColumnSeven.actual196_older_third_column_seven","ActualElevenOlderThirdSeventhExclusion.actual196_older_third_seventh_exclusion"],
 ["hForbidden, hSurvives, _hColumnSeven⟩ := hExtra hM11","hForbidden, hSurvives⟩ := hExtra hM11"],
 ["ResidualThirdZeroNineFrontier.residual_third_zero_nine_frontier","ResidualThirdColumnSeven.residual_third_column_seven"]
];
for(const [fresh,prior] of proofInverses)oldProofRestored=U.one(oldProofRestored,fresh,prior,"actual proof inverse");
check("Complete actual proof exact three-span inverse",oldProofRestored===oldab);
const callMark="exact ResidualThirdZeroNineFrontier.residual_third_zero_nine_frontier";
const actualArgs=args(ab.slice(ab.indexOf(callMark)+callMark.length));
const wantedArgs=["(columnSum x T)","(columnSum w Q)","(columnSum v R)","(columnSum s P)","(columnSum m N)","T","Q","hxAdm","hwAdm","hvAdmQ","hsAdmQ","(by omega)","hQT","hXGrow","hWRecord.2.2.2.1","hvZeroQ","hsZeroQ","(fun i hi => hXW i (by omega))","hWV","hVS","hSM","hGroup","hVPrefix","hSPrefix","hM5","hLast"];
check("Exact actual26 supplier argument map",actualArgs.length===26&&JSON.stringify(actualArgs.map(compact))===JSON.stringify(wantedArgs.map(compact)),wantedArgs.map((argument,i)=>({parameter:gs.names[i],argument})));
for(const text of [
 "hCurrent.2 hr6 hD5 hThird","intro hM11","intro hGroup",
 "(orbit 196 (t-12)) x T hx","(orbit 196 (t-11)) w Q hWRecord.1",
 "(orbit 196 (t-10)) v R hVRecord.1","(orbit 196 (t-9)) s P hSRecord.1.1",
 "have hPQ : P = Q","have hRQ : R = Q","simpa only [hRQ] using hvAdm","simpa only [hPQ] using hsAdm",
 "simpa only [hRQ] using hVZero","simpa only [hPQ] using hSZero",
 "hWRecord.2.2.1 i (by omega)","hVRecord.2.2.2.1 i (by omega)","hSRecord.1.2.2.1 i (by omega)"
])check("SAME actual context "+text,ab.includes(text));
check("Actual does not introduce new independent canonical witnesses",ab.includes("obtain ⟨x, T")&&ab.includes("⟩ := hExtra hM11")&&!ab.includes("Classical.choose"));
const foundation=files["authority/Foundation.lean"];
check("Exact Foundation source identity",H.textPin(foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
for(const n of ["backCarry","backOutput","carry","nextColumns","Admissible"])check("Foundation definition available "+n,new RegExp("^(?:private )?def "+n+"\\b","m").test(foundation));
for(const n of ["backCarry_bounded","column_equation","back_column_equation","folded_emission_overflow","carry_bounded","output_bounded","canonical_admissible"])check("Foundation theorem available "+n,new RegExp("^theorem "+n+"\\b","m").test(foundation));
check("Foundation reflected carry definition exact",compact(U.decl(foundation,"backCarry")).includes(":=carryq(L-i)"));
const priorReview=JSON.parse(files["authority/parent_independent_review.json"]);
check("Previously completed independent parent935+24",priorReview.passed===935&&priorReview.findings.length===24&&priorReview.status==="PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING");
for(const [label,s] of [["generic_source",pg],["generic_audit",pga],["actual_source",pa],["actual_audit",paa]])check("Prior935 authority "+label,["bytes","sha256","git_blob"].every(k=>priorReview.source_pins[label][k]===H.textPin(s)[k]));
check("Parent935 native/source status preserved",priorReview.qualification.native===0&&priorReview.qualification.admission===false);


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
     rows.push({phase:base===7?"phase7":"phase2",base,previous_X:previous,previous_back_X:bp,low_X:bp,back_X:b,X,W,V,S,M,next_low:{X:lx,W:lw,V:lv,S:ls},next_back:{X:bn,W:bw,V:bv,S:bs}});
    }
   }
  }
 }
 return rows;
}
function tuple(r){return[r.base,r.previous_X,r.previous_back_X,r.low_X,r.back_X,r.X,r.W,r.V,r.S,r.M,r.next_low.X,r.next_low.W,r.next_low.V,r.next_low.S,r.next_back.X,r.next_back.W,r.next_back.V,r.next_back.S];}
const canon=rows=>JSON.stringify(rows.map(r=>JSON.stringify(tuple(r))).sort());
const data=JSON.parse(files["LOCAL_DATA.json"]),dataInput=JSON.parse(files["LOCAL_DATA_INPUT.json"]),eq7=equationStates(7),eq2=equationStates(2);
check("Independent phase7 linear-equation census equals all21 saved rows",eq7.length===21&&canon(eq7)===canon(data.phase7));
check("Independent phase2 linear-equation census equals all8 saved rows",eq2.length===8&&canon(eq2)===canon(data.phase2));
check("No duplicate correlated rows",new Set(eq7.concat(eq2).map(r=>JSON.stringify(tuple(r)))).size===29);
function classes(r){
 const l=r.next_low,b=r.next_back,back=r.back_X;
 const nine=r.W===9&&r.V===9&&r.S===9&&r.M===0&&r.X===(r.base===7?2:7)+9*back&&l.X===back&&l.W===0&&l.V===0&&l.S===1&&b.W===1&&b.V===1&&b.S===1;
 const e14=r.base===7&&r.W===14&&r.V===9&&r.S===9&&r.M===0&&r.X===7+9*back&&l.X===back&&l.W===1&&l.V===0&&l.S===1&&b.W===1&&b.V===1&&b.S===1;
 const frame17=r.base===7&&r.W===17&&r.X===9&&r.previous_back_X===0&&back===1&&b.X===1&&l.X===0&&l.W===1&&l.V===1&&l.S===1;
 const e170=frame17&&r.V===14&&r.S===9&&r.M===0&&b.W===0&&b.V===1&&b.S===1;
 const e17p=frame17&&r.V===15&&r.S===10+b.V&&r.M===1+2*b.V+b.S&&b.W===1&&1<=r.M&&r.M<=4;
 return{nine,exit14:e14,exit17_zero:e170,exit17_positive:e17p};
}
const counts={nine:0,exit14:0,exit17_zero:0,exit17_positive:0};
for(const r of eq7.concat(eq2)){
 const cs=classes(r),yes=Object.keys(cs).filter(k=>cs[k]);
 check("Complete correlated phase classification "+JSON.stringify(tuple(r)),yes.length===1&&(r.base===7||yes[0]==="nine"),{kind:yes[0],row:r});
 check("Derived M<=4 without M premise "+JSON.stringify(tuple(r)),coeff(r.M)&&r.M<=4);
 if(r.base===7)counts[yes[0]]++;
}
check("Exact phase7 class multiplicities",JSON.stringify(counts)===JSON.stringify({nine:8,exit14:8,exit17_zero:1,exit17_positive:4}),counts);
check("Both zero-valued non-nine exits survive",eq7.some(r=>classes(r).exit14)&&eq7.some(r=>classes(r).exit17_zero));
check("Every positive exit value1..4 survives",JSON.stringify([...new Set(eq7.filter(r=>classes(r).exit17_positive).map(r=>r.M))].sort())==="[1,2,3,4]");
for(const [label,rows] of [["phase7",eq7],["phase2",eq2]]){
 const free=rows.filter(r=>classes(r).nine).map(r=>[r.previous_back_X,r.back_X,r.next_back.X].join(""));
 check("All8 reflected-X choices in "+label+" nine continuation",new Set(free).size===8);
}
check("Initial old zero frame preserves all four X-back7/back8 choices",dataInput.initial_rows.length===4&&new Set(dataInput.initial_rows.map(r=>r.six.back7.X+","+r.back8.X)).size===4);
for(const [i,r] of dataInput.initial_rows.entries())check("Exact initial Phase7 at8 row"+i,r.X7===7+9*r.six.back7.X&&r.low8.X===r.six.back7.X&&r.low8.W===0&&r.low8.V===0&&r.low8.S===1&&r.back8.W===1&&r.back8.V===1&&r.back8.S===1);
check("Data scope retains free M-back6 and no actual realization",data.qualification.full_words===false&&data.qualification.actual196_realization===false&&data.qualification.M_back6_assigned===false&&data.qualification.Root_forward_M_K_J_not_used===true);
let arithmeticExamples=0;
for(let P=1;P<=40;P++){
 check("Boundary Q-P=1 arithmetic "+P,(P+1)-P===1);
 for(let j=1;j+2<P;j++){if(!(P-(j+2)<P-j))throw Error("rank arithmetic");arithmeticExamples++;}
}
check("Bounded crosscheck agrees with universal two-step decrease",arithmeticExamples>0,{examples:arithmeticExamples,proof:"P-j=(P-(j+2))+2 for j+2<P; Lean uses omega with the actual interior inequalities."});
let shifts=0;
for(let j=0;j<9;j++)for(let n=0;n<9;n++){
 if(j+2*(n+1)!==(j+2)+2*n)throw Error("exit index");
 for(let k=1;k<n+1;k++){if(j+2*k!==(j+2)+2*(k-1))throw Error("history index");shifts++;}
}
check("Endpoint/history index crosschecks agree with exact Lean identities",shifts>0,{examples:shifts,qualification:"Arithmetic identity examples only; universal obligations are the explicit Lean equalities."});


const constructed=new Function(files["build_source.js"])()(JSON.parse(files["SOURCE_INPUT.json"]));
for(const [key,path] of [["generic_source",G],["generic_audit",GA],["actual_source",A],["actual_audit",AA],["metadata","ENDPOINTS.json"]])check("Separately reproduced author construction "+key,constructed[key]===files[path],H.textPin(constructed[key]));
const authorResult=new Function(files["author_check.js"])()(JSON.parse(files["AUTHOR_INPUT.json"]));
check("Whole author304+19 report independently replayed",JSON.stringify(authorResult,null,2)+"\n"===files["AUTHOR_REVIEW.json"]&&authorResult.passed===304&&authorResult.findings.length===19,H.textPin(files["AUTHOR_REVIEW.json"]));
const producerResult=new Function(files["analyze_zero_tail.js"])()(dataInput);
check("Whole separate local DATA producer reproduced",JSON.stringify(producerResult,null,2)+"\n"===files["LOCAL_DATA.json"]);
const history=JSON.parse(files["AUTHOR_HISTORY.json"]),refinement=history.records.find(x=>x.kind==="SOURCE_ONLY_GENERIC_DOMAIN_REFINEMENT");
check("Draft8<P domain history retained",!!refinement&&refinement.native_failure===false&&refinement.native===0);
check("Actual source/audit unchanged across generic domain refinement",["bytes","sha256","git_blob"].every(k=>refinement.prior_outputs.actual_source[k]===H.textPin(a)[k]&&refinement.prior_outputs.actual_audit[k]===H.textPin(aa)[k]));
check("Metadata source-only scope",metadata.status==="SOURCE_ONLY_UNCOMPILED"&&metadata.new_native===0&&metadata.actual_domain_unchanged===true);
const findings=[
 {topic:"Scope",finding:"Two new source-only modules: generic full1/26 and actual full1/24. No native, provider-original, ref, or admission action was performed."},
 {topic:"Prior authority",finding:"The exact previously reviewed 935+24 parent source/audit quartet is bound. Its checker was not rerun."},
 {topic:"Public domain",finding:"All original generic26 and actual24 binders remain byte-identical, including generic7<P. No M admissibility, M-back6, forward-port, or future-room hypothesis was introduced."},
 {topic:"Whole parent",finding:"The generic result contains its entire prior result. The actual result contains the entire prior actual result and a second SAME-witness tail with one strengthened guarded leaf."},
 {topic:"Actual identity",finding:"J/K/M/S/V/W/X are the witnesses returned by the same parent theorem. No replacement canonical row is chosen; all prior clocks, widths, prefix membership, exclusions, and correlations remain."},
 {topic:"Helper provenance",finding:"Four generic and two actual private helper bodies are exact literal copies of the bound prior sources."},
 {topic:"Foundation equations",finding:"The finite column argument uses exact low/reflected carry equations, digit bounds, and the growing shifted reflected emission. The i-1 and width offsets are explicitly justified."},
 {topic:"Phase7",finding:"Independent linear-equation enumeration reproduces all21 local correlated phase7 states: eight continuing nine states, eight W14 zero exits, one W17 zero exit, and four positive W17 exits."},
 {topic:"Phase2",finding:"Independent linear-equation enumeration reproduces all8 phase2 states. Every state is a complete nine step with the following base7 frame."},
 {topic:"Port completeness",finding:"Both continuing phases retain all eight choices of previous/current/next reflected X bits. No reflected M bit is assigned."},
 {topic:"Zero exits",finding:"Both W14/V9/S9/M0 and W17/V14/S9/M0 remain explicit exit alternatives. Finite termination is not a proof of whole-group impossibility."},
 {topic:"Positive exit",finding:"The W17/V15 branch retains S=10+backV, M=1+2backV+backS, all outgoing correlations, and all four values1..4."},
 {topic:"Initial frame",finding:"Under M6=0, the prior sixteen-field boundary provides Phase7 at8. The original four reflected-X port combinations remain."},
 {topic:"Boundary",finding:"W0=1 gives carryW1=0. With Q=P+1, backCarry W Q P is that same carry; a nine continuation requiring backW(i+1)=1 cannot end at i+1=P."},
 {topic:"Derived room",finding:"The original7<P plus retained backW8=1 gives8<P under M6=0. This room is proved inside the theorem and is not a new public premise."},
 {topic:"Finite induction",finding:"Nat.strongRecOn uses the natural distance P-j. Two complete nine steps yield j+2<P and strictly decrease that distance; no infinite or cyclic continuation is assumed."},
 {topic:"Complete earlier history",finding:"The successor branch preserves both first nine steps, transports the endpoint index exactly, and uses k-1 only under0<k to retain every earlier complete pair."},
 {topic:"Immediate exit",finding:"The zero-count branch preserves the full correlated exit with an empty earlier-pair obligation."},
 {topic:"M8 upper",finding:"The bound M8<=4 includes the continuing-zero state and both zero-valued exits, as well as the positive-exit upper bound."},
 {topic:"Actual call",finding:"The exact26-argument map uses the original four canonical admissibility proofs, three nongrowth clocks, X growth, and SAME X→W→V→S→M maps. Its proof reverses to the prior actual proof by exactly three textual substitutions."},
 {topic:"Literal audits",finding:"Both imported audits bind complete domains, qualified theorem queries, and direct full applications. Every ExitRows and NinePair occurrence in the fresh result is independently expanded."},
 {topic:"Binder capture",finding:"Actual finite counters are zeroCount and zeroPair. Canonical k/K is not captured by the new pair quantifier."},
 {topic:"Reproduction",finding:"The five exact source/audit/metadata outputs, whole author304+19 report, and whole separate local DATA output reproduce byte-for-byte. These author checks are reported separately from this independent review."},
 {topic:"Qualification",finding:"The29 local states check the exact two phase equations; they are neither a finite-word realizability search nor an actual196 existence claim. Universal room/rank obligations are the explicit Lean proof, with arithmetic samples only supplementary."},
 {topic:"Readiness",finding:"No concrete source/API/specification blocker was found. The generic adds Elab.async false while preserving the prior heartbeat/recursion caps. This is a source/math review; Lean elaboration, kernel replay, full imported audit, and resource behavior remain unexecuted here."}
];
return{
 schema:"p196-independent-zero-nine-frontier-source-review-v1",
 status:"PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING",
 reviewer:"support_witness_lean",passed:checks.length,findings,checks,
 packet:H.textPin(input.packet_raw),
 modules:metadata.modules.map((m,j)=>({module:m.module,endpoint:m.endpoint,argument_count:m.arguments.length,arguments:m.arguments,source:m.source,audit:m.audit,complete_public_header:m.complete_public_header,complete_literal_audit:m.complete_literal_audit})),
 parent:{packet:H.textPin(files["authority/parent_packet.json"]),independent_review:H.textPin(files["authority/parent_independent_review.json"]),passed:935,findings:24,reused_without_rerun:true},
 source_pins:{generic_source:H.textPin(g),generic_audit:H.textPin(ga),actual_source:H.textPin(a),actual_audit:H.textPin(aa)},
 exact_inverses:{actual_proof:proofInverses.map(([current,prior])=>({current,prior})),complete_parent_results:true,actual_same_tail:true,literal_audit_same_tail:true,domains_unchanged:true},
 independent_math:{method:"Complete bounded linear column equations for two existing phase masks; no integer division or modulo in independent state generation.",phase7:eq7,phase2:eq2,class_counts:counts,boundary:"Q=P+1 and carry W1=0 imply backCarry W Q P=0. Nine continuation imposes backCarry W Q(i+1)=1, hence i+1<P.",rank:"Each continuing pair moves j to j+2 with j+2<P, strictly decreasing P-j.",zero_exits_preserved:true,actual_witnesses_unchanged:true,free_M_back6:true},
 reproduced_author:{review:H.textPin(files["AUTHOR_REVIEW.json"]),passed:304,findings:19,whole_report_exact:true,all_five_outputs_exact:true,local_data_exact:true},
 author_history:history,
 qualification:{source_only:true,native:0,host:0,provider_original:0,ref:0,admission:false,no_binary_reads:true,no_global_group_exclusion:true,no_full_word_realizability:true,no_new_inverse_graph:true,fixed15_unchanged:true,old935_not_rerun:true}
};
