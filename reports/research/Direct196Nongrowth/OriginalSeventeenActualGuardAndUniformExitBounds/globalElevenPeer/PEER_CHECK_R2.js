"use strict";
const {H,U}=new Function(input.utility+"return {H,U};")();
const checks=[], findings=[], calls=[], projections=[];
function ck(ok,label,detail=null){checks.push({label,pass:!!ok,detail});if(!ok)throw Error(label);}
function eq(a,b,label){ck(a===b,label,a===b?null:{actual:a,expected:b});}
function norm(s){return s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/\s+/g," ").trim();}
function strip(s){return s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").trim();}
function topIndex(s,token){let stack=[];const close={")":"(","]":"[","}":"{","⟩":"⟨"};for(let i=0;i<s.length;i++){const c=s[i];if(!stack.length&&s.startsWith(token,i))return i;if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==close[c])throw Error("delimiter "+i);}}return -1;}
function unwrap(s){s=s.trim();while(s[0]==="("){let n=0,last=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")n++;if(s[i]===")"&&--n===0){last=i;break;}}if(last!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
function split(s,token){s=unwrap(s);const n=topIndex(s,token);return n<0?null:[s.slice(0,n).trim(),s.slice(n+token.length).trim()];}
function parts(s,token){const p=split(s,token);return p?[p[0],...parts(p[1],token)]:[unwrap(s)];}
function proj(s,path,label){for(const p of path){const z=split(s,"∧");ck(!!z,label+" valid projection "+p);s=z[p-1];}projections.push({label,path,result:norm(unwrap(s))});return unwrap(s);}
function body(src,name){const d=strip(U.decl(src,name));return d.slice(d.indexOf(":=")+2).trim();}
function sig(src,name,kind="theorem"){return U.signature(src,name,kind);}
function getHave(src,name){const p=src.indexOf("have "+name+" :");if(p<0)throw Error("missing have "+name);const end=src.indexOf(":=",p);return src.slice(p+("have "+name+" :").length,end).trim();}
function afterArrow(s,n){s=unwrap(s);for(let i=0;i<n;i++){const p=split(s,"→");ck(!!p,"conditional arrow "+i);s=p[1];}return unwrap(s);}
function readArgs(src,pos,n){const arr=[],clos={")":"(","]":"[","}":"{","⟩":"⟨"};let i=pos;while(arr.length<n){while(/\s/.test(src[i]||""))i++;const start=i;if("([{⟨".includes(src[i])){const stack=[src[i++]];while(stack.length){if(i>=src.length)throw Error("argument EOF");const c=src[i++];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==clos[c])throw Error("argument delimiter");}}else{const m=/^[A-Za-z_0-9][A-Za-z_0-9.']*/.exec(src.slice(i));if(!m)throw Error("argument token "+src.slice(i,i+25));i+=m[0].length;}arr.push(src.slice(start,i));}return arr;}
function call(key,marker,target,expected,label){const src=input.bodies[key];const at=src.indexOf(marker);ck(at>=0,label+" marker");const p=src.indexOf(target,at);ck(p>=0,label+" target");const actual=readArgs(src,p+target.length,expected.length);actual.forEach((v,i)=>eq(norm(v),norm(expected[i]),label+" operand "+(i+1)));calls.push({label,module:key,target,args:actual,arity:actual.length});}
function replaceOne(s,oldText,newText,label){eq(s.split(oldText).length-1,1,label+" occurrence");return s.replace(oldText,newText);}
const B=input.bodies,S={};
for(const [key,raw]of Object.entries(B)){const p=H.textPin(raw);eq(p.git_blob,input.pins[key].git_blob,key+" Git identity");eq(p.bytes,input.pins[key].bytes,key+" byte count");eq(p.sha256,input.pins[key].sha256,key+" SHA256");}
for(const [key,v]of Object.entries(input.historyBodies)){const p=H.textPin(v.raw);eq(p.git_blob,v.pin.git_blob,key+" historical identity");}
for(const [key,name]of Object.entries(input.names)){S[key]=sig(B[key],name);}
const callerNames=["t","ell","W","d","e","g","hCommon","hK3"];
const callerGroups=["(t ell W : Nat)","(d e g : Nat → Nat)","(hCommon : CommonFrame t ell d)","(hK3 : K3NotNine t ell W d e g)"];
for(const key of ["uniformParent","future","fourth"]){eq(JSON.stringify(S[key].names),JSON.stringify(callerNames),key+" original eight names");eq(JSON.stringify(S[key].groups.map(norm)),JSON.stringify(callerGroups.map(norm)),key+" exact original domain");}
for(const key of ["future","fourth"]){
 const source=B[key],audit=B[key+"Audit"],name=input.names[key],as=sig(audit,"","example");
 eq(norm(as.source_type),norm(S[key].source_type),key+" complete audit type");
 call(key+"Audit",":=",name,callerNames,key+" full eight audit");
 eq((source.match(/^theorem /gm)||[]).length,1,key+" one public theorem");
 eq((source.match(/^#print axioms /gm)||[]).length,1,key+" source axiom query");
 eq((audit.match(/^#print axioms /gm)||[]).length,1,key+" audit axiom query");
 ck(audit.includes("#print axioms "+name),key+" exact imported query");
 ck(!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(strip(source).replace(/#print axioms[^\n]*/g,"")),key+" no hole or custom axiom");
 eq(JSON.stringify(source.match(/^import .+$/gm)),JSON.stringify(input.imports[key]),key+" literal import list");
 eq(JSON.stringify(audit.match(/^import .+$/gm)),JSON.stringify(input.imports[key+"Audit"]),key+" literal audit import");
 ck(source.includes("namespace Direct196Nongrowth.K3NotNineFifteenEleven"+(key==="future"?"Future":"Fourth")),key+" public namespace");
}
const parentR=norm(S.uniformParent.returnType),futureR=norm(S.future.returnType),fourthR=norm(S.fourth.returnType);
ck(futureR.startsWith(parentR+" ∧ "), "Future retains entire exact uniform parent return");
ck(fourthR.startsWith(futureR+" ∧ "), "Fourth retains entire exact Future return");
const marker="EarlierHistory t W g p L ∧";
const parentBranch=S.uniformParent.returnType.slice(S.uniformParent.returnType.indexOf(marker)+marker.length).trim();
eq(norm(parentBranch),norm(input.expectedUniformBranch),"uniform branch independently extracted from exact public type");
const oldResult=afterArrow(parentBranch,6);
eq(norm(proj(oldResult,[1,1,1,1,1,1,1],"seven-parent-lefts")),norm("FifteenContinuation (columnSum p L) L"),"seven projections recover exact SAME continuation");
for(const key of ["future","fourth"])ck(B[key].includes("have hContinuation : FifteenContinuation u L := hOld.1.1.1.1.1.1.1"),key+" selected seven projection use");
ck(B.future.includes("obtain ⟨hExisting, p, L, hHistory, hBranch⟩"),"Future SAME p,L obtained once");
ck(B.future.includes("refine ⟨hExisting, p, L, hHistory, hBranch, ?_⟩"),"Future retains old witnesses and branch");
ck(B.fourth.includes("obtain ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch⟩"),"Fourth SAME p,L obtained once");
ck(B.fourth.includes("refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, ?_⟩"),"Fourth retains whole old tuple");
const hist=body(B.earlierHistory,"EarlierHistory").replace(/^let u := columnSum p L\s*/,"");
eq(norm(proj(hist,[1],"history-canonical")),"Canonical (orbit 196 (t - 6)) p L","history canonical time");
eq(norm(proj(hist,[2,1],"history-room")),"29 ≤ L","history lower width29");
eq(norm(proj(hist,[2,2,1],"history-width")),"(iterPairs u L 3).1 = W","history SAME iterated width");
eq(norm(proj(hist,[2,2,2,1],"history-map")),"∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i","history SAME bounded map");
const tail=proj(hist,[2,2,2,2,2,2,2],"history-tail");
const tailAt=afterArrow(tail,4);
eq(norm(proj(tailAt,[2,1],"history-prefix-inlet")),"columnSum g W 1 = 2 → ThreeZeroPrefix u L","same history third-prefix inlet");
const prefix=body(B.earlierHistory,"ThreeZeroPrefix"),either=proj(prefix,[2,2,2,2,2,2,2],"third-prefix-alternatives"),arms=parts(either,"∨");
eq(arms.length,2,"two retained third-prefix alternatives");
eq(norm(proj(arms[0],[1],"fifteen-arm")),"u 2 = 15","first prefix uses actual15");
eq(norm(proj(arms[0],[2,2,2,1],"q2-seven")),"Q u L 2 = 7","Q2seven exact projection");
eq(norm(proj(arms[1],[1],"sixteen-arm")),"u 2 = 16","other prefix excluded by existing fifteen equality");
const continuation=body(B.fourthProfiles,"FifteenContinuation");
eq(norm(proj(continuation,[1],"continued-lower-u")),"carry u 4 = 1","retained U lower4one");
eq(norm(proj(continuation,[2,1],"continued-lower-r")),"carry (R u L) 4 = 0","retained R lower4zero");
const cases=parts(body(B.fourthProfiles,"FourthCases"),"∨");
eq(cases.length,4,"existing fourth disjunction full four arms retained");
for(let n=0;n<4;n++)eq(norm(proj(cases[n],[1],"fourth-selector-"+n)),["x = 9","x = 10","x = 11","x = 14"][n],"fourth arm selector "+n);
const row=U.replaceNames(proj(cases[2],[2],"eleven-row"),{l:"carry (T u L) 4",y:"T u L 3",h:"carry u (L - 4)",z:"R u L 3",k:"carry (T u L) (L - 4)",w:"Q u L 3",j:"carry (R u L) (L - 4)"});
eq(norm(row),norm(getHave(B.future,"hRow")),"whole fourth-eleven row equals typed hRow");
ck(B.future.includes("rcases hContinuation.2.2.1 with hA | hB | hC | hD"),"four existing arms exhaustively selected");
ck(B.future.includes("· exact hC.2"),"eleven branch exact retained tail");
for(const arm of ["hA","hB","hD"])ck(B.future.includes("have hx := "+arm+".1"),arm+" contradiction uses its actual coefficient");
for(const name of ["T","R","Q"])eq(norm(body(B.outerSupport,name)),input.outerDefinitions[name],name+" exact existing map definition");
const nextW=body(B.foundation,"nextWidth");
eq(norm(nextW),"if carry q L = 0 then L else L + 1","exact width clock");
ck(B.future.includes("simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]"),"three SAME zero clocks identify width");
ck(B.future.includes("simpa only [iterPairs, nextWidth, hcU, hCT, hCR, if_true, Q, R, T] using hm"),"same width and row reduce identically");
ck(B.future.includes("have hWL : W = L"),"width equality retained");
ck(B.future.includes("(hQMap 2 (by omega)).symm.trans hQ2"),"Q2 transported to SAME canonical G");
ck(B.future.includes("heq.trans (hQMap 3 (by omega)).symm"),"incoming E3 balance joined to SAME Q3");
const specK=body(B.originalSpec,"K3NotNine");
eq(norm(proj(specK,[2,2,1],"k3-canonical-g")),"Canonical (orbit 196 (T - 3)) G W","original K3 canonical G time");
eq(norm(proj(specK,[2,2,2,1],"k3-growing-g")),"carry (columnSum G W) W = 1","original K3 growing G");
eq(norm(proj(specK,[2,2,2,2,2,1],"k3-full-run")),"OneNineClockProfiledRun T ell 3 W D E G","original SAME k3 profile");
for(const item of input.contextFields){ck(norm(B[item.key]).includes(norm(item.excerpt)),item.label);}
ck(B.future.includes("have hIncomingWidth := hfull.previous.original.entry.incoming_width"),"same entry width field used");
for(let n=0;n<4;n++)call("future","have hIncoming"+n+" :=","hfull.previous.original.entry.incoming_columns",[String(n),"(by omega)"],"incoming map "+n);
call("future","have hProfile2 :=","hProfiled.three",["(by rfl)","2","(by omega)"],"original k3 actual guard index2");
const three=body(B.profiledFrontier,"ThreeProfile"),guard=three.slice(three.indexOf("DoubleLowGuard"),three.indexOf("∧")).trim();
const instGuard=U.replaceNames(guard,{i:"2",L:"ell"}).replace(/\(columnSum e ell 2\)/g,"9").replace(/ell - 1 - 2/g,"ell - 3");
eq(norm(instGuard),norm(getHave(B.future,"hGuard")),"guard is exact inherited index2 first field");
ck(B.future.includes("simpa only [hE2, hIndex2] using hProfile2.1"),"guard rewrites only coefficient and reflected index");
eq(norm(getHave(B.future,"hIndex2")),"ell - 1 - 2 = ell - 3","index identity has exact natural subtraction");
for(const c of input.calls)call(c.key,c.marker,c.target,c.args,c.label);
for(const c of input.apiContracts){const z=sig(B[c.key],c.name);eq(JSON.stringify(z.names),JSON.stringify(c.names),c.label+" full binder names");eq(norm(z.source_type),norm(c.type),c.label+" full public type");}
const nineReturn=S.ninePorts.returnType, futureDef=body(B.future,"ElevenFuture");
const nFields=parts(nineReturn,"∧"), fFields=parts(futureDef,"∧");
eq(nFields.length,7,"NinePorts has six fields and final alternative");
eq(fFields.length,14,"ElevenFuture exact fourteen fields");
for(let n=0;n<6;n++){const inst=U.replaceNames(unwrap(nFields[n]),{e:"(columnSum e ell)",L:"ell"});eq(norm(inst),norm(fFields[n+4]),"future field "+(n+5)+" matches NinePorts field "+(n+1));}
eq(norm(fFields[10]),"14 ≤ columnSum e ell 3","future improved E3 lower bound");
eq(norm(fFields[11]),"16 ≤ Q u L 3","future improved Q3 lower bound");
eq(norm(fFields[12]),"carry (T u L) 4 = 0","future lowerT4 derived");
const fArms=parts(fFields[13],"∨");eq(fArms.length,2,"two reflected families preserved");
eq(norm(proj(fArms[0],[1],"future-first-backU")),"carry u (L - 4) = 0","first U reflected0");
eq(norm(proj(fArms[0],[2,1],"future-first-backT")),"carry (T u L) (L - 4) = 1","first T reflected1");
eq(norm(proj(fArms[1],[1],"future-second-backU")),"carry u (L - 4) = 1","second U reflected1");
eq(norm(proj(fArms[1],[2,1],"future-second-backT")),"carry (T u L) (L - 4) = 0","second T reflected0");
eq(norm(proj(fArms[1],[2,2,1],"future-second-backR")),"carry (R u L) (L - 4) = 0","second R reflected0");
eq(norm(proj(fArms[0],[2,2,2,2],"future-first-free-R")),"Q u L 3 = 16 + carry (R u L) (L - 4)","first R reflected carry remains free");
const specialized=U.replaceNames(S.reflectedBounds.returnType,{v:"(T u L)",r:"(R u L)",i:"4"});
eq(norm(specialized),norm(body(B.fourth,"ElevenFourth")),"complete full15 output specialized literally");
ck(B.fourth.includes("⟨hContinuation.1, hTLow, hContinuation.2.1⟩"),"fourth lower100 exact correlations");
ck(B.fourth.includes("⟨_, _, _, _, _, _, _, _, _, _, _, _, hTLow, hCases⟩"),"future fields13/14 projected exactly");
ck(B.fourth.includes("Or.inl ⟨hA.1, hA.2.1⟩"),"first reflected inlet exact");
ck(B.fourth.includes("Or.inr ⟨hB.1, hB.2.1, hB.2.2.1⟩"),"second reflected inlet exact");
ck(!S.reflectedBounds.binderText.includes("12"),"no incoming upper12 caller added to local helper");
for(const key of ["future","fourth"]){
 const old=input.historyBodies[key+"_R0"].raw,oldAudit=input.historyBodies[key+"_audit_R0"].raw;
 const oldSig=sig(old,input.names[key]),newSig=S[key];
 let inverse=replaceOne(B[key],newSig.source_type,oldSig.source_type,key+" historical complete type");
 inverse=replaceOne(inverse,"hOld.1.1.1.1.1.1.1","hOld.1.1.1.1.1.1",key+" historical left projection");
 if(key==="future")inverse=replaceOne(inverse,"global_not_nine_fifteen_nine_uniform_exit t ell W d e g hCommon hK3","global_not_nine_fifteen_nine_incoming t ell W d e g hCommon hK3","old parent call");
 eq(inverse,old,key+" exact whole R0 source inverse");
 const newA=sig(B[key+"Audit"],"","example"),oldA=sig(oldAudit,"","example");
 const ai=replaceOne(B[key+"Audit"],newA.source_type,oldA.source_type,key+" old audit type");
 eq(ai,oldAudit,key+" exact complete R0 audit inverse");
}
function plus(a,b,n=1){const r={...a};for(const[k,v]of Object.entries(b))r[k]=(r[k]||0)+n*v;for(const k of Object.keys(r))if(r[k]===0)delete r[k];return r;}
function sameAffine(a,b){const ks=[...new Set([...Object.keys(a),...Object.keys(b)])];return ks.every(k=>(a[k]||0)===(b[k]||0));}
for(const c of input.newAffineCertificates){
 let facts=c.premises.map(x=>x.form);
 for(const st of c.steps){
  let out={};if(st.kind==="sum"){for(const term of st.terms){ck(Number.isInteger(term[1])&&term[1]>=0,c.name+" nonnegative combination");out=plus(out,facts[term[0]],term[1]);}}
  else {const f=facts[st.from],d=st.divisor;ck(Number.isInteger(d)&&d>0,c.name+" positive integer rounding divisor");for(const[k,v]of Object.entries(f)){if(k!=="_")ck(v%d===0,c.name+" integral variable coefficient "+k);out[k]=k==="_"?Math.floor(v/d):v/d;}}
  ck(sameAffine(out,st.result),c.name+" exact affine derivation");facts.push(st.result);
 }
 for(const goal of c.goals)ck(facts.some(x=>sameAffine(x,goal)),c.name+" derived goal");
}
for(const c of input.symbolicRows){const out={};for(const[k,form]of Object.entries(c.formulas)){let n=form.constant,free={};for(const[v,coef]of Object.entries(form.coefficients)){if(Object.prototype.hasOwnProperty.call(c.fixed,v))n+=coef*c.fixed[v];else free[v]=coef;}out[k]={constant:n,coefficients:free};}eq(JSON.stringify(out),JSON.stringify(c.result),c.name+" exact symbolic specialization");}
for(const f of input.findings)findings.push(f);
eq(input.accounting.native_invocations,null,"native remains unbound");
eq(input.accounting.old_proof_replays,0,"no old proof replays");
ck(input.independence.reviewed_target_author==="Root370"&&input.independence.reviewer==="Support388","target independent authorship");
ck(input.independence.reviewer_authored_dependency==="55366ab51088b68c3a1cf55c9414402a06329188","local15 authorship disclosed");
eq(H.textPin(input.local15PeerReport.raw).git_blob,input.local15PeerReport.pin.git_blob,"separate Root18 peer exact report");
return U.json({
 schema:"support388-global-eleven-future-fourth-independent-review-v1",
 status:"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",
 selected:{future:input.pins.future,futureAudit:input.pins.futureAudit,fourth:input.pins.fourth,fourthAudit:input.pins.fourthAudit},
 summary:{checks:checks.length,findings:findings.length,public_endpoints:2,public_arity:[8,8],recorded_calls:calls.length,recorded_operands:calls.reduce((n,c)=>n+c.arity,0),recorded_projections:projections.length,new_affine_certificates:input.newAffineCertificates.length,new_symbolic_rows:input.symbolicRows.length,comparisons:3,failed_comparisons:2,source_edits:0,audit_edits:0,native_invocations:null},
 checks,findings,calls,projections,independence:input.independence,qualification:input.qualification,
 history:{root_constructed_each:2,root_author_comparisons:1,root_author_failures:0,first_drafts_preserved:input.historyPins,reviewer_corrections:[{kind:"REVIEWER_ONLY_COEFFICIENT_PARENTHESES",prior_checker:"5388e5320476421fd9031d07c5973f0aa7cbe46e",candidate_source_unchanged:true},{kind:"REVIEWER_ONLY_DISJUNCT_WRAPPER",prior_checker:"b63ba52f5f072fe91a9a84439af0c297448851b1",candidate_source_unchanged:true}],native:null}
});
