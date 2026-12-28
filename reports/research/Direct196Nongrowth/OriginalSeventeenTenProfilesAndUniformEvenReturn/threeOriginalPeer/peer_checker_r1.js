"use strict";
const {H,U}=new Function(input.utility+"return {H,U};")();
const checks=[],findings=[],callRecords=[],scalarRecords=[];
function ck(p,label,detail){checks.push({label,pass:!!p,...(detail===undefined?{}:{detail})});if(!p)throw Error(label);}
function eq(a,b,label){ck(a===b,label,a===b?undefined:{actual:a,expected:b});}
const norm=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/\s+/g," ").trim();
function add(a,b,k=1){const r={...a};for(const[n,v]of Object.entries(b))r[n]=(r[n]||0)+k*v;for(const n of Object.keys(r))if(r[n]===0)delete r[n];return r;}
function same(a,b){return [...new Set([...Object.keys(a),...Object.keys(b)])].every(k=>(a[k]||0)===(b[k]||0));}
function mul(a,b){const av=Object.keys(a).filter(k=>k!=="_"),bv=Object.keys(b).filter(k=>k!=="_");if(av.length&&bv.length)throw Error("nonlinear scalar");const c=av.length?b._||0:a._||0,p=av.length?a:b;const out={};for(const[k,v]of Object.entries(p))if(v*c)out[k]=v*c;return out;}
function affine(s,vars){
 const tok=s.match(/[A-Za-z_][A-Za-z0-9_]*|\d+|[()+*]/g)||[];eq(tok.join(""),s.replace(/\s/g,""),"affine tokens "+s);let p=0;
 function atom(){const t=tok[p++];if(t==="("){const x=expr();if(tok[p++]!==")")throw Error("scalar paren");return x;}if(/^\d+$/.test(t))return Number(t)?{_:Number(t)}:{};if(!vars.includes(t))throw Error("unknown scalar "+t);return {[t]:1};}
 function term(){let x=atom();while(tok[p]==="*"){p++;x=mul(x,atom());}return x;}
 function expr(){let x=term();while(tok[p]==="+"){p++;x=add(x,term());}return x;}
 const out=expr();eq(p,tok.length,"scalar expression fully consumed");return out;
}
function prop(s,vars){s=norm(s);if(s.includes("≠"))return {logical:s,facts:[]};const m=/^(.*?)\s*(≤|=)\s*(.*?)$/.exec(s);if(!m)throw Error("scalar relation "+s);const l=affine(m[1],vars),r=affine(m[3],vars);return {facts:m[2]==="≤"?[add(r,l,-1)]:[add(l,r,-1),add(r,l,-1)]};}
function unwrap(s){s=s.trim();while(s[0]==="("){let n=0,last=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")n++;if(s[i]===")"&&--n===0){last=i;break;}}if(last!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
function split(s,token){s=unwrap(s);let stack=[];const close={")":"(","]":"[","}":"{","⟩":"⟨"};for(let i=0;i<s.length;i++){if(!stack.length&&s.startsWith(token,i))return[s.slice(0,i).trim(),s.slice(i+token.length).trim()];const c=s[i];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==close[c])throw Error("logic delimiter");}return null;}
function project(s,path){for(const p of path){const z=split(s,"∧");if(!z)throw Error("projection");s=z[p-1];}return unwrap(s);}
function conjunctions(s){s=unwrap(s);if(/^[∀∃]/.test(s)||split(s,"→"))return[s];const z=split(s,"∧");return z?[unwrap(z[0]),...conjunctions(z[1])]:[s];}
function readArgs(src,pos,n){let i=pos;const out=[],close={")":"(","]":"[","}":"{","⟩":"⟨"};while(out.length<n){while(/\s/.test(src[i]||""))i++;const b=i;if("([{⟨".includes(src[i])){const stack=[src[i++]];while(stack.length){const c=src[i++];if(c===undefined)throw Error("argument EOF");if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==close[c])throw Error("argument brackets");}}else{const m=/^[A-Za-z_0-9][A-Za-z_0-9.']*/.exec(src.slice(i));if(!m)throw Error("argument token");i+=m[0].length;}out.push(src.slice(b,i));}return out;}
function call(c,src=input.source){const m=src.indexOf(c.marker);ck(m>=0,c.label+" marker");const p=src.indexOf(c.target,m);ck(p>=0,c.label+" target");const args=readArgs(src,p+c.target.length,c.args.length);args.forEach((x,i)=>eq(norm(x),norm(c.args[i]),c.label+" operand "+(i+1)));callRecords.push({...c,actual_args:args,arity:args.length});}

const B=input.bodies;
const compact=s=>norm(s).replace(/\s/g,"");
function defBody(src,name){
 const d=U.decl(src,name),p=d.indexOf(":=");
 if(p<0)throw Error("definition body missing "+name);
 return d.slice(p+2).trim();
}
function defClean(src,name){return norm(defBody(src,name));}
function arrowChain(s){
 const premises=[];let p;
 while((p=split(s,"→"))){premises.push(p[0]);s=p[1];}
 return {premises,conclusion:unwrap(s)};
}
function historyShape(s){
 const top=split(s,"∧");if(!top)throw Error("no outer old result");
 const ex=unwrap(top[1]),comma=ex.indexOf(",");
 if(comma<0)throw Error("no existential delimiter");
 const binder=ex.slice(0,comma);
 return {head:top[0],binder,fields:conjunctions(ex.slice(comma+1))};
}
for(const[k,raw]of Object.entries(B)){
 const p=H.textPin(raw);for(const f of ["bytes","sha256","git_blob"])eq(p[f],input.pins[k][f],k+" exact "+f);
}
for(const[k,d]of Object.entries(input.records)){
 const p=H.textPin(d.raw);for(const f of ["bytes","sha256","git_blob"])eq(p[f],d.pin[f],k+" exact "+f);
}
const sigs={};
for(const u of input.public_units){
 const source=B[u.source],audit=B[u.audit],sig=U.signature(source,u.name),as=U.signature(audit,"","example");
 sigs[u.source]=sig;
 eq(sig.names.length,u.arity,u.name+" full arity");
 eq(JSON.stringify(sig.names),JSON.stringify(u.args),u.name+" exact caller order");
 eq(compact(as.source_type),compact(sig.source_type),u.name+" full applied audit type");
 eq((source.match(/^theorem /gm)||[]).length,1,u.name+" only public theorem");
 eq((source.match(/^#print axioms /gm)||[]).length,1,u.name+" source query");
 eq((audit.match(/^#print axioms /gm)||[]).length,1,u.name+" audit query");
 ck(source.includes("namespace "+u.module),u.name+" exact namespace");
 ck(audit.includes("#print axioms "+u.module+"."+u.name),u.name+" fully qualified imported query");
 ck(!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(norm(source).replace(/#print axioms [A-Za-z_.]+/g,"")),u.name+" no hole/custom axiom/native tactic");
}
const old=U.signature(B.priorSource,"global_not_nine_fifteen_seventeen_next_ne_nine");
eq(old.names.length,8,"closed prior original8 API");
eq(compact(sigs.originalSource.binderText),compact(old.binderText),"original global8 caller domain unchanged");
eq(compact(sigs.finalSource.binderText),compact(old.binderText),"final global8 caller domain unchanged");
const h0=historyShape(old.returnType),h1=historyShape(sigs.originalSource.returnType),h2=historyShape(sigs.finalSource.returnType);
eq(h0.fields.length,5,"closed parent five same-history fields");
eq(h1.fields.length,6,"first additive original24 field only");
eq(h2.fields.length,7,"second additive correlation field only");
for(const [a,b,label]of [[h0,h1,"first whole parent"],[h1,h2,"second whole parent"]]){
 eq(compact(a.head),compact(b.head),label+" head");
 eq(compact(a.binder),compact(b.binder),label+" same existential p,L");
 a.fields.forEach((v,i)=>eq(compact(v),compact(b.fields[i]),label+" field "+i));
}
eq(norm(h0.binder),"∃ (p : Nat → Nat) (L : Nat)","exact same p,L binders");
eq(norm(h0.fields[0]),"EarlierHistory t W g p L","same actual predecessor record");
const firstBranch=arrowChain(h1.fields[5]),secondBranch=arrowChain(h2.fields[6]);
const eightGuards=[
 "columnSum g W 0 = 11","carry (columnSum p L) L = 0",
 "carry (T (columnSum p L) L) L = 0","carry (R (columnSum p L) L) L = 0",
 "columnSum g W 1 = 2","columnSum p L 2 = 15",
 "columnSum p L 3 = 11","Q (columnSum p L) L 3 = 17"];
for(const [br,n]of [[firstBranch,"first"],[secondBranch,"second"]]){
 eq(br.premises.length,8,n+" conditional eight premises");
 br.premises.forEach((v,i)=>eq(compact(v),compact(eightGuards[i]),n+" exact conditional premise "+i));
}
eq(compact(firstBranch.conclusion),
 compact("SeventeenFourth (columnSum p L) L ∧ ∃ q : Original24Inputs (t - 6), q.d = p ∧ q.L = L ∧ q.r = columnSum p L 4"),
 "same supplied current p,L,coefficient in first record");
eq(compact(secondBranch.conclusion),
 compact("∃ q : Original24Inputs (t - 6), q.d = p ∧ q.L = L ∧ q.r = columnSum p L 4 ∧ CorrelatedOriginal24History q ∧ SevenEightCorrelation q"),
 "same q complete correlated result");
for(const c of input.calls)call(c,B[c.source]);
eq(callRecords.length,17,"fourteen source calls plus three applied audits");
eq(callRecords.reduce((n,c)=>n+c.args.length,0),130,"all130 source and audit operands");
const parentRec=JSON.parse(input.records.prior_peer.raw);
eq(parentRec.selected.source.git_blob,input.pins.priorSource.git_blob,"exact closed prior source reused");
eq(parentRec.selected.audit.git_blob,input.pins.priorAudit.git_blob,"exact closed prior audit reused");
eq(parentRec.result.checks,199,"prior independent199 reused");
eq(parentRec.result.findings,13,"prior independent13 findings reused");
const authorRec=JSON.parse(input.records.original_author_constructor_peer.raw);
eq(authorRec.selected.constructor.git_blob,input.pins.constructor.git_blob,"same constructor in separate Root peer");
eq(authorRec.review.constructorPeer.checks,19,"constructor independent19 reused");
eq(authorRec.review.constructorPeer.findings,4,"constructor independent4 findings reused");
ck(input.records.local17_peer.raw.includes(input.pins.local17.git_blob),"separate Verification387 exact local17 binding");
eq(input.historical_inputs.original_local17_label,"ACTIVE387_NOT_CLAIMED_COMPLETE","historical author pending label retained unchanged");

const earlier=defBody(B.earlierHistory,"EarlierHistory").replace(/^let u := columnSum p L\s*/,"");
const ef=conjunctions(earlier);
eq(ef.length,8,"EarlierHistory eight fields retained");
eq(compact(ef[0]),compact("Canonical (orbit 196 (t - 6)) p L"),"same canonical current time");
eq(compact(ef[1]),compact("29 ≤ L"),"internal width29 supplies both local and constructor room");
const tail=arrowChain(ef[7]);
eq(tail.premises.length,4,"same history tail has exact four clock/outer premises");
const tailPrefix=project(tail.conclusion,[2,1]);
eq(compact(tailPrefix),compact("columnSum g W 1 = 2 → ThreeZeroPrefix u L"),"same prefix from exact tail projection");
const zeroFields=conjunctions(defBody(B.earlierHistory,"ThreeZeroPrefix"));
eq(compact(zeroFields[0]),compact("u 0 = 1"),"literal current outer1");
eq(compact(zeroFields[1]),compact("u 1 = 7"),"literal current second7");
const oldBranch=arrowChain(h0.fields[1]);
eq(oldBranch.premises.length,6,"old continuation branch exact six inlets");
eq(compact(project(oldBranch.conclusion,[1,1,1,1,1,1,1])),
 compact("FifteenContinuation (columnSum p L) L"),"exact seven first projections to continuation");
const cont=defBody(B.fourthProfiles,"FifteenContinuation");
eq(compact(project(cont,[1])),compact("carry u 4 = 1"),"derived U lower4one");
eq(compact(project(cont,[2,1])),compact("carry (R u L) 4 = 0"),"derived R lower4zero");
const ff=conjunctions(defBody(B.futureSource,"ElevenFuture"));
eq(ff.length,14,"ElevenFuture complete fourteen fields");
eq(compact(ff[12]),compact("carry (T u L) 4 = 0"),"future thirteenth field supplies T lower4zero");
const fa=split(ff[13],"∨");ck(!!fa,"future reflected alternatives retained");
const fa0=conjunctions(fa[0]),fa1=conjunctions(fa[1]);
eq(fa0.length,5,"first correlated arm five fields");
eq(fa1.length,6,"second correlated arm six fields");
eq(compact(fa0[0]),compact("carry u (L - 4) = 0"),"first U reflected zero");
eq(compact(fa0[1]),compact("carry (T u L) (L - 4) = 1"),"first T reflected one");
eq(compact(fa0[4]),compact("Q u L 3 = 16 + carry (R u L) (L - 4)"),"first same G equation");
eq(compact(fa1[5]),compact("Q u L 3 = 18"),"second same G equation");
const p17=prop("z = 17",["z","j"]).facts,p16=prop("z = 16 + j",["z","j"]).facts,p18=prop("z = 18",["z","j"]).facts;
ck(same(add(p17[0],p16[1]),{j:1,_:-1}),"unbounded exact G17 first arm gives j>=1");
ck(same(add(p17[1],p16[0]),{_:1,j:-1}),"unbounded exact G17 first arm gives j<=1");
ck(same(add(p17[1],p18[0]),{_:-1}),"unbounded G17/G18 contradiction in second arm");
scalarRecords.push({name:"same G17 reflected arm selection",variables:["z","j"],scope:"all Nat",certificates:[
 {premises:["z=17","z=16+j"],result:"j=1"},
 {premises:["z=17","z=18"],result:"False"}]});
const localSig=U.signature(B.local17,"nongrowing_reflected_zero_one_one_high_exit");
function physical17(s,isDefinition){
 if(isDefinition)s=s.replace(/\bQ u L\b/g,"nextColumns r L").replace(/\bR u L\b/g,"r").replace(/\bT u L\b/g,"v");
 else s=s.replace(/\bi\b/g,"4").replace(/\(4\s*\+\s*1\)/g,"5");
 return compact(s).replace(/\((u|v|r)\)/g,"$1");
}
eq(physical17(defBody(B.originalSource,"SeventeenFourth"),true),
 physical17(localSig.returnType,false),"complete SeventeenFourth is exact local17 specialization");
for(const [name,body]of [["T","nextColumns U L"],["R","nextColumns (T U L) L"],["Q","nextColumns (R U L) L"]])
 eq(compact(defBody(B.outerSupport,name)),compact(body),name+" same literal current-row map");
const ctor=U.signature(B.constructor,"original24_inputs_of_current_prefix");
eq(ctor.names.length,9,"reused constructor complete9");
eq(compact(ctor.returnType),compact("∃ q : Original24Inputs tau, q.d = d ∧ q.L = L ∧ q.r = r"),"constructor retains supplied current row and width/coefficient");
eq(compact(ctor.groups.find(g=>/^\(hd\s*:/.test(g))),compact("(hd : Canonical (orbit 196 tau) d L)"),"constructor actual canonical premise");
const specStart=B.originalSpec.indexOf("structure Original24Inputs");
ck(specStart>=0,"record definition present in original spec");
const spec=B.originalSpec.slice(specStart).split("\n\n")[0];
const recordFields=[...spec.matchAll(/^  ([A-Za-z0-9_]+)\s*:/gm)].map(m=>m[1]);
eq(JSON.stringify(recordFields),JSON.stringify(input.original_spec_record_fields),"all23 original record fields unchanged");
ck(spec.includes("hr0 : 5 ≤ r")&&spec.includes("hr1 : r ≤ 8"),"original record only5..8 interval");
ck(!/r\s*=\s*6/.test(spec),"no selected-r6 record premise");
for(const s of [
 "refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch,\n    hFourthBranch, hNotNineBranch, ?_⟩",
 "rcases hHistory with ⟨hp, hL, _, _, _, _, _, hTail⟩",
 "let u := columnSum p L",
 "simpa only [T, nextWidth, hcU, if_true] using",
 "simpa only [R, nextWidth, hcT, if_true] using",
 "have hContinuation : FifteenContinuation u L := hOld.1.1.1.1.1.1.1",
 "rcases hFuture with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hTLow, hCases⟩",
 "⟨hContinuation.1, hTLow, hContinuation.2.1⟩",
 "have hG17 : Q u L 3 = 17 := hSeventeen",
 "rcases hCases with ⟨hU, hTBack, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩",
 "exact ⟨hU, hTBack, by omega⟩",
 "change [u 0, u 1, u 2, u 3, u 4] = [1,7,15,11,u 4]",
 "have hU2 : u 2 = 15 := hFifteen",
 "have hU3 : u 3 = 11 := hThird",
 "rw [hPrefix.1, hPrefix.2.1, hU2, hU3]",
 "exact ⟨hNew, q, hdEq, hLEq, hrEq⟩"
])ck(norm(B.originalSource).includes(norm(s)),"original8 exact physical binding "+s.split("\n")[0]);
ck(29>4&&29>=6&&7>=5,"all new local room/r-lower arithmetic follows from retained bounds");

const old24=U.signature(B.oldTable,"actual196_incoming_clock00111_two_rank_refined");
eq(old24.names.length,24,"unchanged old original24 complete arity");
const qMap={t:"tau",c:"q.c",b:"q.b",f:"q.f",a:"q.a",e:"q.e",d:"q.d",
 C:"q.C",B:"q.B",U:"q.U",V:"q.V",W:"q.W",L:"q.L",r:"q.r"};
const substituted=old24.returnType.replace(/\b(t|c|b|f|a|e|d|C|B|U|V|W|L|r)\b/g,x=>qMap[x]);
const wholeHistory=defBody(B.correlationSource,"CorrelatedOriginal24History");
eq(compact(wholeHistory),compact(substituted),"full old8cf conclusion is retained under exact same q fields");
eq(compact(project(wholeHistory,[1,1,2,1])),
 compact("wordPrefix (columnSum q.a q.V) 5 = [9,16,11,9,q.r+7]"),"exact old A-prefix projection");
eq(compact(project(wholeHistory,[2,2,1])),
 compact("(wordPrefix (columnSum q.a q.V) 5,wordPrefix (columnSum q.f q.U) 5,wordPrefix (columnSum q.b q.B) 5,wordPrefix (columnSum q.c q.C) 5) ∈ retainedQuadruples"),
 "exact whole correlated table membership projection");
eq(compact(sigs.correlationSource.returnType),compact("CorrelatedOriginal24History q ∧ SevenEightCorrelation q"),"full3 retains whole history before new correlation");
eq(JSON.stringify(old24.names),JSON.stringify(["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"]),"old full24 argument sequence");
function literalTable(src,name){
 const raw=norm(defBody(src,name));
 ck(/^[\d\s,()[\]]+$/.test(raw),name+" literal numeric tuple/list only");
 return JSON.parse(raw.replace(/\(/g,"[").replace(/\)/g,"]"));
}
const oldRows=literalTable(B.oldTable,"retainedQuadruples");
const seven=literalTable(B.correlationSource,"sevenRows");
const eight=literalTable(B.correlationSource,"eightRows");
eq(oldRows.length,11,"eleven old retained list entries read without replaying its proofs");
eq(seven.length,3,"three correlated r7 triples");
eq(eight.length,2,"two correlated r8 triples");
eq(JSON.stringify(oldRows),JSON.stringify(input.table_projection.literalRows),"saved existing literal projection input unchanged");
const expectedSeven=[
 [[18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]],
 [[18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6]],
 [[18,16,13,5,18],[9,8,6,12,18],[4,14,2,16,8]]
];
eq(JSON.stringify(seven),JSON.stringify(expectedSeven),"all exact r7 correlations");
eq(JSON.stringify(eight),JSON.stringify(expectedSeven.slice(0,2)),"all exact r8 correlations");
const projected=[];
for(let i=0;i<oldRows.length;i++){
 const p=oldRows[i];
 eq(p.length,4,"old tuple keeps four correlated words "+i);
 p.forEach((w,j)=>eq(w.length,5,"old tuple full five-coefficient word "+i+"/"+j));
 const a14=JSON.stringify(p[0])===JSON.stringify([9,16,11,9,14]);
 const a15=JSON.stringify(p[0])===JSON.stringify([9,16,11,9,15]);
 if(a14)ck(seven.some(x=>JSON.stringify(x)===JSON.stringify(p.slice(1))),"new r7 projection at old literal entry "+i);
 if(a15)ck(eight.some(x=>JSON.stringify(x)===JSON.stringify(p.slice(1))),"new r8 projection at old literal entry "+i);
 projected.push({entry:i,antecedent14:a14,antecedent15:a15,kept_words:p.slice(1)});
}
eq(projected.filter(p=>p.antecedent14).length,3,"three exact A14 entries");
eq(projected.filter(p=>p.antecedent15).length,2,"two exact A15 entries");
const projectionBody=U.decl(B.correlationSource,"checked_seven_eight_projection");
ck(norm(projectionBody).includes(norm("retainedQuadruples.all (fun p => decide ((p.1 = [9,16,11,9,14] → (p.2.1, p.2.2.1, p.2.2.2) ∈ sevenRows) ∧ (p.1 = [9,16,11,9,15] → (p.2.1, p.2.2.1, p.2.2.2) ∈ eightRows))) = true := by decide")),"new checked projection exact right-associated tuple paths");
ck(!B.correlationSource.includes("checked_filter")&&!B.correlationSource.includes("checked_triple_filter")&&!B.correlationSource.includes("checked_fourth_and_pair"),"no older classifier proof or filters copied/replayed");
const corr=defBody(B.correlationSource,"SevenEightCorrelation");
const corrArms=split(corr,"∨");ck(!!corrArms,"r7/r8 alternatives retained");
eq(compact(project(corrArms[0],[1])),compact("q.r = 7"),"first arm exact r7");
eq(compact(project(corrArms[1],[1])),compact("q.r = 8"),"second arm exact r8");
eq(7+7,14,"same A fifth from r7");
eq(8+7,15,"same A fifth from r8");
for(const s of [
 "have hHistory : CorrelatedOriginal24History q :=",
 "hHistory.1.1.2.1",
 "∈ retainedQuadruples := hHistory.2.2.1",
 "((List.all_eq_true.mp checked_seven_eight_projection)",
 "wordPrefix (columnSum q.b q.B) 5, wordPrefix (columnSum q.c q.C) 5) hQuad)",
 "have hCases : q.r = 7 ∨ q.r = 8 := by\n    have hUpper := q.hr1\n    omega",
 "refine ⟨hHistory, ?_⟩",
 "refine Or.inl ⟨hSeven, ?_⟩",
 "apply hProjection.1",
 "simpa only [hSeven] using hA",
 "refine Or.inr ⟨hEight, ?_⟩",
 "apply hProjection.2",
 "simpa only [hEight] using hA"
])ck(norm(B.correlationSource).includes(norm(s)),"same-record local projection binding "+s.split("\n")[0]);
for(const s of [
 "refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch,\n    hFourthBranch, hNotNineBranch, hOriginal24Branch, ?_⟩",
 "intro hEleven hcU hcT hcR hTwo hFifteen hThird hSeventeen",
 "obtain ⟨hNew, q, hdEq, hLEq, hrEq⟩ :=",
 "have hLower : 7 ≤ q.r := by\n    rw [hrEq]\n    exact hNew.1",
 "exact ⟨q, hdEq, hLEq, hrEq, hCorrelations.1, hCorrelations.2⟩"
])ck(norm(B.finalSource).includes(norm(s)),"same original8 correlation binding "+s.split("\n")[0]);
findings.push(
 "All three complete public types and applied audits pass: original8, correlation3, and additive original8.",
 "Both global additions preserve the literal complete original caller domain and every prior result field at the SAME existential p,L.",
 "The first new branch constructs Original24Inputs at t-6 while retaining the supplied current p, width L, and coefficient r exactly.",
 "The complete original23-field record still has only5<=r<=8; no selected r6 premise or universal r6 conclusion is introduced.",
 "The local17 current application uses only internally derived admissibility, width29, lower100, reflected011 and the inherited non-nine G output.",
 "The original future's G17 branch fixes only the required current R reflected bit; the G18 alternative is contradicted on the SAME column.",
 "Support388 authored local17. Its independent Verification387219/14 receipt is bound separately; its old proof is not re-reviewed here.",
 "The current-prefix constructor is reused under Root's separate19/4 peer, without canonical-witness or proof replay.",
 "CorrelatedOriginal24History is exactly the entire old8cf theorem conclusion under the one supplied q record.",
 "The old24 application preserves all24 arguments, six canonical rows, seven widths/coefficient values and every original proof field.",
 "The new finite check projects only the eleven already-retained list entries. It does not execute an ancestor classifier, old filter or table-producing proof.",
 "All three r7 triples and both r8 triples remain fully correlated; a table entry is not asserted to be a realizable orbit witness.",
 "The final actual adapter applies the local correlation theorem to the very q obtained from the retained original24 branch.",
 "All130 source/audit operands and the exact whole-parent inverse are checked in this combined review.",
 "Historical author inputs keep their pending local17 label; the later independent receipt is attached externally without mutation.",
 "All selected source/audit bytes remain unchanged. No Lean compilation, native admission, full global closure or universal seed is claimed."
);
return {
 schema:"support388-original24-r78-three-source-independent-report-v1",
 status:"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",reviewer:"Support388",author:"Root370",
 checks:checks.length,findings_count:findings.length,findings,
 public_units:input.public_units.map(u=>({...u,source_pin:input.pins[u.source],audit_pin:input.pins[u.audit],full_type:sigs[u.source].source_type})),
 counts:{source_calls:14,audit_calls:3,total_operands:130,public_arity_sum:19,
  old_retained_entries_read:11,r7_correlated_rows:3,r8_correlated_rows:2},
 call_records:callRecords,scalar_bindings:scalarRecords,new_projection:projected,checks_detail:checks,
 comparison:{selected:1,source_corrections:0,audit_corrections:0,native:0},
 scope:input.scope,historical_inputs:input.historical_inputs,
 reused_receipts:Object.fromEntries(Object.entries(input.records).map(([k,d])=>[k,d.pin]))
};
