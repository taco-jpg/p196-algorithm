function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,compact,prop,project,afterArrows,spine};")(),checks=[];
function ok(name,value,detail){if(!value)throw Error("FAILED "+name+(detail===undefined?"":" "+JSON.stringify(detail)));checks.push({name,pass:true,...(detail===undefined?{}:{detail})});}
function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function vp(x,label){const p=pin(x.raw);ok("whole-pin-"+label,["git_blob","bytes","sha256"].every(k=>p[k]===x.pin[k]));}
function flat(s){return P.compact(s).replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(Number(a)+Number(b))).replace(/[()]/g,"");}
function stripLets(s){s=s.trim();while(s.startsWith("let ")){const n=s.indexOf("\n");if(n<0)throw Error("unterminated let");s=s.slice(n+1).trim();}return s;}
function ors(n){return n.kind==="or"?[...ors(n.left),...ors(n.right)]:[n];}
function inst(s,mp){return s.replace(/\b(d|u|r|q|s|N|i)\b/g,x=>mp[x]??x);}
function args(s){let depth=0,t="",out=[];for(const c of s.trim()){if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){if(t){out.push(t);t="";}}else t+=c;}if(t)out.push(t);if(depth)throw Error("unbalanced arguments");return out;}
for(const[k,x]of Object.entries(O))vp(x,k);
for(const[k,x]of Object.entries({parent:I.parent.source,parent_audit:I.parent.audit,donor:I.donor.source,old_parent:I.donor.old_parent,frame:I.frame.source,guard:I.all_guards.source,foundation:I.foundation,double:A.double}))vp(x,k);
for(const[k,p]of Object.entries(I.points)){vp(p.source,k+"-source");vp(p.audit,k+"-audit");}
const D=P.decl(O.source.raw,"theorem "+I.endpoint),B=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),body=D.body;
ok("original24-domain-literal",D.names.length===24&&D.domain===B.domain&&JSON.stringify(D.names)===JSON.stringify(B.names));
ok("whole-header-inverse",D.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===B.header);
const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
ok("whole-audit-inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
ok("whole-saved-proof",body===I.proof);
ok("one-public-and-no-private-duplication",(O.source.raw.match(/^theorem /gm)||[]).length===1&&!/^private theorem /m.test(O.source.raw));
ok("no-placeholder-or-native",!/(?:\bsorry\b|\badmit\b|native_decide|^axiom )/m.test(O.source.raw+O.audit.raw));
ok("no-unavailable-tactic-or-lint-suppression",!/(?:by_contra|set_option linter|set_option warningAsError false)/.test(O.source.raw));
const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),aold=P.prop(I.auditOldPal),anow=P.prop(I.auditNewPal);
ok("same-future-Pal",old.kind==="arrow"&&now.kind==="arrow"&&P.compact(old.left.raw)===P.compact(now.left.raw));
ok("whole-old-result-retained",now.right.kind==="and"&&P.compact(now.right.left.raw)===P.compact(old.right.raw));
ok("only-new-conclusion",P.compact(now.right.right.raw)===P.compact(I.extra));
ok("whole-old-audit-result",anow.kind==="arrow"&&anow.right.kind==="and"&&P.compact(anow.right.left.raw)===P.compact(aold.right.raw));
const after=P.afterArrows(P.prop(I.extra),I.guards.map(g=>P.prop(g).raw));
ok("same-seven-guards-and-six-seven-choice",I.guards.length===8&&P.compact(I.guards[7])==="(columnSumfU16=6∨columnSumfU16=7)");
ok("same-let-chain",after.raw.startsWith(I.futureLets));
const result=P.prop(stripLets(after.raw)),D28=P.decl(I.points.two_three.source.raw,"theorem "+I.points.two_three.endpoint),D19=P.decl(I.points.following.source.raw,"theorem bounded_one_zero_one_ports");
ok("complete28-result-instantiated",P.compact(result.left.raw)===P.compact(inst(D28.result,{d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",N:"(U+3)",i:"16"})));
ok("six-excludes-four-only",P.compact(P.project(result,[2,1]).raw)==="ff16=6→ss16≠4");
ok("complete19-result-instantiated",P.compact(P.afterArrows(P.project(result,[2,2]),["ff 16=7","ss 16=4"]).raw)===P.compact(inst(D19.result,{d:"dd",u:"uu",r:"rr",q:"qq",N:"(U+3)",i:"17"})));
ok("same-wrapper-literal",body.startsWith(I.copiedBlocks.wrapper));
ok("same-eight-witnesses",body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("same-matchedStop",body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,\n    hNine,hRoomF,hSelected,?_⟩"));
const e665=P.project(old.right,I.paths.toE665),old665=P.prop(I.donor.sourceOldPal).right;
ok("whole-e665-path",P.compact(e665.raw)===P.compact(old665.raw));
ok("seven-exact-parent-projections",body.includes("have hE665 := hExisting.1.1.1.1.1.1.1"));
const base=P.project(e665,I.paths.withinE665.base),ten=P.afterArrows(P.project(e665,I.paths.withinE665.ten),I.guards.slice(0,7)),joined=P.afterArrows(P.project(base,I.paths.withinE665.base_joined),I.guards.slice(0,6));
ok("base-room16-existing",flat(P.afterArrows(P.project(base,I.paths.withinE665.base_room),[I.guards[0]]).left.raw)==="16≤N");
ok("base-F8zero-existing",flat(P.afterArrows(P.project(base,I.paths.withinE665.base_F8),[I.guards[0]]).left.raw)==="columnSumfU8=0");
for(const k of["room","age","prefix_frame"]){ok("literal-donor-"+k,I.donor.proof.includes(I.copiedBlocks[k])&&body.includes(I.copiedBlocks[k]));}
ok("room16-reflection-at-two",I.copiedBlocks.room.includes("have hUEq : U=17")&&I.copiedBlocks.room.includes("U-1-2=14"));
ok("room17-reflection-at-two",I.copiedBlocks.room.includes("have hUEq : U=18")&&I.copiedBlocks.room.includes("U-1-2=15"));
ok("internal-room-uses-original-F2-F14-F15",body.includes("hF14Two hF15Ten")&&body.includes("have hRoom17 : 17<N")&&!D.domain.includes("17<N"));
const fwd=P.project(P.prop(stripLets(P.project(joined,[2,2]).raw)),[2]);
ok("same-S-back16-projection",flat(P.project(fwd,[2,2,1]).raw)==="backCarryssU+3+116=0");
ok("same-V-back16-projection",flat(P.project(fwd,[2,2,2,1]).raw)==="backCarryvvU+3+116=0");
const tf=P.prop(stripLets(P.project(ten,[2,2,2,2,2]).raw)),mode=P.project(tf,[1]),range=P.project(tf,[2,1]),grow=P.project(tf,[2,2]);
const modeExpected=["dd15=8","uu15=17","rr15=14","qq15=10","ss15=4","backCarryddU+316=0","backCarryuuU+316=0","backCarryrrU+316=1","backCarryqqU+315=1","carrydd16=0","carryuu16=1","carryrr16=1","carryqq16=1","carryss16=0"];
const modeActual=P.spine(mode).map(x=>flat(x.raw));
ok("complete-current-mode14",JSON.stringify(modeActual)===JSON.stringify(modeExpected),modeActual);
ok("range-current-D2to4",flat(range.raw)==="2≤dd16∧dd16≤4");
ok("next-low-A17-zero",flat(P.project(grow,[2,2,2,1]).raw)==="carryaa17=0");
const growing=P.afterArrows(P.project(grow,[2,2,2,2]),[range.raw]);
ok("current-A-back16-zero",flat(P.project(growing,[2,1]).raw)==="backCarryaaU+116=0");
const four=ors(P.project(growing,[2,2]));
const expectedGrowing=[
 ["ff16=6","aa16=7","ee16=10","dd16=2","carryff17=0","carryee17=1","backCarryeeU+216=1"],
 ["ff16=7","aa16=8","ee16=11","dd16=3","carryff17=0","carryee17=1","backCarryeeU+216=1"],
 ["ff16=8","aa16=9","ee16=12","dd16=4","carryff17=0","carryee17=1","backCarryeeU+216=1"],
 ["ff16=9","aa16=0","ee16=3","dd16=4","carryff17=1","carryee17=0","backCarryeeU+216=0"]];
ok("four-retained-growing-rows",four.length===4);
for(let i=0;i<four.length;i++)ok("retained-growing-row-"+i,JSON.stringify(P.spine(four[i]).map(x=>flat(x.raw)))===JSON.stringify(expectedGrowing[i]));
const applications=[
 {key:"small",name:"nongrowing_two_zero_backs_small",end:"\n  have hGuards",expected:["ss","vv","((U+3)+1)","16","hSA","hVA","(by omega)","hSNG","rfl","hSL16","hSB16","hVB16"]},
 {key:"two_three",name:"two_three_ten_small_future_ports",end:"\n  have hFollowingBound",expected:["dd","uu","rr","qq","ss","(U+3)","16","hDA","hUA","hRA","hQA","(by decide)","(by omega)","hDNG","hUNG","hRNG","hQG","rfl","rfl","rfl","rfl","hDTwoThree","⟨hDL16,hUL16,hRL16,hQL16⟩","⟨hDB16,hUB16,hRB16⟩","hQ15","hQB15","hSBound.1","hNotThree"]},
 {key:"following",name:"two_growing_seven_eight_following_bound",end:"\n  have hSixBound",expected:["aa","ee","dd","(U+1)","17","hAA","hEA","(by decide)","(by omega)","hAG","hEG","rfl","rfl","hAEPairs","⟨hAL17,hCurrent.2.1⟩","⟨hAB16,hCurrent.2.2⟩"]},
 {key:"following",name:"bounded_one_zero_zero_impossible",end:"\n    · have hBad := hThree.1",expected:["dd","uu","rr","(U+3)","17","hDA","hUA","hRA","(by omega)","hDNG","hUNG","rfl","rfl","⟨hFuturePorts.1,hFuturePorts.2.1⟩","⟨hDB17,hUB17,hRB17⟩","(hSixBound hSix)"]},
 {key:"following",name:"bounded_one_zero_one_ports",end:null,expected:["dd","uu","rr","qq","(U+3)","17","hDA","hUA","hRA","(by omega)","hDNG","hUNG","hRNG","rfl","rfl","rfl","⟨hFuturePorts.1,hFuturePorts.2.1,hFuturePorts.2.2.1⟩","⟨hDB17,hUB17,hRB17⟩","hSevenBound"]}
];
const bindings=[];
for(const ap of applications){const point=I.points[ap.key],d=P.decl(point.source.raw,"theorem "+ap.name),label=point.module.replace(/^P196\.Direct196Nongrowth\./,"")+"."+ap.name,from=body.indexOf(label)+label.length,to=ap.end===null?body.length:body.indexOf(ap.end,from);ok("application-present-"+ap.name,from>=label.length&&to>=from);const actual=args(body.slice(from,to));ok("complete-call-"+ap.name,actual.length===d.names.length&&JSON.stringify(actual)===JSON.stringify(ap.expected),{arity:actual.length});for(let i=0;i<d.names.length;i++){ok("argument-"+ap.name+"-"+d.names[i],actual[i]===ap.expected[i]);bindings.push({endpoint:ap.name,name:d.names[i],type:d.groups.find(g=>g.names.includes(d.names[i])).type,argument:actual[i]});}}
ok("A-width-is-U-plus-one",applications[2].expected[3]==="(U+1)");
ok("NG-width-is-U-plus-three",applications[1].expected[5]==="(U+3)"&&applications[3].expected[3]==="(U+3)"&&applications[4].expected[4]==="(U+3)");
const P28=P.prop(D28.result),ports=P.project(P28,[2,2,2]),two=ports.left,three=ports.right,twoCases=ors(P.project(two,[2,2,2])),threeCases=ors(P.project(three,[2,2]));
ok("complete-seven-cases",twoCases.length===3&&threeCases.length===4);
const scalarRows=[
 [2,4,9,0,1,0,0,1],[2,4,10,1,2,0,1,0],[2,5,11,3,4,1,0,0],
 [3,6,14,9,0,0,1,0],[3,6,14,9,1,0,1,0],[3,6,14,10,2,0,1,1],[3,7,15,12,4,1,0,1]];
const expectedSeven=scalarRows.map(v=>["ui="+v[1],"ri="+v[2],"qi="+v[3],"si="+v[4],"backCarrydNi+1="+v[5],"backCarryuNi+1="+v[6],"backCarryrNi+1="+v[7]]);
for(let i=0;i<7;i++){const c=[...twoCases,...threeCases][i],actual=P.spine(c).slice(0,7).map(x=>flat(x.raw));ok("seven-source-case-"+i,JSON.stringify(actual)===JSON.stringify(expectedSeven[i]),actual);}
ok("only-D2-S4-has-back100",scalarRows.filter(r=>r[0]===2&&r[4]===4).length===1&&JSON.stringify(scalarRows[2].slice(5))==="[1,0,0]");
ok("only-D3-S4-has-back101",scalarRows.filter(r=>r[0]===3&&r[4]===4).length===1&&JSON.stringify(scalarRows[6].slice(5))==="[1,0,1]");
ok("next-lows-DUR001-literal",flat(P.project(P28,[1]).raw)==="carrydi+1=0"&&flat(P.project(P28,[2,1]).raw)==="carryui+1=0"&&flat(P.project(P28,[2,2,1]).raw)==="carryri+1=1");
ok("D2-S4-exact-three-back-extraction",body.includes("⟨_hU16,_hR16,_hQ16,_hS16,hDB17,hUB17,hRB17⟩ := hFourS"));
ok("D3-S4-exact-four-back-extraction",body.includes("⟨_hU16,_hR16,_hQ16,_hS16,hDB17,hUB17,hRB17,_hQB16⟩ := hFourS"));
const G=P.decl(I.all_guards.source.raw,"theorem "+I.all_guards.endpoint),F=P.decl(I.frame.source.raw,"theorem "+I.frame.endpoint);
ok("existing-allguards-full7",G.names.length===7&&G.result.includes("∀ i, i<N+1"));
ok("existing-full-frame7",F.names.length===7);
ok("same-canonical-allguards-call",body.includes("t U f (by omega) hf (by omega) hPrefix7 hPal hF17 hF8"));
ok("same-S16-inlet",body.includes("(carry ss 16+carry ss ((U+3)+1-1-16))")&&body.includes("(carry vv 16+carry vv ((U+3)+1-1-16))"));
ok("no-S17-guard",!body.includes("hGuards 17")&&!body.includes("DoubleLowGuard (ss 17)"));
ok("no-added-guard-domain",!D.domain.includes("DoubleLowGuard"));
ok("same-S3-closure",body.includes("simpa [_root_.Direct196Nongrowth.DoubleLowGuard,hThree] using hGuard16"));
const def="def DoubleLowGuard (a s t : Nat) : Prop :=\n  a % 5 = 0 ∨\n  (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨\n  (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨\n  (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))";
ok("exact-existing-Double-definition",A.double.raw.includes(def)&&!def.includes("a % 5 = 3"));
ok("no-extra-tails-or-caller",D.domain===B.domain&&!D.domain.includes("ss")&&!D.domain.includes("hSBound"));
const findings=[
"The complete original24 domain, parent result and expanded audit retract literally.",
"The same eight witnesses and matchedStop remain; all branch assumptions are conclusion-side under the existing future palindrome.",
"The exact seven-conjunct path reaches the previously reviewed e665 caller context; no alternate older witness is introduced.",
"The strict17<N width proof is a literal copy of the reviewed actual25f proof, using F2=13 against F14=2 and F15=10 at the two boundaries.",
"The SAME F/A/E/D/U/R/Q/S/V frame and canonical age proof are copied literally from the reviewed donor.",
"S16<=4 is supplied by the existing small-S theorem using the retained S/V reflected16 zeros and current S-low16 zero.",
"The actual all-index guard at S16 alone excludes coefficient3; no S17 guard occurs.",
"The full28 current/following case result is retained, including both Q9 boundary modes and the free next Q reflected bit elsewhere.",
"F16six/seven are tied to A/E previous seven/ten or eight/eleven by the retained Future63 rows.",
"The full16 growing bound is applied at17 with A-width U+1; the following nongrowing points use widthU+3.",
"Only the D2/S16four case has following back100; full16 impossibility removes it in the F16six arm.",
"The D3/S16four case has following back101; full19 gives D17=U17=9,R17=18 and both correlated Q17=17/18 alternatives.",
"All91 new supplier arguments and complete public result instantiations are recorded.",
"Supplier mathematics is reused at its exact recorded authority; no parent, generic or native status is promoted.",
"No old census, graph, source suite, host or native execution was performed."
];
return{schema:"p196-two-three-actual24-author-composition-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,check_results:checks,findings_detail:findings,applications:bindings,selections:scalarRows,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,v.pin])),dependency_qualifications:{parent:I.parent.authority,points:Object.fromEntries(Object.entries(I.points).map(([k,p])=>[k,p.authority])),frame:I.frame.authority,all_guards:I.all_guards.authority},native:0};
}