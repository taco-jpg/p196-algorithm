function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,afterArrows,spine,compact};")(),checks=[];
function ok(n,v,d){if(!v)throw Error("FAILED "+n+(d===undefined?"":" "+JSON.stringify(d)));checks.push({name:n,pass:true,...(d===undefined?{}:{detail:d})});}
function pin(s){const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function vp(n,x){const q=pin(x.raw);for(const k of["git_blob","bytes","sha256"])ok("whole-cached-"+n+"-"+k,q[k]===x.pin[k]);}
function flat(s){let r=P.compact(s);for(;;){const t=r.replace(/\((\d+)\)/g,"$1").replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(+a + +b));if(t===r)break;r=t;}return r.replace(/[()]/g,"");}
function strip(s){s=s.trim();while(s.startsWith("let "))s=s.slice(s.indexOf("\n")+1).trim();return s;}
function ors(n){return n.kind==="or"?[...ors(n.left),...ors(n.right)]:[n];}
function args(s){let depth=0,t="",out=[];for(const c of s.trim()){if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){if(t){out.push(t);t="";}}else t+=c;}if(t)out.push(t);if(depth)throw Error("argument boundary");return out;}
for(const[k,x]of Object.entries(O))vp(k,x);
for(const[k,x]of Object.entries({parent:I.parent.source,parentAudit:I.parent.audit,point:I.point.source,pointAudit:I.point.audit,pointPeer:I.point.peer,donor:I.donor.source,allGuards:I.all_guards.source,frame:I.frame.source,foundation:I.foundation,double:I.double}))vp(k,x);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),b=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),body=d.body,oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
ok("full24-literal-domain",d.names.length===24&&d.domain===b.domain&&JSON.stringify(d.names)===JSON.stringify(b.names));
ok("complete-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===b.header);
ok("complete-expanded-audit-inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),oa=P.prop(I.auditOldPal),na=P.prop(I.auditNewPal);
ok("whole-parent-result",now.kind==="arrow"&&now.right.kind==="and"&&P.compact(now.right.left.raw)===P.compact(old.right.raw));
ok("whole-audit-parent",na.kind==="arrow"&&na.right.kind==="and"&&P.compact(na.right.left.raw)===P.compact(oa.right.raw));
ok("same-Pal-guard",P.compact(now.left.raw)===P.compact(old.left.raw));
ok("exact-added-implication",P.compact(now.right.right.raw)===P.compact(I.extra));
ok("same-eight-original-guards",I.guards.length===8&&flat(I.guards[7])==="columnSumfU16=7");
const extra=P.afterArrows(P.prop(I.extra),I.guards);
ok("same-future-aliases",extra.raw.startsWith(I.futureLets));
const result=P.prop(strip(extra.raw)),rf=P.spine(result.right);
ok("same-S16-four-guard",result.kind==="arrow"&&flat(result.left.raw)==="ss16=4");
ok("complete-four-result-components",rf.length===4&&flat(rf[0].raw)==="dd18≠12"&&flat(rf[1].raw)==="ff18≠5"&&flat(rf[2].raw)==="ff18≠14");
ok("exact-four-remaining-rows",P.compact(rf[3].raw)===P.compact(I.fourRows)&&ors(rf[3]).length===4);
ok("one-public-no-private-lemma",(O.source.raw.match(/^theorem /gm)||[]).length===1&&!O.source.raw.includes("private theorem"));
ok("literal-complete-proof",body.trimEnd()===I.proof.trimEnd());
ok("no-hole-or-suppression",!/(\bsorry\b|\badmit\b|^axiom |native_decide|by_contra|set_option linter|warningAsError false)/m.test(O.source.raw+O.audit.raw));
ok("same-eight-witnesses",body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("same-matchedStop",body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
ok("same-inner-group-guards",body.includes("intro hM11 hGroup hF6"));
ok("whole-hExisting-returned",body.includes("refine ⟨hExisting,?_⟩"));
ok("width27-retained",flat(P.project(old.right,[1,2]).raw)==="27≤N"&&body.includes("have hN27 : 27≤N := hExisting.1.2"));
ok("no-new-boundary-reflection-proof",!body.includes("hNEq")&&!body.includes("have hSym"));
const aee=P.project(old.right,[1,1]),ba1a=P.project(aee,[1]),one=P.prop(strip(P.afterArrows(P.project(aee,[2]),I.guards).raw)),oneFields=P.spine(P.afterArrows(one,["ss 16=4"]));
ok("all-aee23-fields-retained",oneFields.length===23&&P.compact(P.afterArrows(one,["ss 16=4"]).raw)===P.compact(I.paths.oldSevenResult));
const growNeed=["ff17=1","aa17=8","ee17=16","carryff18=0","backCarryffU17=0","carryaa18=0","backCarryaaU+117=0","carryee18=1","backCarryeeU+217=1"];
ok("all-nine-growth-inlets",growNeed.every((s,i)=>flat(oneFields[i+1].raw)===s));
const no=P.prop(strip(P.afterArrows(P.project(ba1a,[2]),I.guards).raw)),nf=P.spine(P.afterArrows(no,["ss 16=4"]));
ok("same-Q17-seventeen",flat(nf[0].raw)==="qq17=17"&&body.includes("have hQ17 : qq 17=17 := hNo18.1"));
ok("same-S17-eleven",flat(nf[1].raw)==="ss17=11"&&body.includes("have hS17 : ss 17=11 := hNo18.2.1"));
ok("same-R-reflected18-zero",flat(nf[2].raw)==="backCarryrrU+318=0"&&body.includes("hNo18.2.2.1"));
let ed=P.project(ba1a,[1,1,2]);ed=P.afterArrows(ed,I.guards.slice(0,7));ed=P.afterArrows(ed,["columnSum f U 16=6 ∨ columnSum f U 16=7"]);ed=P.prop(strip(ed.raw));
const nxt=P.afterArrows(P.project(ed,[2,2]),["ff 16=7","ss 16=4"]),fields=P.spine(nxt);
ok("whole-edbd-next-contract",P.compact(nxt.raw)===P.compact(I.paths.edNext));
ok("actual-lower-DUR18-001",["carrydd18=0","carryuu18=0","carryrr18=1"].every((s,i)=>flat(fields[i+3].raw)===s));
ok("actual-reflected-DU18-10",flat(fields[6].raw)==="backCarryddU+318=1"&&flat(fields[7].raw)==="backCarryuuU+318=0");
const corridor=P.prop(strip(P.afterArrows(P.project(old.right,[2]),I.guards).raw)),corr=P.afterArrows(corridor,["ss 16=4"]),oldRows=P.project(corr,[2,2]);
ok("complete-six-parent-rows",ors(oldRows).length===6&&P.compact(oldRows.raw)===P.compact(I.paths.oldSixRows));
ok("literal-Q-ports-reuse",body.includes(I.donor.qPorts)&&I.donor.source.raw.includes(I.donor.qPorts));
ok("literal-guard-transport-reuse",body.includes(I.donor.guardTransport)&&I.donor.source.raw.includes(I.donor.guardTransport));
ok("literal-age-bridge-reuse",body.includes(I.donor.age)&&I.donor.source.raw.includes(I.donor.age));
ok("only-current-guard18",body.includes("have hGuard18 := hGuardAt 18 (by omega)")&&!body.includes("have hGuard19")&&!body.includes("have hGuard17"));
ok("actual-Q-column17-normalization",body.includes("change output qq 17+10*carry qq 18=qq 17+carry qq 17 at he"));
ok("actual-Q-reflected17-normalization",body.includes("qq 17+backCarry qq (U+3) 18 at hb"));
ok("actual-S-column17-normalization",body.includes("change output ss 17+10*carry ss 18=ss 17+carry ss 17 at he"));
ok("Q18-bit-bound",body.includes("carry_bounded qq (U+3) hQA.2.2.1 18 (by omega)"));
ok("S18-bit-bound",body.includes("carry_bounded ss ((U+3)+1) hSA.2.2.1 18 (by omega)"));
ok("S18-first-inlet-is-next-reflected",body.includes("(carry ss i+backCarry ss ((U+3)+1) (i+1))"));
ok("S18-second-inlet-unrestricted",body.includes("(carry vv 18+backCarry vv ((U+3)+1) 19)"));
const allName=I.all_guards.endpoint.split(".").at(-1),gd=P.decl(I.all_guards.source.raw,"theorem "+allName);
ok("all-guards-full7-domain",gd.names.length===7);
ok("all-guards-exact-actual-call",body.includes("t U f (by omega) hf (by omega) hPrefix7 hPal hF17 hF8"));
ok("all-guards-no-selected-frame-caller",!gd.domain.includes("FullProfiledRun"));
const label="SevenFourTwelveObstruction."+I.point.endpoint,at=body.indexOf(label),actual=args(body.slice(at+label.length,body.indexOf("\n  refine ⟨hExcluded",at)));
const expected=["ff","aa","ee","dd","uu","rr","qq","ss","U","18","(carry vv 18+backCarry vv ((U+3)+1) 19)","hAdmF","hAA","hEA","hDA","hUA","hRA","hQA","(by decide)","(by omega)","hFG","hAG","hEG","hDNG","hUNG","hRNG","hQG","rfl","rfl","rfl","rfl","rfl","rfl","rfl","rfl","rfl","rfl","⟨hF17One,hA17,hE17⟩","⟨hFL18,hAL18,hEL18⟩","⟨hFB17,hAB17,hEB17⟩","⟨hDL18,hUL18,hRL18,hQPorts.1⟩","⟨hDB18,hUB18,hRBack18⟩","hQ17","hQPorts.2","hSL18","hGuard18"];
const pd=P.decl(I.point.source.raw,"theorem "+I.point.endpoint);
ok("complete46-application",actual.length===46&&pd.names.length===46&&JSON.stringify(actual)===JSON.stringify(expected),actual);
const application=[];for(let j=0;j<46;j++){const type=pd.groups.find(g=>g.names.includes(pd.names[j])).type;ok("point-argument-"+pd.names[j],actual[j]===expected[j],{argument:actual[j],type});application.push({parameter:pd.names[j],argument:actual[j],type});}
ok("point-current-room-only",P.compact(pd.groups.find(g=>g.names.includes("hi")).type)==="i<N");
ok("point-three-next-maps-supplied",["hEDNext","hDUNext","hURNext"].every(n=>actual[pd.names.indexOf(n)]==="rfl"));
ok("point-free-second-guard-inlet",P.compact(pd.groups.find(g=>g.names.includes("hGuard")).type).endsWith("(N+4)(i+1))z"));
ok("whole-three-point-results",P.compact(pd.result)==="di≠12∧fi≠5∧fi≠14");
ok("whole-point-result-returned",body.includes("refine ⟨hExcluded.1,hExcluded.2.1,hExcluded.2.2,?_⟩"));
const oldSix=ors(oldRows),newFour=ors(rf[3]);
for(let i=0;i<4;i++)ok("same-correlated-row-"+i,P.compact(newFour[i].raw)===P.compact(oldSix[i].raw));
ok("five-arm-removed-by-exact-result",body.includes("exact False.elim (hExcluded.2.1 hFive.1)"));
ok("fourteen-arm-removed-by-exact-result",body.includes("exact False.elim (hExcluded.2.2 hFourteen.1)"));
ok("both-M17-phases-untouched",!I.extra.includes("columnSum m N 17=")&&oneFields[22].raw.includes("=4")&&oneFields[22].raw.includes("=13"));
const cells=[];
for(const value of[17,11])for(let low=0;low<=1;low++)for(let next=0;next<=1;next++)for(let out=0;out<=9;out++)if(out+10*next===value+low)cells.push({value,low,next,out});
ok("new-lower-carry-bridges",cells.length===4&&cells.every(x=>x.next===1),cells);
const qback=[];for(let after=0;after<=1;after++)for(let current=0;current<=1;current++)for(let out=0;out<=9;out++)if(out+10*current===17+after)qback.push({after,current,out});
ok("Q-reflected17-bridge",qback.length===2&&qback.every(x=>x.current===1),qback);
const peer=JSON.parse(I.point.peer.raw);
ok("exact-independent195-scope",peer.checks===195&&peer.findings===19&&peer.public_arities.join(",")==="4,29,46");
ok("selected-peer-source-and-audit",peer.source.git_blob===I.point.source.pin.git_blob&&peer.audit.git_blob===I.point.audit.pin.git_blob);
ok("audit-only-successor-keeps-three-examples",I.point.audit.raw.startsWith(I.point.originalAudit.raw));
ok("selected-supplier-three-audit-queries",(I.point.audit.raw.match(/^#print axioms /gm)||[]).length===3);
const aud=P.decl(O.audit.raw,"example");ok("whole-full24-audit",aud.body.includes("intro "+d.names.join(" "))&&aud.body.includes("exact "+newfq+" "+d.names.join(" ")));
ok("source-only",I.native===0&&I.status==="SOURCE_ONLY_UNCOMPILED");
const findings=[
"The complete original24 parent, SAME witnesses, matchedStop and accepted width27 remain.",
"The added implication uses the same eight branch guards and SAME S16=4.",
"All forty-six arguments of the reviewed D12 obstruction come from retained actual rows or explicit Foundation carry balances.",
"The previous future values F17/A17/E17=1/8/16 and all six growing inlets retain their original correlations.",
"LowerDUR18=001 and reflectedDUR18=100 are exact retained ports; no after bit is inferred from a small current coefficient.",
"Q17=17 derives lowerQ18=1 and reflectedQ17=1 by literal prior Foundation balances.",
"S17=11 derives lowerS18=1 using the actual column equation and output/carry bounds.",
"The unchanged original7 all-guards theorem supplies the SAME current S18 guard.",
"The guard first inlet uses the next reflected carry; its second inlet remains free.",
"The only future guard used by the new point application is at18.",
"Current room18<U and all next E/D/U maps are internal consequences of width27 and the SAME definitions.",
"The whole D18!=12,F18!=5,F18!=14 result is returned.",
"The four remaining correlated rows are literal first-four parent rows, with both F carry phases.",
"Both older M17four/thirteen phases remain untouched through the whole parent.",
"Supplier195/19 and its audit-only successor are bound exactly without replaying supplier mathematics.",
"All new code and complete inputs were genuinely created before execution; current Git GET readback is pending due the documented403.",
"The adapter is source-only; no native, census, graph or original provider work was performed."
];
return{schema:"p196-seven-no-twelve-actual24-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED_GET_PENDING",module:I.module,endpoint:I.endpoint,arity:24,source:pin(O.source.raw),audit:pin(O.audit.raw),check_count:checks.length,findings_count:findings.length,checks,findings,application,localCarryBridges:{lower:cells,reflected:qback},qualifications:{parent:I.parent.authority,point:I.point.authority,allGuards:I.all_guards.authority,width:I.acceptedWidth.authority},newArtifactReadback:"GET_PENDING_KNOWN_GITHUB_403",native:0,supplierProofReplays:0,sourceCorrections:[]};
}
