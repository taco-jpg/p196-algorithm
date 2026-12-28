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
for(const[k,x]of Object.entries({parent:I.parent.source,parentAudit:I.parent.audit,inverse:I.inverse.source,inverseAudit:I.inverse.audit,offset:I.offset.source,offsetAudit:I.offset.audit,donor:I.donor.source,foundation:I.foundation}))vp(k,x);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),b=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),body=d.body,oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
ok("full24-literal-domain",d.names.length===24&&d.domain===b.domain&&JSON.stringify(d.names)===JSON.stringify(b.names));
ok("complete-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===b.header);
ok("complete-audit-inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),oa=P.prop(I.auditOldPal),na=P.prop(I.auditNewPal);
ok("whole-parent-conclusion",now.kind==="arrow"&&now.right.kind==="and"&&P.compact(now.right.left.raw)===P.compact(old.right.raw));
ok("whole-audit-parent",na.kind==="arrow"&&na.right.kind==="and"&&P.compact(na.right.left.raw)===P.compact(oa.right.raw));
ok("same-Pal-guard",P.compact(now.left.raw)===P.compact(old.left.raw));
ok("exact-added-implication",P.compact(now.right.right.raw)===P.compact(I.extra));
ok("same-eight-guards",I.guards.length===8&&flat(I.guards[7])==="columnSumfU16=7");
const ex=P.afterArrows(P.prop(I.extra),I.guards);ok("same-future-aliases",ex.raw.startsWith(I.futureLets));
const at=P.prop(strip(ex.raw));ok("same-S16-four",at.kind==="arrow"&&flat(at.left.raw)==="ss16=4");
const fields=P.spine(at.right);ok("four-result-components",fields.length===4);
ok("complete-inverse-result",P.compact(fields[0].raw)===P.compact(I.inverseResult));
ok("complete-offset-result",P.compact(fields[1].raw)===P.compact(I.offsetResult));
ok("both-M18-phases",P.compact(fields[2].raw)===P.compact(P.prop(I.phaseResult).raw)&&ors(fields[2]).length===2);
ok("all-four-correlated-older-rows",P.compact(fields[3].raw)===P.compact(I.olderRows)&&ors(fields[3]).length===4);
ok("one-public-five-private",(O.source.raw.match(/^theorem /gm)||[]).length===1&&(O.source.raw.match(/^private theorem /gm)||[]).length===5);
ok("literal-five-private-helpers",O.source.raw.includes(I.helpers)&&I.donor.source.raw.includes(I.helpers));
ok("literal-4773-canonical-frame",I.canonicalFrame.length===4773&&body.includes(I.canonicalFrame)&&I.donor.source.raw.includes(I.canonicalFrame));
ok("whole-exact-proof",body.trimEnd()===I.proof.trimEnd());
ok("no-holes-or-suppression",!/(\bsorry\b|\badmit\b|^axiom |native_decide|by_contra|set_option linter|warningAsError false)/m.test(O.source.raw+O.audit.raw));
ok("same-witness-tuple",body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("same-matchedStop",body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
ok("same-inner-guards",body.includes("intro hM11 hGroup hF6"));
ok("whole-existing-return",body.includes("refine ⟨hExisting,?_⟩"));
ok("no-new-reflection-room-proof",!body.includes("hNEq")&&!body.includes("have hSym"));
const width=P.project(old.right,I.paths.width),aee=P.project(old.right,I.paths.aee);
ok("accepted-width27-retained",flat(P.project(width,[2]).raw)==="27≤N"&&body.includes("have hN27 : 27≤N := hWidth.2"));
const one=P.prop(strip(P.afterArrows(P.project(aee,[2]),I.guards).raw)),of=P.spine(P.afterArrows(one,["ss 16=4"]));
ok("complete-aee23-ports",of.length===23&&P.compact(P.afterArrows(one,["ss 16=4"]).raw)===P.compact(I.paths.oldSevenResult));
const expectedPorts=["carrycolumnSumkK18=1","carrycolumnSumjJ18=0","carrycolumnSumcC18=1","carrycolumnSumbB18=1","backCarrycolumnSumkKN+118=0","backCarrycolumnSumjJN+118=1","backCarrycolumnSumcCN+118=1","backCarrycolumnSumbBN+118=0"];
for(let i=0;i<8;i++)ok("same-older-port-"+i,flat(of[i+14].raw)===expectedPorts[i]);
ok("both-M17-input-phases",ors(of[22]).length===2&&of[22].raw.includes("=4")&&of[22].raw.includes("=13"));
const no=P.prop(strip(P.afterArrows(P.project(old.right,[2]),I.guards).raw)),nf=P.spine(P.afterArrows(no,["ss 16=4"]));
ok("D12-contract-kept",nf.length===4&&flat(nf[0].raw)==="dd18≠12"&&flat(nf[1].raw)==="ff18≠5"&&flat(nf[2].raw)==="ff18≠14");
ok("exact-current-four-row-inlet",P.compact(nf[3].raw)===P.compact(I.paths.oldFourRows)&&ors(nf[3]).length===4);
ok("four-range-branches-explicit",body.includes("rcases hNoTwelve.2.2.2 with hThree | hTwelve | hFour | hThirteen"));
for(const n of["hMK","hKJ","hJC","hCB","hBF"])ok("SAME-canonical-map-"+n,I.canonicalFrame.includes("have "+n+" : ∀ i, i<N+1"));
ok("MG-boundary-included",I.canonicalFrame.includes("nextColumns (columnSum m N) N i=(columnSum k K) i"));
ok("all-five-actual-step-clocks",["hMGrow","hKNG","hJNG","hCNG","hBNG"].every(n=>I.canonicalFrame.includes("have "+n+" : carry")));
const inv=P.decl(I.inverse.source.raw,"theorem "+I.inverse.endpoint),offset=P.decl(I.offset.source.raw,"theorem "+I.offset.endpoint);
const lab="SevenCorridorOlderInverse."+I.inverse.endpoint,start=body.indexOf(lab)+lab.length,end=body.indexOf("\n  have hNextSeven",start),ia=args(body.slice(start,end));
const ie=["(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","ff","(N+1)","18","hkA","hjA","hcA","hbA","(by omega)","hKNG","hJNG","hCNG","hBNG","(hKJ 18 (by omega))","(hJC 18 (by omega))","(hCB 18 (by omega))","(hBF 18 (by omega))","⟨hKL18,hJL18,hCL18,hBL18⟩","⟨hKB18,hJB18,hCB18,hBB18⟩","hFRange"];
ok("complete-inverse23-application",inv.names.length===23&&JSON.stringify(ia)===JSON.stringify(ie),ia);
const application=[];
for(let j=0;j<23;j++){const type=inv.groups.find(g=>g.names.includes(inv.names[j])).type;ok("inverse23-"+inv.names[j],ia[j]===ie[j],{argument:ia[j],type});application.push({supplier:"inverse23",parameter:inv.names[j],argument:ia[j],type});}
const subst=s=>s.replace(/\b(k|j|c|b|f|N|i)\b/g,x=>({k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"ff",N:"(N+1)",i:"18"}[x])).replaceAll("(18+1)","19");
ok("inverse-complete-result-substitution",P.compact(subst(inv.result.trim()))===P.compact(I.inverseResult));
ok("next-seven-is-SAME-MK",body.includes("exact (hMK 18 (by omega)).trans hInverse.1"));
const olab="GrowingMatchedOffset."+I.offset.endpoint,positions=[];let scan=0;
while((scan=body.indexOf(olab,scan))>=0){positions.push(scan);scan+=olab.length;}
ok("both-offset-applications",offset.names.length===14&&positions.length===2);
for(let h=0;h<2;h++){
 const from=positions[h]+olab.length,stop=h===0?body.indexOf("\n    ·",from):body.indexOf("\n  have hBackBit",from),actual=args(body.slice(from,stop));
 const expected=["(columnSum m N)","N","18","4","3",String(h),"hmA","⟨by decide,by omega⟩","hMGrow","(by omega)","hML18","hMB17","hNextSeven","(by decide)"];
 ok("offset14-all-arguments-"+h,JSON.stringify(actual)===JSON.stringify(expected),actual);
 for(let j=0;j<14;j++){const type=offset.groups.find(g=>g.names.includes(offset.names[j])).type;ok("offset14-"+h+"-"+offset.names[j],actual[j]===expected[j],{argument:actual[j],type});application.push({supplier:"offset14",phase:h,parameter:offset.names[j],argument:actual[j],type});}
}
ok("offset-prev-carry-guard-used",body.includes("obtain ⟨hM17,hML18,hMB17⟩ := hFour")&&body.includes("obtain ⟨hM17,hML18,hMB17⟩ := hThirteen"));
ok("explicit-M18-back-bound",body.includes("backCarry_bounded (columnSum m N) N 18 hmA.2.2.1"));
ok("explicit-C19-next-back-bound",body.includes("backCarry_bounded (columnSum c C) (N+1) 19 hcA.2.2.1"));
ok("explicit-B19-next-back-bound",body.includes("backCarry_bounded (columnSum b B) (N+1) 19 hbA.2.2.1"));
ok("no-K19-upper-bound",!I.extra.includes("columnSum k K 19≤")&&!I.extra.includes("(columnSum k K) 19≤"));
ok("no-M19-coefficient-or-next-back-fixation",!I.extra.includes("columnSum m N 19=")&&!I.extra.includes("backCarry (columnSum m N) N 19="));
const rows=[];
for(const f of[3,12,4,13])for(const j of[15,16])for(const c of[10,12])for(const b of[1,2,5,6])for(let kb=0;kb<=1;kb++)for(let cb=0;cb<=1;cb++)for(let bb=0;bb<=1;bb++)if(j===15+kb&&c+20===2*j&&b+19===2*c+cb&&f===2*b+1+bb)rows.push({f,j,c,b,kb,cb,bb});
ok("four-projected-rows-complete",JSON.stringify(rows)===JSON.stringify(I.rowData),rows);
for(const [index,r]of I.rowData.entries())ok("new-row-"+index,flat(ors(fields[3])[index].raw)===flat(`ff 18=${r.f} ∧ columnSum j J 18=${r.j} ∧ columnSum c C 18=${r.c} ∧ columnSum b B 18=${r.b} ∧ backCarry (columnSum k K) (N+1) 19=${r.kb} ∧ backCarry (columnSum c C) (N+1) 19=${r.cb} ∧ backCarry (columnSum b B) (N+1) 19=${r.bb}`));
const phaseRows=[0,1].map(back=>({m:3+9*back,lowerNext:back,back}));
ok("binary-offset-two-output-phases",phaseRows[0].m===3&&phaseRows[1].m===12,phaseRows);
ok("phase-does-not-identify-incoming-with-current",!body.includes("hML18=hBackBit")&&!I.extra.includes("carry (columnSum m N) 18=backCarry (columnSum m N) N 18"));
const audit=P.decl(O.audit.raw,"example");ok("full24-audit-applied",audit.body.includes("intro "+d.names.join(" "))&&audit.body.includes("exact "+newfq+" "+d.names.join(" ")));
ok("public-axiom-query",(O.source.raw.match(/^#print axioms /gm)||[]).length===1&&(O.audit.raw.match(/^#print axioms /gm)||[]).length===1);
ok("source-only-and-zero-native",I.native===0&&I.status==="SOURCE_ONLY_UNCOMPILED_GET_PENDING");
const findings=[
"Whole original24 D12 parent, SAME canonical witnesses and matchedStop remain.",
"The existing eight branch guards and SAME S16four are unchanged.",
"Accepted width27 supplies all current18 and following19 room internally.",
"The complete23-argument older inverse uses the retained lower1011/reflected0110 frame.",
"All four NG maps and the growing M-to-K map come from literal canonical transport.",
"Five private helpers and the4773-character canonical frame are reused literally from the reviewed donor.",
"K18seven is joined to the SAME growing map, not to an independently chosen row.",
"Both M17four/thirteen input phases call the existing matched-offset theorem with the corresponding incoming bit.",
"The output M18three/twelve remains correlated with lowerM19 and reflectedM18.",
"No incoming/current carry equality or fixed reflectedM19 is inferred.",
"The complete thirteen inverse facts are retained, including all outgoing lower and reflected correlations.",
"The four F18 values project to exactly four J/C/B18 and reflected19 rows.",
"Bounds for both NEXT C19 and B19 reflected bits are explicit before the projection arithmetic.",
"No blanket K19 upper bound or M19 coefficient is asserted.",
"All supplier bodies remain reused with their stated author/peer qualifications; no old proof or census is replayed.",
"All code and complete inputs were create-confirmed before execution; current GET readback remains pending known403.",
"The actual24 adapter is source-only and uncompiled."
];
return{schema:"p196-seven-older-corridor-actual24-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED_GET_PENDING",module:I.module,endpoint:I.endpoint,arity:24,source:pin(O.source.raw),audit:pin(O.audit.raw),check_count:checks.length,findings_count:findings.length,checks,findings,application,newProjection:{rows,phaseRows},qualifications:{parent:I.parent.authority,inverse:I.inverse.authority,offset:I.offset.authority,canonicalDonor:I.donor.authority},native:0,supplierProofReplays:0,sourceCorrections:[]};
}
