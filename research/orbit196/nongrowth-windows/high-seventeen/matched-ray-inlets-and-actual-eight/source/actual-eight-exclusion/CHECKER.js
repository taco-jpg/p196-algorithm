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
for(const[k,x]of Object.entries({parent:I.parent.source,parentAudit:I.parent.audit,current:I.current.source,currentAudit:I.current.audit,currentPeer:I.current.peer,aggregate:I.aggregate.source,aggregateAudit:I.aggregate.audit,aggregateReproduction:I.aggregate.reproduction}))vp(k,x);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),b=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),body=d.body,oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
ok("full24-domain-literal",d.names.length===24&&d.domain===b.domain&&JSON.stringify(d.names)===JSON.stringify(b.names));
ok("whole-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===b.header);
ok("whole-audit-inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),oa=P.prop(I.auditOldPal),na=P.prop(I.auditNewPal);
ok("source-whole-parent-grouped",now.kind==="arrow"&&now.right.kind==="and"&&P.compact(now.right.left.raw)===P.compact(old.right.raw));
ok("audit-whole-parent-grouped",na.kind==="arrow"&&na.right.kind==="and"&&P.compact(na.right.left.raw)===P.compact(oa.right.raw));
ok("same-Pal-guard",P.compact(now.left.raw)===P.compact(old.left.raw));
ok("exact-added-implication",P.compact(now.right.right.raw)===P.compact(P.prop(I.extra).raw));
ok("same-eight-guards",I.guards.length===8&&flat(I.guards[7])==="columnSumfU16=7");
const ex=P.afterArrows(P.prop(I.extra),I.guards);
ok("same-nine-aliases",ex.raw.startsWith(I.futureLets)&&I.futureLets.split("\n").filter(x=>x.trim().startsWith("let ")).length===9);
const conclusion=P.afterArrows(P.prop(strip(ex.raw)),["ss 16=4","ff 18=12"]);
ok("both-eight-and-seventeen-excluded",P.compact(conclusion.raw)===P.compact("ff 19≠8 ∧ ff 19≠17"));
ok("no-new-caller-premise",d.domain===b.domain&&!d.names.includes("hGuard")&&!d.names.includes("hi"));
ok("no-private-proof-copy",(O.source.raw.match(/^private theorem /gm)||[]).length===0);
ok("one-public-endpoint",(O.source.raw.match(/^theorem /gm)||[]).length===1);
ok("entire-proof-byte-exact",body===I.proof.trim());
ok("literal-original24-application",body.includes("t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"));
ok("same-canonical-eight-witnesses",body.includes("obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,")&&body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("same-matchedStop",body.includes("obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,")&&body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
ok("whole-old-Pal-result-returned",body.includes("have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩"));
ok("existing-width27-path",flat(P.project(old.right,I.paths.width27).raw)==="27≤N"&&body.includes("have hN27 : 27≤N := hWidthParent.2"));
ok("same-older-to-F-width",flat(d.result).includes("U=N+1"));
const inlet=P.afterArrows(P.project(old.right,I.paths.inlet),I.guards),at=P.afterArrows(P.prop(strip(inlet.raw)),["ss 16=4","ff 18=12","ff 19=8 ∨ ff 19=17"]),components=P.spine(at);
ok("whole-inlet-three-components",components.length===3);
ok("retained-frame19",P.spine(components[0]).length===19&&P.compact(components[0].raw)===P.compact(I.frameResult));
const portFields=P.spine(components[1]);
ok("retained-ports32",portFields.length===32&&I.inletFacts.length===32);
for(let j=0;j<32;j++)ok("retained-inlet-port-"+(j+1),P.compact(portFields[j].raw)===P.compact(I.inletFacts[j][1]),I.inletFacts[j]);
ok("retained-all-guards",P.compact(components[2].raw)===P.compact(I.allGuardResult));
ok("inlet-application-all11-guards",body.includes("hExisting.2 hF17 hF9 hF11One hF12Four hF13Five\n      hF14Two hF15Ten hF16Seven hSFour hF18Twelve hF19Choice"));
ok("inlet-projected-on-SAME-row",body.includes("obtain ⟨hFrame,hPorts,hGuardAt⟩ := hInlet"));
const fStart=body.indexOf("obtain ⟨_hIter"),fEnd=body.indexOf("⟩ := hFrame",fStart),fNames=body.slice(fStart+"obtain ⟨".length,fEnd).replace(/\s/g,"").split(",");
const pStart=body.indexOf("obtain ⟨hFForm"),pEnd=body.indexOf("⟩ := hPorts",pStart),pNames=body.slice(pStart+"obtain ⟨".length,pEnd).replace(/\s/g,"").split(",");
ok("all19-frame-pattern-fields",fNames.length===19);
ok("all32-inlet-pattern-fields",pNames.length===32);
const frameFields=P.spine(components[0]),locals={hAdmF:"Admissible U ff"};
for(let j=0;j<fNames.length;j++){locals[fNames[j]]=frameFields[j].raw;ok("frame-pattern-"+(j+1),fNames[j].length>0,{name:fNames[j],type:frameFields[j].raw});}
for(let j=0;j<pNames.length;j++){locals[pNames[j]]=portFields[j].raw;ok("port-pattern-"+(j+1),pNames[j].replace(/^_/,"")===I.inletFacts[j][0],{name:pNames[j],type:portFields[j].raw});}
const current=P.decl(I.current.source.raw,"theorem "+I.current.endpoint),aggregate=P.decl(I.aggregate.source.raw,"theorem "+I.aggregate.endpoint),applications=[];
const cLab="MatchedEightCurrentPorts."+I.current.endpoint,cStart=body.indexOf(cLab)+cLab.length,cEnd=body.indexOf("\n    obtain",cStart),ca=args(body.slice(cStart,cEnd));
const aLab="MatchedEightFutureObstruction."+I.aggregate.endpoint,aStart=body.indexOf(aLab)+aLab.length,aEnd=body.indexOf("\n  exact ⟨fun",aStart),aa=args(body.slice(aStart,aEnd));
ok("complete-current32-call",current.names.length===32&&ca.length===32&&JSON.stringify(ca)===JSON.stringify(I.currentArgs));
ok("complete-aggregate47-call",aggregate.names.length===47&&aa.length===47&&JSON.stringify(aa)===JSON.stringify(I.aggregateArgs));
for(const [label,sig,actual,expected]of[["current32",current,ca,I.currentArgs],["aggregate47",aggregate,aa,I.aggregateArgs]])for(let j=0;j<sig.names.length;j++){
 const parameter=sig.names[j],type=sig.groups.find(g=>g.names.includes(parameter)).type;
 ok(label+"-argument-"+parameter,actual[j]===expected[j],{argument:actual[j],type});
 applications.push({supplier:label,parameter,argument:actual[j],type});
}
const aliases={ff:"columnSum f U",aa:"nextColumns ff U",ee:"nextColumns aa (U+1)",dd:"nextColumns ee (U+2)",uu:"nextColumns dd (U+3)",rr:"nextColumns uu (U+3)",qq:"nextColumns rr (U+3)",ss:"nextColumns qq (U+3)",vv:"nextColumns ss ((U+3)+1)"};
for(const [name,def]of Object.entries(aliases))ok("same-defined-row-"+name,body.includes("let "+name+" := "+def));
const subst=s=>s.replace(/\b(f|a|e|d|u|r|q|s|N|i|h|z)\b/g,x=>({f:"ff",a:"aa",e:"ee",d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",N:"U",i:"20",h:"(backCarry ff U 19)",z:"(carry vv 20+backCarry vv ((U+3)+1) 21)"}[x])).replace(/\(20-1\)/g,"19").replace(/\(20\+1\)/g,"21");
for(const [sig,actual,label]of[[current,ca,"current32"],[aggregate,aa,"aggregate47"]]){
 for(let j=0;j<sig.names.length;j++){
  const name=sig.names[j],arg=actual[j],type=sig.groups.find(g=>g.names.includes(name)).type;
  if(locals[arg])ok(label+"-typed-local-"+name,flat(subst(type))===flat(locals[arg]),{argument:arg,expected:subst(type),actual:locals[arg]});
  if(arg==="rfl"){
    const eq=subst(type).split("="),left=eq[0].trim(),right=eq[1]?.trim(),match=right?.match(/^(aa|ee|dd|uu|rr|qq|ss) (20|21)$/);
    ok(label+"-actual-map-"+name,!!match&&flat(left)===flat(aliases[match[1]]+" "+match[2]),{expected:subst(type)});
  }
 }
}
for(const [sig,actual,label]of[[current,ca,"current32"],[aggregate,aa,"aggregate47"]]){
 for(let j=0;j<sig.names.length;j++){
  if(!actual[j].startsWith("⟨"))continue;
  const parameter=sig.names[j],type=sig.groups.find(g=>g.names.includes(parameter)).type,fields=P.spine(P.prop(subst(type))),names=actual[j].slice(1,-1).split(",");
  ok(label+"-tuple-"+parameter+"-arity",names.length===fields.length);
  for(let q=0;q<names.length;q++){
   const name=names[q].trim(),expected=fields[q].raw;
   if(name==="rfl"){const eq=expected.split("=");ok(label+"-tuple-"+parameter+"-"+q,eq.length===2&&flat(eq[0])===flat(eq[1]),expected);}
   else ok(label+"-tuple-"+parameter+"-"+q,!!locals[name]&&flat(expected)===flat(locals[name]),{name,expected,actual:locals[name]});
  }
 }
}
ok("room20-and-next21-derived-from-existing-width",27+1>20&&27+1+2>21&&body.includes("hN27 : 27≤N"));
const currentFields=P.spine(P.prop(current.result));
ok("current32-last-result-is-current-R-back",currentFields.length===11&&flat(subst(currentFields[10].raw))==="backCarryrrU+320=1");
ok("complete11-current-projection",body.includes("⟨_hE20,_hD20,_hU20,_hR20,_hEL21,_hEB20,\n      _hDL21,_hUL21,_hDB21,_hUB21,hRBack20⟩ := hCurrent"));
ok("Q19-affine-equation-kept-until-current32",locals.hQ19&&flat(locals.hQ19)==="qq19=16+backCarryrrU+320");
ok("Q19seventeen-derived-by-equality-only",body.includes("have hQSeventeen : qq 19=17 :=\n      hQ19.trans (by rw [hRBack20])")&&16+1===17);
ok("h-is-the-actual-F19-reflected-bit",ca[8]==="(backCarry ff U 19)"&&aa[10]===ca[8]);
ok("no-selected-h-bit-case",!body.includes("rcases hF19Choice")&&!body.includes("backCarry ff U 19=0")&&!body.includes("backCarry ff U 19=1"));
ok("current20-guard-derived-internally",body.includes("have hGuard20 := hGuardAt 20 (by omega)"));
ok("z-is-SAME-V20-next-reflected-inlet",aa[11]==="(carry vv 20+backCarry vv ((U+3)+1) 21)");
ok("exact-guard-reflected-index21",flat(subst(aggregate.groups.find(g=>g.names.includes("hGuard")).type)).replaceAll("U+3+1","U+4")===flat("_root_.Direct196Nongrowth.DoubleLowGuard (ss 20) (carry ss 20+backCarry ss (U+4) 21) (carry vv 20+backCarry vv (U+4) 21)"));
ok("no-S21-guard",!body.includes("hGuardAt 21")&&(body.match(/hGuardAt \d+/g)||[]).length===1);
ok("generic47-is-False",aggregate.result==="False");
ok("both-choice-results-returned",body.endsWith("exact ⟨fun hEight => hNoChoice (Or.inl hEight),\n    fun hSeventeen => hNoChoice (Or.inr hSeventeen)⟩"));
ok("corrected-current-source-bound",I.current.source.pin.git_blob==="292f578b3b64a7a825f45ca85ba78b4a588f4b6e"&&!O.source.raw.includes("a90dc"));
const peer=JSON.parse(I.current.peer.raw);ok("current32-peer597-binding",peer.checks===597&&peer.findings===20&&peer.source.git_blob===I.current.source.pin.git_blob&&peer.audit.git_blob===I.current.audit.pin.git_blob);
const audit=P.decl(O.audit.raw,"example");
ok("literal-full24-audit-applied",audit.body.includes("intro "+d.names.join(" "))&&audit.body.includes("exact "+newfq+" "+d.names.join(" ")));
ok("source-and-audit-one-axiom-query",(O.source.raw.match(/^#print axioms /gm)||[]).length===1&&(O.audit.raw.match(/^#print axioms /gm)||[]).length===1);
ok("visible-supplier-namespaces",I.settings.includes("open P196.Direct196Nongrowth")&&I.imports.includes(I.current.module)&&I.imports.includes(I.aggregate.module));
ok("complete-new-proof-blocks",body.includes(I.setup.trim())&&body.includes(I.currentBlock.trim())&&body.includes(I.aggregateBlock.trim()));
const metadata=JSON.parse(O.metadata.raw),ledger=JSON.parse(O.ledger.raw),inverse=JSON.parse(O.inverse.raw);
ok("metadata-full24",metadata.endpoints[0].arity===24&&metadata.endpoints[0].domain===d.domain);
ok("ledger-all79-arguments",ledger.current32.length+ledger.aggregate47.length===79&&ledger.guardApplied===20&&ledger.noGuard21&&ledger.newCallerPremises.length===0);
ok("whole-inverse-proof-and-types",inverse.proof===I.proof&&inverse.palChange.sourceOld===I.sourceOldPal&&inverse.palChange.auditOld===I.auditOldPal);
ok("source-only-no-replays",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.supplierProofReplay===0&&I.oldCensus===0&&I.newEnumeration===0);
const findings=[
"Entire original24 inlet parent and expanded audit retract exactly; no caller premise changed.",
"SAME canonical eight witnesses, matchedStop and all preceding conditional results remain.",
"The same eight branch guards, S16four and F18twelve are conclusion-side.",
"The new conclusion excludes both F19eight and F19seventeen without choosing their reflected F19 phase.",
"All19 frame facts and all32 inlet ports come from one SAME parent instance.",
"Existing accepted N>=27 and U=N+1 give index20 and following21 room internally.",
"Corrected current32 is bound to292f and independent597; rejected R0 is not selected.",
"Every current32 and aggregate47 argument is explicitly checked:79 arguments in total.",
"All ten aggregate maps are definitional equalities of the same physical future rows, including the three next-column maps.",
"The actual h parameter is reflected F19, not an independent bit or selected numeral.",
"Current32's last conjunct gives Rback20one, which closes the retained Q19 affine equation to seventeen.",
"The all-indices actual guard supplies SAME S20 with its NEXT reflected21 inlet and exact V20 inlet.",
"No S21 guard, arbitrary tail or extra row is introduced.",
"Aggregate47 reuses the corrected current32 and proves False at the same index20.",
"Both desired negations are projections of the single impossible disjunction.",
"Parent and supplier author/peer qualifications remain distinct; no prior supplier proof or enumeration is replayed.",
"The actual24 adapter is SOURCE_ONLY_UNCOMPILED with no native or host action."
];
return{schema:"p196-twelve-no-eight-actual24-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,arity:24,source:pin(O.source.raw),audit:pin(O.audit.raw),check_count:checks.length,findings_count:findings.length,checks,findings,applications,qualifications:{parent:I.parent.authority,current:I.current.authority,aggregate:I.aggregate.authority},native:0,host:0,sourceCorrections:[],oldSupplierReplay:0,newEnumeration:0};
}
