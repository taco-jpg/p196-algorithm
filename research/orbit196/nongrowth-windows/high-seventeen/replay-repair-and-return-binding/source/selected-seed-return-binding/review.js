function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,project,compact,outer};")();
 const checks=[],typedBindings=[];function check(name,ok){if(!ok)throw Error(name);checks.push({name,pass:true});}const nf=s=>P.compact(P.outer(s));
 function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
 for(const [name,v]of Object.entries({...O,specification:I.specification,clockSource:I.clock.source,clockAudit:I.clock.audit})){const p=pin(v.raw);for(const k of["git_blob","bytes","sha256"])check(name+" exact "+k,p[k]===v.pin[k]);}
 for(const x of I.globalSources){const p=pin(x.raw);for(const k of["git_blob","bytes","sha256"])check(x.path+" exact "+k,p[k]===x.pin[k]);}
 const d=P.decl(O.source.raw,"theorem "+I.endpoint),g=P.decl(I.clock.source.raw,"theorem "+I.clock.endpoint);
 check("full10 named domain",d.names.join(",")===I.arguments.join(",")&&d.names.length===10);
 check("full17 supplier",g.names.length===17);
 check("exact source header",d.header===I.header);
 check("exact source proof",d.body===I.proof.trim());
 const inv=JSON.parse(O.inverse.raw);
 check("original295 complete literal inverse",O.source.raw.startsWith(inv.prefix)&&O.source.raw.endsWith(inv.tail)&&O.source.raw.slice(inv.prefix.length,-inv.tail.length)===I.specification.raw);
 check("clock import exact",inv.prefix==="import "+I.clock.module+"\n\n");
 check("no theorem in original specification",!/(^|\n)(theorem|lemma|axiom)\s/.test(I.specification.raw));
 check("no same obligation in held clock source",!I.clock.source.raw.includes("ReturnBindingObligation")&&!I.clock.source.raw.includes("selected_seed_return_binding"));
 check("no proof escape",!/(^|\n)\s*(axiom\s|sorry\b|admit\b|unsafe\b)/.test(O.source.raw));
 function block(raw,marker){const at=raw.indexOf(marker);if(at<0)throw Error("missing declaration "+marker);const end=raw.indexOf("\n\n",at);return raw.slice(at,end<0?undefined:end);}
 function defBody(name){const b=block(I.specification.raw,"def "+name);const at=b.indexOf(":=");if(at<0)throw Error("definition body "+name);return b.slice(at+2).trim();}
 const common=P.prop(defBody("CommonFrame")),k3=P.prop(defBody("K3NotNine")),entry=P.prop(defBody("FutureGuardEntry"));
 check("common frame four fields",P.spine(common).length===4);
 check("K3 seven fields",P.spine(k3).length===7);
 check("entry six fields",P.spine(entry).length===6);
 function bound(name,actual,expected){check(name,nf(actual)===nf(expected));typedBindings.push({name,actual,expected,pass:true});}
 bound("hCommon.1",P.project(common,[1]).raw,"110≤T");
 bound("hCommon.2.1",P.project(common,[2,1]).raw,"Canonical (orbit 196 T) D ell");
 bound("hK3.2.2.1",P.project(k3,[2,2,1]).raw,"Canonical (orbit 196 (T-3)) G W");
 bound("global profile field",P.project(k3,[2,2,2,2,2,1]).raw,"OneNineClockProfiledRun T ell 3 W D E G");
 const chains=[
  ["OneNineClockProfiledRun","previous","OneNineEntryProfiledRun t L k W d e g"],
  ["OneNineEntryProfiledRun","original","StrongEntryProfiledRun t L k W d e g"],
  ["StrongEntryProfiledRun","entry","EntryFrontier.EntryProfiledRun t L k W d e g"],
  ["EntryProfiledRun","full","FullProfiledRun t L k d e"],
  ["FullProfiledRun","profiled","ProfiledRun t L k d e"],
  ["ProfiledRun","run","NongrowthRun t L k d e"],
  ["NongrowthRun","start","Canonical (orbit 196 (t-k+1)) e L"]
 ];
 for(const [name,field,type]of chains){
  const candidates=I.globalSources.filter(x=>x.raw.includes("structure "+name+" ")||x.raw.includes("structure "+name+"\n"));
  check("unique structure "+name,candidates.length===1);
  const b=block(candidates[0].raw,"structure "+name);
  check("exact structure field "+name+"."+field,nf(b).includes(nf(field+" : "+type)));
  typedBindings.push({name:name+"."+field,type,source:candidates[0].pin,pass:true});
 }
 const canonicalE=chains.at(-1)[2].replace(/\b(t|k|e|L)\b/g,x=>({t:"T",k:"3",e:"E",L:"ell"}[x]));
 bound("profile clock at T-3+1",canonicalE,"Canonical (orbit 196 (T-3+1)) E ell");
 check("explicit whole canonical-E projection",nf(d.body).includes(nf("have hE : "+canonicalE+" := hK3.2.2.2.2.2.1.previous.original.entry.full.profiled.run.start")));
 const original=block(I.specification.raw,"structure Original24Inputs");
 check("canonical F field retained",nf(original).includes(nf("hf : Canonical (orbit 196 (tau - 3)) f U")));
 check("explicit selected tau F clock",nf(d.body).includes(nf("have hF : Canonical (orbit 196 ((T-6)-3)) q.f q.U := q.hf")));
 const inst=s=>s.replace(/\b(U|globalWidth|f|g|e|d)\b/g,x=>({U:"q.U",globalWidth:"W",f:"q.f",g:"G",e:"E",d:"D"}[x]));
 const given={
 hT:P.project(common,[1]).raw,
 hf:"Canonical (orbit 196 ((T-6)-3)) q.f q.U",
 hg:P.project(k3,[2,2,1]).raw,
 he:canonicalE,
 hd:P.project(common,[2,1]).raw,
 hRoom:P.project(entry,[2,1]).raw,
 hPrefix:P.project(entry,[2,2,1]).raw,
 hF7:P.project(entry,[2,2,2,2,1]).raw,
 hF8:P.project(entry,[2,2,2,2,2]).raw
 };
 for(const [name,type]of Object.entries(given)){const expected=inst(g.groups.find(x=>x.names.includes(name)).type);bound("full17 inlet "+name,type,expected);}
 function args(body,needle,n){const at=body.indexOf(needle);if(at<0)throw Error("call "+needle);let p=at+needle.length,out=[];const pairs={")":"(","]":"[","}":"{","⟩":"⟨"};for(let k=0;k<n;k++){while(/\s/.test(body[p]||"")&&p<body.length)p++;let e=p;if("([{⟨".includes(body[p])){const st=[];for(;e<body.length;e++){const c=body[e];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(st.pop()!==pairs[c])throw Error("arg delimiter");if(!st.length){e++;break;}}}}else while(e<body.length&&!/\s/.test(body[e]))e++;out.push(body.slice(p,e));p=e;}return out;}
 const applied=args(d.body,"_root_."+I.clock.module+"."+I.clock.endpoint,17);
 applied.forEach((a,k)=>check("supplier operand "+(k+1),nf(a)===nf(I.supplierArguments[k])));
 const outputs=P.spine(P.prop(inst(g.result))),returnBody=defBody("SameReturnMap").replace(/\btau\b/g,"(T-6)"),targets=P.spine(P.prop(returnBody));
 check("eleven supplier outputs",outputs.length===11);check("nine target fields",targets.length===9);
 I.resultProjection.forEach((p,k)=>bound("return field "+(k+1),outputs[p-1].raw,targets[k].raw));
 check("explicit tau synchronization",nf(d.body).includes(nf("have hSynchronized : T=(T-6)+6 := hClock")));
 check("eleven outputs destructured",nf(d.body).includes(nf("obtain ⟨_hTauBound,hClock,_hPalClock,hWidthG,hWidthE,hIter6,hIter7,hIter9,hMap6,hMap7,hMap9⟩ := hSame")));
 check("nine outputs returned",nf(d.body).includes(nf("exact ⟨hSynchronized,hWidthG,hWidthE,hIter6,hIter7,hIter9,hMap6,hMap7,hMap9⟩")));
 const expectedObligation="∀ (T ell W : Nat) (D E G : Digits) (q : Original24Inputs (T-6)), CommonFrame T ell D → K3NotNine T ell W D E G → FutureGuardEntry q → SameReturnMap T ell W (T-6) D E G q";
 bound("exact audit295 obligation",defBody("ReturnBindingObligation"),expectedObligation);
 const expectedDomain="(T ell W : Nat) (D E G : Digits) (q : Original24Inputs (T-6)) (hCommon : CommonFrame T ell D) (hK3 : K3NotNine T ell W D E G) (hEntry : FutureGuardEntry q)";
 bound("domain exactly obligation binders",d.domain,expectedDomain);
 bound("result exactly obligation target",d.result,"SameReturnMap T ell W (T-6) D E G q");
 check("only explicit selected seed",d.groups.find(x=>x.names.includes("q")).type.includes("Original24Inputs (T-6)"));
 check("no universal-seed invocation",!d.body.includes("UniversalSeedSupplierObligation")&&!d.body.includes("SeedSelected"));
 check("no new total-function equality",!d.body.includes("funext")&&!d.body.includes("value_injective"));
 check("no new clock arithmetic proof",!/\b(?:omega|simp|simpa|induction|native_decide|decide)\b/.test(d.body));
 const sep=O.audit.raw.indexOf("\n\nexample : ReturnBindingObligation");check("two explicit audit applications",sep>0);
 const a=P.decl(O.audit.raw.slice(0,sep),"example"),b=P.decl(O.audit.raw.slice(sep+2),"example");
 bound("full10 audit domain",a.domain,d.domain);bound("full10 audit result",a.result,d.result);
 bound("obligation audit target",b.result,"ReturnBindingObligation");
 const fq=I.module+"."+I.endpoint;
 for(const [key,decl]of[["explicit",a],["obligation",b]])args(decl.body,fq,10).forEach((arg,k)=>check(key+" audit operand "+(k+1),nf(arg)===nf(I.arguments[k])));
 check("obligation audit introduces ten arguments",nf(b.body).includes(nf("intro "+I.arguments.join(" "))));
 check("source axiom query",O.source.raw.includes("#print axioms "+I.endpoint));
 check("audit axiom query",O.audit.raw.includes("#print axioms "+fq));
 const md=JSON.parse(O.metadata.raw),ld=JSON.parse(O.ledger.raw);
 check("metadata exact conditional full10",md.arity===10&&md.conditionalOnly===true&&md.native===0);
 check("ledger exact projection",ld.resultProjection.join(",")===I.resultProjection.join(","));
 check("actual34/36 left immutable",inv.actual34And36Unchanged===true&&I.review.actualSourceEdits===0&&I.review.actualAuditEdits===0);
 return{schema:"selected-seed-return-binding-author-report-v1",status:"PASS_SOURCE_COMPOSITION_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks:checks.length,typedBindings:typedBindings.length,supplierAppliedArguments:17,auditAppliedArguments:20,results:checks,bindings:typedBindings,clockPeerReused:I.clock.peerReproduction.pin,clockSourceUnchanged:true,sourceCorrections:0,auditCorrections:0,sourceBuilds:1,authorComparisons:1,oldSuiteReplay:0,newEnumeration:0,native:0,qualification:I.qualification};
}
