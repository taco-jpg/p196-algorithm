function verify(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,project,compact,topAt,outer};")();
 const checks=[],certificates=[];const check=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,pass:true});};
 const nf=P.compact,wn=s=>nf(s).replace(/\(\(U\+3\)\+1\)/g,"(U+4)");
 const pin=s=>{const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 const artifacts={...O,parentSource:I.parent.source,parentAudit:I.parent.audit,supplier36:I.supplier.source,audit36:I.supplier.audit,joined35:I.joined35.source,audit35:I.joined35.audit,foundation:I.foundation,double:I.double};
 for(const[name,v]of Object.entries(artifacts)){const p=pin(v.raw);for(const k of["git_blob","bytes","sha256"])check(name+" exact "+k,p[k]===v.pin[k]);}
 check("whole future reference-only provenance",I.wholeFuture.source.git_blob==="4d8e505e532d71874406e028fd27a6bc6d164374"&&I.wholeFuture.audit.git_blob==="0ad4b0d91e0b69c0d5dce905f315b867a0dc1216");
 const old=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),d=P.decl(O.source.raw,"theorem "+I.endpoint),audit=P.decl(O.audit.raw,"example");
 const g=P.decl(I.supplier.source.raw,"theorem "+I.supplier.endpoint),joined=P.decl(I.joined35.source.raw,"theorem "+I.joined35.endpoint);
 check("original24 domain literal",d.domain===old.domain&&d.names.length===24);check("public36 arity",g.names.length===36);check("parent35 arity",joined.names.length===35);
 for(const group of joined.groups)for(const n of group.names){const gg=g.groups.find(x=>x.names.includes(n));check("full36 retains input "+n,!!gg&&nf(gg.type)===nf(group.type));}
 check("full36 whole35 conclusion",nf(P.prop(g.result).left.raw)===nf(P.prop(joined.result).raw));
 const sub=s=>s.replace(/\b(d|u|r|q|s|v|w|N|i)\b/g,x=>({d:"dd",u:"uu",r:"rr",q:"qq",s:"ss",v:"vv",w:"futureW",N:"(U+3)",i:"22"}[x])).replace(/\(22-1\)/g,"21").replace(/\(22\+1\)/g,"23");
 check("complete36 instantiated result",I.result===sub(g.result));
 check("whole source header inverse",d.header.replace(I.sourceNewPal,I.sourceOldPal).replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint)===old.header);
 const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
 check("whole audit inverse",O.audit.raw.replace(I.auditNewPal,I.auditOldPal).split(newfq).join(oldfq).replace("import "+I.module+"\n","import "+I.parent.module+"\n")===I.parent.audit.raw);
 check("complete proof exact",d.body===I.proof.trim());
 const split=s=>{s=P.outer(s);const p=P.topAt(s,"∧");if(p<0)throw Error("expected conjunction");return[P.outer(s.slice(0,p)),P.outer(s.slice(p+1))];};
 check("whole conditional clock right literal",split(d.result)[1]===split(old.result)[1]);
 const parentPal=P.outer(I.sourceOldPal.slice(P.topAt(I.sourceOldPal,"→")+1));
 check("whole original Pal conclusion literal",split(P.outer(I.sourceNewPal.slice(P.topAt(I.sourceNewPal,"→")+1)))[0]===parentPal);
 check("whole parent proof retained",d.body.includes("refine ⟨hWholeExisting,?_⟩"));
 check("retained range context exact base",I.projectionBase.join(",")==="1,1"&&d.body.includes("have hExisting := hWholeExisting.1.1"));
 let context=parentPal;for(const p of I.projectionBase)context=split(context)[p-1];
 for(const[k,path]of Object.entries(I.paths)){let x=context;for(const p of path)x=split(x)[p-1];check("inherited exact projection "+k,x===I.picked[k].raw);}
 function result(raw,count){let s=raw.slice(raw.indexOf("ss 16=4"));if(!s.startsWith("ss 16=4"))throw Error("missing guard prefix");const guards=["ss 16=4","ff 18=4","dd 19=3","dd 20=17"];for(let n=0;n<count;n++){const p=P.topAt(s,"→");if(p<0)throw Error("guard delimiter");check("retained local guard "+guards[n],nf(s.slice(0,p))===nf(guards[n]));s=s.slice(p+1).trim();}return P.prop(s);}
 const range=result(I.picked.range.raw,4),one=result(I.picked.one.raw,4),whole=result(I.picked.wholeFuture.raw,2),ret=result(I.picked.nongrowingReturn.raw,4),inlet=result(I.picked.inlet.raw,2);
 check("width27 exact",nf(I.picked.width27.raw)==="27≤N");
 check("range incoming lower110",nf(range.left.raw)===nf("carry dd 22=1 ∧ carry uu 22=1 ∧ carry rr 22=0"));
 check("range incoming reflected010",nf(range.right.left.raw)===nf("backCarry dd (U+3) 22=0 ∧ backCarry uu (U+3) 22=1 ∧ backCarry rr (U+3) 22=0"));
 const os=P.spine(one),oneRow=P.project(one,[2,2,2,2,2,2]),fields=P.spine(oneRow);
 check("one-row twelve exact fields",fields.length===12);
 const oneExpected=["qq 20=9","qq 21=1","carry qq 22=0","backCarry qq (U+3) 20=0","backCarry qq (U+3) 21=0","ss 20=4","ss 21=11","carry ss 21=0","carry ss 22=1","backCarry ss ((U+3)+1) 20=0","backCarry ss ((U+3)+1) 21=1"];
 oneExpected.forEach((s,k)=>check("one-row field"+k,wn(fields[k].raw)===wn(s)));
 check("V lower22 exact",nf(P.project(ret,[2,2,1]).raw)==="carryvv22=0");
 const ws=P.spine(whole);check("whole future six fields",ws.length===6);
 check("whole future admissibility",wn(ws[0].raw)===wn("Admissible ((U+3)+1) futureW"));
 check("whole future in-range back zero",wn(ws[3].raw)===wn("∀ i, i≤(U+3)+1 → backCarry futureW ((U+3)+1) i=0"));
 const fs=P.spine(inlet.left);check("same frame nineteen fields",fs.length===19);
 const frameEntries=[
 [4,"carry dd (U+3)=0"],[5,"carry uu (U+3)=0"],[6,"carry rr (U+3)=0"],[7,"carry qq (U+3)=1"],
 [10,"Admissible (U+3) dd"],[11,"Admissible (U+3) uu"],[12,"Admissible (U+3) rr"],[13,"Admissible (U+3) qq"],
 [14,"Admissible ((U+3)+1) ss"],[15,"Admissible ((U+3)+1) vv"],[16,"carry ss ((U+3)+1)=0"],[17,"carry vv ((U+3)+1)=0"]
 ];for(const[k,s]of frameEntries)check("exact frame field"+k,wn(fs[k].raw)===wn(s));
 const guard=P.project(inlet,[2,2,2,2,2]);
 check("same all-index guard",wn(guard.raw)===wn("∀ i, i<(U+3)+1 → _root_.Direct196Nongrowth.DoubleLowGuard (ss i) (carry ss i+backCarry ss ((U+3)+1) (i+1)) (carry vv i+backCarry vv ((U+3)+1) (i+1))"));
 const doubleDef=I.double.raw.slice(I.double.raw.indexOf("def DoubleLowGuard"),I.double.raw.indexOf("\n\n",I.double.raw.indexOf("def DoubleLowGuard")));
 check("literal DoubleLowGuard definition",nf(doubleDef)===nf("def DoubleLowGuard (a s t : Nat) : Prop := a % 5 = 0 ∨ (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨ (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨ (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))"));
 function args(body,needle,n){const at=body.indexOf(needle);if(at<0)throw Error("missing call "+needle);let p=at+needle.length,out=[];const pairs={")":"(","]":"[","}":"{","⟩":"⟨"};for(let k=0;k<n;k++){while(/\s/.test(body[p]||"")&&p<body.length)p++;let e=p;if("([{⟨".includes(body[p])){const stack=[];for(;e<body.length;e++){const c=body[e];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==pairs[c])throw Error("call delimiter");if(!stack.length){e++;break;}}}}else while(e<body.length&&!/\s/.test(body[e]))e++;out.push(body.slice(p,e));p=e;}return out;}
 let primary=0;I.calls.forEach((c,ix)=>{const a=args(d.body,c.endpoint,c.arity);a.forEach((x,k)=>{check("primary"+ix+" operand"+k,nf(P.outer(x))===nf(P.outer(c.arguments[k])));primary++;});});check("all60 primary operands",primary===60);
 let inherited=0;I.inheritedCalls.forEach((c,ix)=>{const needle="have "+c.term+" := hExisting"+c.path.map(p=>"."+p).join("");const a=args(d.body,needle,c.arguments.length);a.forEach((x,k)=>{check("inherited"+ix+" operand"+k,nf(x)===nf(c.arguments[k]));inherited++;});});check("all56 inherited operands",inherited===56);
 const indexed=[["hGuards",["22","(by omega)"]],["hWhole.2.2.2.1",["22","(by omega)"]]];
 let boundArgs=0;for(const[name,exp]of indexed){const a=args(d.body,name==="hGuards"?"(hGuards ":name+" ",2);a.forEach((x,k)=>{check("bound application "+name+" "+k,nf(P.outer(x))===nf(P.outer(exp[k])));boundArgs++;});}check("four bound/guard operands",boundArgs===4);
 check("same whole QS callback",nf(d.body).includes(nf("have hWholeQS : ∀ i, i<U+3 → nextColumns qq (U+3) i=ss i := fun _ _ => rfl")));
 check("Q previous comes from one-row",d.body.includes("_hQ20,hQOne,hQL22,_hQB20,hQB21"));
 check("terminal W back remains inherited",d.body.includes("hWhole.2.2.2.1 22 (by omega)"));
 check("no future reflected bits fixed as callers",!d.domain.includes("hWholeQS")&&!d.domain.includes("hGuard"));
 check("fresh futureW definition",nf(d.body).includes(nf("let futureW := nextColumns vv ((U+3)+1)")));
 check("exact current low/back bindings",d.body.includes(":= hRange.1")&&d.body.includes(":= hRange.2.1"));
 check("only inherited guard22 applied",nf(d.body).includes(nf("(hGuards 22 (by omega)) hWholeQS"))&&!/hGuards\s+23\b/.test(d.body));
 const conditional=P.prop(g.result).right;check("S11 result is conclusion-side implication",conditional.kind==="arrow"&&nf(conditional.left.raw)==="si=11");
 const cf=P.spine(conditional.right);check("S11 ten following fields",cf.length===10);
 ["q i=9","carry q (i+1)=0","backCarry q N i=1","backCarry q N (i+1)=1","i+1<N","backCarry s (N+1) (i+1)=0","v i=3","w i=6+backCarry v (N+1) (i+1)","6≤w i","w i≤7"].forEach((s,k)=>check("conditional field"+k,nf(cf[k].raw)===nf(s)));
 const cert=(name,a,b,assumptions=[])=>{check(name,JSON.stringify(a)===JSON.stringify(b));certificates.push({name,left:a,right:b,assumptions,domain:"unbounded Nat",pass:true});};
 cert("same S/V width",[1,3+1],[1,4],[]);cert("previous index",[22-1],[21],[]);cert("following index",[22+1],[23],[]);
 cert("physical room at22",[27+1+3-22-1],[8],["27≤N","U=N+1"]);
 cert("S22 guard room",[27+1+4-22-1],[9],["27≤N","U=N+1"]);
 cert("W22 back bound inclusive",[27+1+4-22],[10],["27≤N","U=N+1"]);
 for(const im of I.imports)check("exact import "+im,O.source.raw.includes("import "+im+"\n"));
 check("no proof escape",!/(^|\n)\s*(axiom\s|sorry\b|admit\b|unsafe\b)/.test(O.source.raw));
 check("full24 audit application",nf(audit.body)===nf("by intro "+d.names.join(" ")+" exact "+newfq+" "+d.names.join(" ")));
 check("source axiom query",O.source.raw.includes("#print axioms "+I.endpoint));check("audit axiom query",O.audit.raw.includes("#print axioms "+newfq));
 const md=JSON.parse(O.metadata.raw),ld=JSON.parse(O.ledger.raw),inv=JSON.parse(O.inverse.raw);
 check("metadata full24/whole clock",md.arity===24&&md.wholeParent&&md.wholeClock);
 check("ledger same8/stop",ld.sameWitnesses.join(",")==="j,k,m,w,J,K,N,Q,matchedStop");
 check("ledger current guard only",ld.guardApplication===22&&ld.newGuardIndices.length===0&&ld.newCallerPremises.length===0);
 check("inverse original24 domain",inv.sourceDomain===old.domain);
 return{schema:"direct196-selected-clock-free-future-range-author-report-v1",status:"PASS_SOURCE_COMPOSITION_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks:checks.length,certificateCount:certificates.length,primaryArguments:primary,inheritedArguments:inherited,boundGuardArguments:boundArgs,results:checks,certificates,qualification:{parent:I.parent.authority,supplier36:I.supplier.authority,joined35:I.joined35.authority,native:0},sourceCorrections:0,auditCorrections:0,newCallerPremises:0,newGuardIndices:[],native:0,oldSuiteReplay:0,newEnumeration:0};
}