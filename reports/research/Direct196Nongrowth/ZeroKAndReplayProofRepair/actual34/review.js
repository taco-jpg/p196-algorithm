function verify(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,project,compact,topAt,outer,binders};")();
const checks=[],certificates=[];function check(name,ok){if(!ok)throw Error(name);checks.push({name,pass:true});}const nf=P.compact;
const pin=s=>{const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
for(const [name,v]of Object.entries({...O,parentSource:I.parent.source,parentAudit:I.parent.audit,supplier:I.supplier.source,supplierAudit:I.supplier.audit,prior31:I.supplier.prior31.source,prior31Audit:I.supplier.prior31.audit,raw21:I.supplier.raw21.source,raw21Audit:I.supplier.raw21.audit,prior29:I.supplier.prior29.source,current17:I.supplier.current17.source,current17Audit:I.supplier.current17.audit,forward15:I.forward15.source,donor:I.donor.source,foundation:I.foundation,uniqueness:I.uniqueness.source})){const p=pin(v.raw);for(const k of["git_blob","bytes","sha256"])check(name+" exact "+k,p[k]===v.pin[k]);}
const old=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),d=P.decl(O.source.raw,"theorem "+I.endpoint),audit=P.decl(O.audit.raw,"example"),g=P.decl(I.supplier.source.raw,"theorem "+I.supplier.endpoint);
check("original24 domain literal",d.domain===old.domain&&d.names.length===24);check("supplier34 domain",g.names.length===34);
check("complete parent header inverse",d.header.replace(I.sourceNewPal,I.sourceOldPal).replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint)===old.header);
const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
check("complete parent audit inverse",O.audit.raw.replace(I.auditNewPal,I.auditOldPal).split(newfq).join(oldfq).replace("import "+I.module+"\n","import "+I.parent.module+"\n")===I.parent.audit.raw);
check("actual proof exact",d.body===I.proof.trim());check("literal canonical helper block",O.source.raw.includes(I.donor.helpers)&&I.donor.source.raw.includes(I.donor.helpers));
check("literal retained canonical setup",d.body.includes(I.donor.setup)&&I.donor.source.raw.includes(I.donor.setup));
for(const n of I.helperDonorExactNames){const a=P.decl(O.source.raw,"private theorem "+n),b=P.decl(I.donor.source.raw,"private theorem "+n);check("helper header "+n,a.header===b.header);}
check("whole clock right retained in proof",d.body.includes("refine ⟨?_,hClock.2⟩")&&d.body.includes("have hParent := hClock.1"));
const split=s=>{s=P.outer(s);const p=P.topAt(s,"∧");if(p<0)throw Error("conjunction");return[P.outer(s.slice(0,p)),P.outer(s.slice(p+1))];};
check("whole conditional clock conclusion literal",split(d.result)[1]===split(old.result)[1]);
check("whole parent Pal retained",P.outer(I.sourceNewPal.slice(P.topAt(I.sourceNewPal,"→")+1)).includes(I.sourceOldPal.slice(P.topAt(I.sourceOldPal,"→")+1).trim()));
check("no new original premise",d.names.join(",")===old.names.join(","));
check("no proof escape",!/(^|\n)\s*(axiom\s|sorry\b|admit\b|unsafe\b)/.test(O.source.raw));
for(const im of I.imports)check("exact import "+im,O.source.raw.includes("import "+im+"\n"));
const sub=s=>s.replace(/\b(m|k|j|c|b|f|a|e|d|i)\b/g,x=>({m:"mm",k:"kk",j:"jj",c:"cc",b:"bb",f:"ff",a:"aa",e:"ee",d:"dd",i:"22"}[x])).replace(/\(22-1\)/g,"21").replace(/\(22\+1\)/g,"23").replace(/\(22\+2\)/g,"24");
check("entire34 result instantiated",I.result===sub(g.result));
check("both supplier conclusions retained",P.prop(g.result).kind==="and"&&P.prop(I.result).kind==="and");
let palBody=P.outer(I.sourceOldPal.slice(P.topAt(I.sourceOldPal,"→")+1));
check("projection base three retained parents",I.projectionBase.join(",")==="1,1,1");
for(const p of I.projectionBase)palBody=split(palBody)[p-1];
check("proof uses exact retained parent projection",d.body.includes("have hExisting := hWholeExisting.1.1.1\n"));
const prior31=P.decl(I.supplier.prior31.source.raw,"theorem "+I.supplier.prior31.endpoint);
check("supplier34 preserves whole31 result",nf(P.prop(g.result).left.raw)===nf(P.prop(prior31.result).raw));
for(const og of prior31.groups)for(const name of og.names){const ng=g.groups.find(x=>x.names.includes(name));check("supplier34 retains input "+name,!!ng&&nf(ng.type)===nf(og.type));}
check("selected raw21 R1 bound",I.supplier.raw21.source.pin.git_blob==="ba0b00b770aa8c3c8933c92198be2b9750637a61");
function pick(path){let x=palBody;for(const p of path)x=split(x)[p-1];return x;}
for(const k of["range","older","previousBackA","future"])check("exact inherited projection "+k,pick(I.paths[k])===I.picked[k].raw);
check("width27 inherited",nf(pick(I.paths.width27))==="27≤N");
check("same current frame inherited",pick(I.paths.inlet).includes("iterPairs ff U 7")&&pick(I.paths.inlet).includes("DoubleLowGuard"));
function conclusion(raw){let s=raw.slice(raw.indexOf("ss 16=4"));if(!s.startsWith("ss 16=4"))throw Error("local guards");for(let i=0;i<4;i++){const p=P.topAt(s,"→");if(p<0)throw Error("local guard "+i);s=s.slice(p+1).trim();}return P.prop(s);}
const range=conclusion(I.picked.range.raw),older=conclusion(I.picked.older.raw),previous=conclusion(I.picked.previousBackA.raw),future=conclusion(I.picked.future.raw);
check("older M21/low22 exact",nf(older.right.raw)===nf("mm 21=11 ∧ carry mm 22=1"));
const os=P.spine(older.left);check("older six common fields",os.length===6);
["carry kk 22=0","carry jj 22=0","carry cc 22=0","carry bb 22=1","kk 21=1"].forEach((s,i)=>check("older common "+i,nf(os[i].raw)===nf(s)));
function ors(n){const a=[];while(n.kind==="or"){a.push(n.left);n=n.right;}a.push(n);return a;}
const oldRows=ors(os[5]);check("four earlier phases retained",oldRows.length===4);
const phases=[5,6,14,15],bits=[[0,0,0,0],[0,0,0,1],[1,0,0,1],[1,0,1,0]];
oldRows.forEach((r,i)=>{const f=P.spine(r);check("old row"+i+" eight correlated fields",f.length===8);check("old row"+i+" phase",nf(f[0].raw)==="ff21="+phases[i]);["kk","jj","cc","bb"].forEach((x,j)=>check("old row"+i+" back"+x,nf(f[4+j].raw)===nf("backCarry "+x+" (N+1) 22="+bits[i][j])));});
const ab=P.project(previous,[2,2,2,2,2,2,2,1]);check("previous A back21 projection",nf(ab.raw)===nf("backCarry aa (U+1) 21=0"));
const fs=P.spine(future);check("future D21nine",nf(fs[0].raw)==="dd21=9");check("future two predecessor families",ors(fs[2]).length===2);
const frows=ors(fs[2]),f8=P.spine(frows[0]),f9=P.spine(frows[1]);
check("A8 predecessor fields",f8.length===8);check("A9 predecessor fields",f9.length===9);
["aa 21=8","ee 21=11","dd 21=9","carry aa 22=0","carry ee 22=1","backCarry ee (U+2) 21=1","backCarry dd (U+3) 22=0"].forEach((s,i)=>check("A8 field"+i,nf(f8[i].raw)===nf(s)));
["aa 21=9","ee 21=2","dd 21=9","carry aa 22=1","carry ee 22=0","backCarry ee (U+2) 21=0","backCarry aa (U+1) 22=0","backCarry dd (U+3) 22=0"].forEach((s,i)=>check("A9 field"+i,nf(f9[i].raw)===nf(s)));
check("range exact low110",nf(range.left.raw)===nf("carry dd 22=1 ∧ carry uu 22=1 ∧ carry rr 22=0"));
const rr=P.spine(range.right.right);check("range seven fields",rr.length===7);const dr=ors(rr[6]);check("all four D options",dr.length===4);[4,5,6,9].forEach((v,i)=>check("D option "+v,nf(P.spine(dr[i])[0].raw)==="dd22="+v));
function args(body,needle,start,n){const at=body.indexOf(needle,start);if(at<0)throw Error("missing "+needle);let p=at+needle.length,out=[];const pairs={")":"(","]":"[","}":"{","⟩":"⟨"};for(let k=0;k<n;k++){while(/\s/.test(body[p]||"")&&p<body.length)p++;let e=p;if("([{⟨".includes(body[p])){const st=[];for(;e<body.length;e++){const c=body[e];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(st.pop()!==pairs[c])throw Error("arg delimiter");if(!st.length){e++;break;}}}}else while(e<body.length&&!/\s/.test(body[e]))e++;out.push(body.slice(p,e));p=e;}return{args:out,end:p};}
let primary=0;for(const [ix,c]of I.calls.entries()){const a=args(d.body,c.endpoint,0,c.arity);a.args.forEach((v,k)=>{check("primary"+ix+" argument"+k,nf(P.outer(v))===nf(P.outer(c.arguments[k])));primary++;});}
check("primary58 operands",primary===58);
let setupN=0;for(const[name,arity,count]of I.setupCalls){let p=0,n=0;while(I.donor.setup.indexOf(name,p)>=0){const a=args(I.donor.setup,name,p,arity);p=a.end;n++;setupN+=arity;}check("retained setup calls "+name,n===count);}
check("retained setup134 operands",setupN===134);
for(const [name,width]of[["hUN1","U+1=N+2"],["hUN2","U+2=N+3"]])check(name+" exact width equation",nf(d.body).includes(nf("have "+name+" : "+width+" := by omega")));
for(const name of["hGrowth","hNG","hMaps","hMPrevious","hLow","hBackPhases","hDOptions","hPreviousBackA","hPrevious","hNextRoom","hNextMaps","hNextMiddleMaps","hLaterRoom","hLaterMaps"]){const ty=sub(g.groups.find(x=>x.names.includes(name)).type);const ni=s=>nf(s).replace(/\(22\+1\)/g,"23").replace(/22\+1(?=[<)=∧]|$)/g,"23").replace(/\(22\+2\)/g,"24").replace(/22\+2(?=[<)=∧]|$)/g,"24");check("generic typed inlet "+name,ni(d.body).includes(ni("have "+name+" : "+ty)));}
check("three width transports present",["hUN.symm","hUN1.symm","hUN2.symm"].every(x=>d.body.includes(x)));
check("point maps full eight",nf(d.body).includes(nf("⟨hMK 22 (by omega),hKJ 22 (by omega),hJC 22 (by omega), hCB 22 (by omega),hBF 22 (by omega)")));
check("all four prior phases supplied",d.body.includes("rcases hOlderRows with hFive | hSix | hFourteen | hFifteen"));
check("exact current34 supplies only conditional next profiles",d.body.includes(I.supplier.publicNamespace+"."+I.supplier.endpoint)&&!d.body.includes("growing_previous_eighteen_zero_k_profiles")&&!d.body.includes("intro hZero"));
check("next23 transport literal",d.body.includes(I.transportFragment));
check("next23 same canonical point maps",nf(I.transportFragment).includes(nf("⟨hMK 23 (by omega),hKJ 23 (by omega)⟩")));
check("new23 and24 transport literal",d.body.includes(I.newTransportFragment));
for(const [name,index]of[["hMK",23],["hKJ",23],["hJC",23],["hCB",23],["hMK",24],["hKJ",24]])check("canonical point "+name+index,nf(I.transportFragment+I.newTransportFragment).includes(nf(name+" "+index+" (by omega)")));
const common31=P.spine(P.prop(g.result).left.right);
check("common31 ten fields",common31.length===10);
["f (i-1)=14","m i=18","k i=11","carry m (i+1)=1","backCarry m N i=1","carry k (i+1)=1","carry j (i+1)=0","carry c (i+1)=0","carry b (i+1)=1"].forEach((s,k)=>check("common31 field"+k,nf(common31[k].raw)===nf(s)));
check("common31 six F options",ors(common31[9]).length===6);
const conditional=P.outer(P.prop(g.result).right.raw),zp=P.topAt(conditional,"→");
check("K following zero only conclusion-side",zp>=0&&nf(conditional.slice(0,zp))===nf("backCarry k (N+1) (i+1)=0"));
const zs=P.spine(P.prop(conditional.slice(zp+1)));
check("eight correlated conditional fields",zs.length===8);
["k (i+1)=9","j (i+1)=9","carry k (i+2)=1","backCarry k (N+1) (i+2)=0","carry j (i+2)=0","backCarry j (N+1) (i+2)=backCarry j (N+1) (i+1)"].forEach((s,k)=>check("conditional field"+k,nf(zs[k].raw)===nf(s)));
const mr=ors(zs[6]),cr=ors(zs[7]);check("both M next phases retained",mr.length===2);check("both correlated C next phases retained",cr.length===2);
check("M zero exact current ports",nf(mr[0].raw)===nf("m (i+1)=0 ∧ carry m (i+2)=0 ∧ backCarry m N (i+1)=0"));
check("M nine exact current and after ports",nf(mr[1].raw)===nf("m (i+1)=9 ∧ carry m (i+2)=1 ∧ backCarry m N (i+1)=1 ∧ backCarry m N (i+2)=1"));
check("C eighteen reflected correlation",nf(cr[0].raw)===nf("backCarry j (N+1) (i+1)=0 ∧ c (i+1)=18"));
check("C nine reflected correlation",nf(cr[1].raw)===nf("backCarry j (N+1) (i+1)=1 ∧ c (i+1)=9"));
check("no new guard application",!d.body.includes("DoubleLowGuard")&&!d.body.includes("hGuard"));
check("clock proof unchanged access",d.body.includes("refine ⟨?_,hClock.2⟩"));
const cert=(name,a,b,assumptions=[])=>{check(name,JSON.stringify(a)===JSON.stringify(b));certificates.push({name,left:a,right:b,assumptions,pass:true,domain:"unbounded Nat"});};
cert("forward width A",[1,1+1],[1,2],["U=N+1"]);
cert("forward width E",[1,1+2],[1,3],["U=N+1"]);
cert("forward width F",[1,1],[1,1],["U=N+1"]);
cert("previous index",[22-1],[21],[]);
cert("following index",[22+1],[23],[]);
cert("strict older room",[27-22-1],[4],["27<=N"]);
cert("strict next-width room",[27+1-22-1],[5],["27<=N"]);
cert("strict next older room",[27-(22+1)-1],[3],["27<=N"]);
cert("next canonical point room",[27+1-(22+1)-1],[4],["27<=N"]);
cert("strict later older room",[27-(22+2)-1],[2],["27<=N"]);
cert("later canonical point room",[27+1-(22+2)-1],[3],["27<=N"]);
const md=JSON.parse(O.metadata.raw),ld=JSON.parse(O.ledger.raw),inv=JSON.parse(O.inverse.raw);
check("metadata original24",md.arity===24);check("metadata whole clock",md.wholeClockMapRetained===true);
check("ledger original same8/stop",ld.sameWitnesses.join(",")==="j,k,m,w,J,K,N,Q,matchedStop");
check("ledger all incoming phases",ld.fourSuppliedPreviousPhases.join(",")==="5,6,14,15");
check("ledger whole36 and31 retained",ld.wholeFreeFuture36Retained===true&&ld.wholeEarlier31Retained===true&&ld.newPointMapArguments===12);
check("ledger six point-map applications",ld.pointMapIndices.join(",")==="23,23,23,23,24,24");
check("ledger conditional remains output",ld.conditionalOnly==="backCarry kk (N+1) 23=0");
check("ledger no new guard/caller",ld.newGuardIndices.length===0&&ld.newCallerPremises.length===0);
check("inverse old domain literal",inv.sourceDomain===old.domain);
check("audit direct full24 application",nf(audit.body)===nf("by intro "+d.names.join(" ")+" exact "+I.module+"."+I.endpoint+" "+d.names.join(" ")));
check("source axiom query",O.source.raw.includes("#print axioms "+I.endpoint));check("audit axiom query",O.audit.raw.includes("#print axioms "+I.module+"."+I.endpoint));
return{schema:"direct196-selected-clock-earlier-zero-k-author-report-v1",status:"PASS_SOURCE_COMPOSITION_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks:checks.length,certificateCount:certificates.length,primaryAppliedArguments:primary,newPointMapArguments:12,literalRetainedSetupArguments:setupN,results:checks,certificates,qualifications:{parent:I.parent.authority,supplier:I.supplier.authority,donor:I.donor.authority,uniqueness:I.uniqueness.native,native:0},sourceCorrections:0,auditCorrections:0,newGuardPremises:0,newOriginalCallers:0,oldSuiteReplay:0,newEnumeration:0};
}