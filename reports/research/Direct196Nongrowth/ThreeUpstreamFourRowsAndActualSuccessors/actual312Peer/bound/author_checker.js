const{H,U,tree,flatten,canon,terms,gs,bareDecl,form,ast,plus,scale,clean}=new Function(input.raws.utilities+"return{H,U,tree,flatten,canon,terms,gs,bareDecl,form,ast,plus,scale,clean};")();

const checks=[],eq=(a,b,l)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(l);checks.push({label:l,pass:true});},ok=(v,l)=>{if(!v)throw Error(l);checks.push({label:l,pass:true});},compact=s=>s.replace(/\s/g,"");
const s=input.raws.source,a=input.raws.audit,ps=input.raws.parentSource,pa=input.raws.parentAudit,sup=input.raws.supplierSource,m=JSON.parse(input.raws.metadata),inv=JSON.parse(input.raws.inverse),oldName=input.oldEndpoint,name=m.endpoint,mod=m.module,oldMod=input.oldModule,c=inv.palChange;
for(const[k,v]of Object.entries(input.raws))eq(H.textPin(v),input.pins[k],"whole "+k);
eq(H.textPin(s).git_blob,"312f50b6eb3ed20717f9ad481558f8ede1c0b315","first actual source");
eq(H.textPin(a).git_blob,"e22982c63ccf12bbb3fa60d9e0a3179b9c1ed77b","first actual audit");
eq(H.textPin(ps).git_blob,"34f787e8055bf844deb68ace30dd5c84cd6b7b22","whole guarded parent");
eq(H.textPin(pa).git_blob,"e71c2f227b9db3dc53c72b4de3687eefcb96ea46","whole parent audit");
eq(H.textPin(sup).git_blob,"6be10dfe794cbdef7fac7a06de5acb120c3a7a67","full22 supplier");
const sig=U.signature(s,name),old=U.signature(ps,oldName),body=s.slice(sig.end+2,s.indexOf("\n#print",sig.end)).trim();
eq(sig.names.length,24,"original24");eq(sig.binderText,old.binderText,"literal full original domain");eq(sig.names,m.original_arguments,"metadata original24");
eq(U.count(old.header,c.sourceOld),1,"unique source parent block");eq(U.count(pa,c.auditOld),1,"unique audit parent block");
eq(old.header.replace("theorem "+oldName,"theorem "+name).replace(c.sourceOld,c.sourceNew)+" ",sig.header,"whole source forward including exact boundary space");
eq(sig.header.slice(0,-1).replace("theorem "+name,"theorem "+oldName).replace(c.sourceNew,c.sourceOld),old.header,"whole source inverse");
const oldfq=oldMod+"."+oldName,newfq=mod+"."+name;
eq(a.replace("import "+mod+"\n","import "+oldMod+"\n").split(newfq).join(oldfq).replace(c.auditNew,c.auditOld),pa,"whole audit inverse");
for(const k of["source","audit"]){const x=tree(c[k+"Old"]),y=tree(c[k+"New"]);eq(x.op,"implies","old Pal"+k);eq(y.op,"implies","new Pal"+k);eq(x.l.raw,y.l.raw,"same Pal assumption"+k);eq(y.r.op,"and","added conclusion conjunction"+k);eq(x.r.raw,y.r.l.raw,"complete inherited conclusion"+k);eq(tree(m.new_extra).raw,y.r.r.raw,"same extra actual conclusion"+k);}
const oldBody=ps.slice(old.end+2,ps.indexOf("\n#print",old.end)).trim();
const oldParentCallee=/have hParent :=\s*([A-Za-z0-9_.]+)\s*\n/.exec(oldBody);ok(!!oldParentCallee,"inherited parent callee");
const prefix=oldBody.slice(0,oldBody.indexOf("  change ss 16=4")).replace(oldParentCallee[1],oldMod.split(".").at(-1)+"."+oldName);
eq(body.slice(0,body.indexOf("  change ss 16=4")),prefix,"same entire existential witness and stop construction");
ok(ps.includes("∃ (j k m w : Nat → Nat) (J K N Q : Nat),"),"same eight existential witnesses");
ok(ps.includes("J=N+1 ∧ K=N+1 ∧ C=N+1 ∧ B=N+1 ∧ U=N+1 ∧ L=N+4"),"retained exact witness width equations");
const parentCall="    "+oldMod.split(".").at(-1)+"."+oldName;
const cp=body.indexOf(parentCall);ok(cp>=0,"current parent call");const callEnd=body.indexOf("\n  refine",cp);eq(terms(body.slice(cp+parentCall.length,callEnd)),sig.names,"all24 parent call operands");
const auditMarker="  exact "+newfq;const ap=a.indexOf(auditMarker);ok(ap>=0,"new audit callee");eq(terms(a.slice(ap+auditMarker.length,a.indexOf("\n\n#print",ap))),sig.names,"all24 audit operands");

const parentTree=tree(c.sourceOld).r;
function project(path){let t=parentTree;for(const n of path){eq(t.op,"and","projection conjunction "+path.join(".")+"."+n);t=n===1?t.l:t.r;}return t.raw;}
const types=Object.fromEntries(["width27","next18","common","inlet"].map(k=>[k,project(m.paths[k])]));
eq(canon(types.width27),canon("27≤N"),"exact width27");
function consume(raw,n,label){const ants=[],defs=[];for(let k=0;k<n;k++){raw=raw.trim();let z;while((z=/^let (\w+) := ([^\n]+)\n\s*/.exec(raw))){defs.push({name:z[1],value:z[2]});raw=raw.slice(z[0].length).trim();}const t=tree(raw);eq(t.op,"implies",label+" implication "+k);ants.push(t.l.raw);raw=t.r.raw;}return{ants,defs,result:raw};}
const next=consume(types.next18,11,"next18"),common=consume(types.common,10,"common"),inlet=consume(types.inlet,10,"inlet"),extra=consume(m.new_extra,12,"extra");
const ants=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=7","ss 16=4","ff 18=4","dd 19=3","dd 20=17"];
for(const[label,x,n]of[["next",next,11],["common",common,10],["inlet",inlet,10],["extra",extra,12]])eq(x.ants.map(x=>canon(x)),ants.slice(0,n).map(x=>canon(x)),"exact retained conditional premises "+label);
const expectedDefs=[["ff","columnSum f U"],["aa","nextColumns ff U"],["ee","nextColumns aa (U+1)"],["dd","nextColumns ee (U+2)"],["uu","nextColumns dd (U+3)"],["rr","nextColumns uu (U+3)"],["qq","nextColumns rr (U+3)"],["ss","nextColumns qq (U+3)"],["vv","nextColumns ss (U+4)"]];
for(const[label,x]of[["next",next],["common",common],["inlet",inlet],["extra",extra]])for(const d of x.defs){const z=expectedDefs.find(z=>z[0]===d.name);ok(!!z,"known row "+label+"."+d.name);eq(canon(d.value),canon(z[1]),"SAME row "+label+"."+d.name);}eq(next.defs,extra.defs,"same nine-row definitions");
const cf=flatten(tree(common.result)),ifr=flatten(tree(inlet.result).l),mid=flatten(tree(tree(inlet.result).r.r.l.raw)),nr=flatten(tree(next.result)),nc=tree(nr[2]),nf=flatten(nc.r);
eq(cf.length,9,"nine common fields");eq(ifr.length,19,"nineteen frame fields");eq(mid.length,8,"eight mid fields");eq(nf.length,11,"eleven retained next fields");
eq(canon(nc.l.raw),canon("dd 20=17"),"conditional17 stays returned");
const bindings={hE19:cf[3],hA20Eq:cf[5],hE20Eq:cf[7],hFG:ifr[1],hAG:ifr[2],hEG:ifr[3],hAA:ifr[8],hEA:ifr[9],hDA:ifr[10],hEL20:mid[3],hDB21:nf[0]};
for(const[k,t]of Object.entries({hE19:"ee 19=9",hA20Eq:"aa 20=ff 20+9",hE20Eq:"ee 20=ff 20+3+backCarry aa (U+1) 20",hFG:"carry ff U=1",hAG:"carry aa (U+1)=1",hEG:"carry ee (U+2)=1",hAA:"Admissible (U+1) aa",hEA:"Admissible (U+2) ee",hDA:"Admissible (U+3) dd",hEL20:"carry ee 20=1",hDB21:"backCarry dd (U+3) 21=0"}))eq(canon(bindings[k]),canon(t),"bound inlet "+k);
const cases=tree(cf[8]);eq(cases.op,"or","two common D branches");const c3=flatten(cases.l),c4=flatten(cases.r);eq(c3.map(x=>canon(x)),["dd 19=3","backCarry ee (U+2) 19=0","backCarry ee (U+2) 20=0","ff 20≤5"].map(x=>canon(x)),"exact D3 branch");eq(canon(c4[0]),canon("dd 19=4"),"D4 excluded by retained D3");
for(const[label,regex,count,named]of[
["common",/obtain ⟨(_hDNotFive[\s\S]*?)⟩ := hCommon/,9,{hE19:3,hA20Eq:5,hE20Eq:7,hCases:8}],
["frame",/obtain ⟨(_hIter[\s\S]*?)⟩ := hInlet\.1/,19,{hFG:1,hAG:2,hEG:3,hAA:8,hEA:9,hDA:10}],
["middle",/obtain ⟨(_hFL20[\s\S]*?)⟩ :=\s*hInlet\.2\.2\.1/,8,{hEL20:3}]
]){const z=regex.exec(body);ok(!!z,"tuple "+label);const names=z[1].split(",").map(x=>x.trim());eq(names.length,count,"tuple size "+label);for(const[n,j]of Object.entries(named))eq(names[j],n,"tuple binding "+label+"."+n);}
ok(body.includes("have hNext := hNextBound.2.2 hDSeventeen"),"D17 applied only after conditional intro");
ok(body.includes("rcases hCases with hThree | hFour <;> omega"),"D3 cases imply exact E back zeros");
const names=["hF17","hF9","hF11One","hF12Four","hF13Five","hF14Two","hF15Ten","hF16Seven","hSFour","hF18Four"];
for(const[out,key,count]of[["hNextBound","next18",11],["hCommon","common",10],["hInlet","inlet",10]]){const marker="  have "+out+" := hExisting."+m.paths[key].join("."),i=body.indexOf(marker);ok(i>=0,"projection application "+out);const rest=body.slice(i+marker.length),end=rest.search(/\n  (?:have|obtain)/);ok(end>=0,"call boundary "+out);eq(terms(rest.slice(0,end)),count===11?[...names,"hDThree"]:names,"all inherited arguments "+out);}

const supplierName="three_growing_three_twelve_seven_small_profiles",ss=U.signature(sup,supplierName),cm="    ThreeTwelveSevenFollowing."+supplierName,ci=body.indexOf(cm);ok(ci>=0,"new full22 call");const cend=body.indexOf("\n  exact",ci),args=terms(body.slice(ci+cm.length,cend)),expected=["ff","aa","ee","dd","U","21","hAdmF","hAA","hEA","hDA","(by decide)","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl","hF20Three","hA20Twelve","hE20Seven","hNext.1"];
eq(args.length,ss.names.length,"all supplier arguments");eq(args.length,22,"full22");args.forEach((v,j)=>eq(v,expected[j],"supplier operand "+j));
const ef=flatten(tree(extra.result));eq(ef.length,11,"four new scalar fields and seven supplier fields");["ff 20=3","aa 20=12","ee 20=7","carry ee 21=0"].forEach((v,j)=>eq(canon(ef[j]),canon(v),"new scalar output "+j));
let generic=U.replaceNames(ss.returnType,{f:"ff",a:"aa",e:"ee",d:"dd",N:"U",i:"21"});const gf=flatten(tree(generic));eq(ef.slice(4).map(x=>canon(x)),gf.map(x=>canon(x)),"whole generic six-row conclusion retained");
ok(body.includes("exact ⟨hF20Three,hA20Twelve,hE20Seven,hEL21,hProfile⟩"),"all conclusion constructors in order");
const f=input.raws.foundation;eq(H.textPin(f).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2","exact Foundation source");
const baseCalls=[
["hE20BackEq","back_column_equation",["ee","(U+2)","20","hEA.2.2.2.1","(by omega)"]],
["hE20BackOut","output_bounded",["ee","((U+2)-1-20)"]],
["hE20Grow","next_column_overflow_interior",["ee","(U+2)","20","(by decide)","(by omega)","hEA.2.2.2.1","hEG"]],
["hAB20Bound","carry_bounded",["aa","(U+1)","hAA.2.2.1","((U+1)-20)","(Nat.sub_le _ _)"]],
["hA20BackEq","back_column_equation",["aa","(U+1)","20","hAA.2.2.2.1","(by omega)"]],
["hA20BackOut","output_bounded",["aa","((U+1)-1-20)"]]];
let foundationArgs=0;for(const[out,fn,wanted]of baseCalls){const start=body.indexOf("  have "+out);ok(start>=0,"Foundation result "+out);const call=body.indexOf(fn+" ",start),rest=body.slice(call+fn.length+1),end=rest.search(/\n  (?:have|rw|change|exact)/);ok(end>=0,"Foundation call boundary "+out);const got=terms(rest.slice(0,end));eq(got,wanted,"all Foundation operands "+out);const declared=U.signature(f,fn);eq(got.length,fn==="carry_bounded"?declared.names.length+2:declared.names.length,"complete Foundation arity "+out);foundationArgs+=got.length;}eq(foundationArgs,26,"all26 Foundation arguments");
eq(canon(U.signature(f,"back_column_equation").returnType),canon("backOutput q L i+10*backCarry q L i=q i+backCarry q L (i+1)"),"reflected equation exact");
eq(canon(U.signature(f,"next_column_overflow_interior").returnType),canon("nextColumns q L i+10*(carry q (i+1)+carry q (L-i+1))=q i+q (i-1)+carry q i+carry q (L-i)"),"growing equation exact");
eq(canon(U.signature(f,"output_bounded").returnType),canon("output q i≤9"),"output bound exact");
const bd=U.decl(f,"backOutput","def"),bc=U.decl(f,"backCarry","def");ok(compact(bd).includes("outputq(L-1-i)"),"backOutput definitional output");ok(compact(bc).includes("carryq(L-i)"),"backCarry definitional carry");
ok(body.includes("have hEIndex : (U+2)-20+1=(U+2)-19 := by omega")&&body.includes("rw [hEIndex] at hE20Grow"),"exact natural index conversion");
ok(compact(body).includes(compact("change dd 20+10*(carry ee 21+backCarry ee (U+2) 19)=ee 20+ee 19+carry ee 20+backCarry ee (U+2) 20 at hE20Grow")),"whole SAME growing balance");
const intermediates=[["hE20Small","ee 20≤9"],["hE20Seven","ee 20=7"],["hEL21","carry ee 21=0"],["hF20Lower","3≤ff 20"],["hA20Lower","12≤aa 20"],["hAB20","backCarry aa (U+1) 20=1"],["hF20Three","ff 20=3"],["hA20Twelve","aa 20=12"]];
for(const[n,t]of intermediates)ok(body.includes("have "+n+" : "+t+" := by omega"),"derived scalar "+n);
const C=n=>clean({$:n}),V=n=>({[n]:1}),add=(...xs)=>xs.reduce(plus,{}),sub=(a,b)=>plus(a,scale(b,-1)),certs=[];
function cert(label,p,q){eq(p,q,"certificate "+label);certs.push({label,left:p,right:q});return p;}
cert("E small",add(form(ast("OE≤9")),V("afterE")),clean({$:9,OE:-1,afterE:1}));
const Enext=cert("E grow under D17/Eprev9/lower1/backs0",sub(add(C(17),scale(V("k"),10)),C(10)),clean({$:7,k:10}));
cert("next E lower at most0",sub(C(9),Enext),clean({$:2,k:-10}));eq(Math.floor(2/10),0,"integral k0");eq(sub(C(17),C(10)),C(7),"E7");
cert("F at least3",add(form(ast("F+b=4")),form(ast("b≤1"))),form(ast("3≤F")));
cert("A at least12",add(form(ast("3≤F")),form(ast("A=F+9"))),form(ast("12≤A")));
cert("A reflected upper from exact equation",add(form(ast("OA≤9")),V("afterA")),clean({$:9,OA:-1,afterA:1}));
cert("backA lower inequality",add(form(ast("12≤A")),form(ast("A≤9+10*b"))),clean({$: -3,b:10}));eq(Math.ceil(3/10),1,"integral b>=1");ok(body.includes("have hAB20Bound : backCarry aa (U+1) 20≤1"),"b<=1 explicit inlet closes b1");
cert("F3",sub(sub(C(7),C(3)),C(1)),C(3));cert("A12",add(C(3),C(9)),C(12));
const room=cert("21<U from inherited width",add(form(ast("27≤N")),form(ast("U=N+1")),C(6)),form(ast("22≤U")));
cert("20<U+2 from inherited width",add(form(ast("27≤N")),form(ast("U=N+1")),C(9)),form(ast("21≤U+2")));
cert("growing reflected natural subtraction",clean({U:1,$:2-20+1}),clean({U:1,$:2-19}));
for(const[label,raw]of[["source",s],["audit",a]]){ok(!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(raw.replace(/\/-[\s\S]*?-\//g,"")),"no holes "+label);eq([...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[label==="source"?name:newfq],"exact axiom query "+label);}
eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[oldMod,"P196.Direct196Nongrowth.ThreeTwelveSevenFollowing"],"exact two imports");eq([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[mod],"sole imported audit");eq([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[name],"sole public");ok(!/^private (?:theorem|def)/m.test(s),"no private proof duplication");ok(!body.includes("DoubleLowGuard"),"no added guard");
const findings=["Original24 domain, SAME8 witnesses and matchedStop construction are literal; complete34f parent is retained.","The added D20seventeen condition is inside the existing conditional consequent, not an original caller premise.","All31 inherited conditional arguments and four exact projection paths are checked.","Nine common fields,19 admissibility/growth fields,8 middle fields and11 next-port fields bind each actual inlet.","The retained D3 branch gives both E reflected19/20zero; E20<=9 follows from its reflected column.","D20seventeen and the SAME E growing balance force E20seven and lowerE21zero.","The retained E20=F20+3+Aback20 and A20=F20+9 formulas force Aback20one,F20three,A20twelve.","All26 Foundation arguments include the exact symmetry proofs, internal room and natural-subtraction conversion.","The full22 supplier receives the SAME F/A/E/D rows and original admissibility, grows and reflectedD21zero.","The complete six-row correlated conclusion is copied by application without erasing its live carry fields.","All new width obligations follow from27<=N and U=N+1; no new following guard is used.","Whole source/audit inverses and all24 audit arguments are exact; source comparison is not native verification."];
return{schema:"p196-actual-D3-three-following-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:H.textPin(s),audit:H.textPin(a),checks,check_count:checks.length,findings,finding_count:findings.length,original_arity:24,new_supplier_arguments:22,inherited_conditional_arguments:31,foundation_arguments:26,original_parent_arguments:24,full_audit_arguments:24,paths:m.paths,bindings,certificates:certs,source_and_audit_inverse:true,internal_room_certificate:room,source_edits:0,audit_edits:0,native:0,old_proof_replays:0,dependencies:{parent:input.parentReview,supplier:input.supplierReview}};
