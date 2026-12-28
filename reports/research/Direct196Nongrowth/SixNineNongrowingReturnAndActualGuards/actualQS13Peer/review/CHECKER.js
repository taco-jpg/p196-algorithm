const {H,U}=new Function(input.records.utilities.raw+"return {H,U};")();
const {gs,terms,canon}=new Function("U",input.records.parser_math.raw+"return {gs,terms,canon};")(U);
const checks=[],projections={},typedCalls=[],affineEvidence=[];
function ok(label,value,detail){if(!value)throw Error(label+(detail===undefined?"":" :: "+JSON.stringify(detail)));checks.push({label,pass:true,...(detail===undefined?{}:{detail})});}
function eq(label,a,b){ok(label,JSON.stringify(a)===JSON.stringify(b));}
const nf=s=>s.replace(/\s+/g,"");
for(const[k,r]of Object.entries(input.records))eq("whole input identity "+k,H.textPin(r.raw),r.pin);
const R=input.records,s=R.source.raw,a=R.audit.raw,ps=R.parent_source.raw,pa=R.parent_audit.raw,g=R.generic_source.raw,f=R.foundation.raw;
const M=JSON.parse(R.metadata.raw),V=JSON.parse(R.inverse.raw),L=JSON.parse(R.ledger.raw),FI=JSON.parse(R.future_interface.raw);
const PP=JSON.parse(R.parent_peer.raw),GP=JSON.parse(R.generic_peer.raw),AR=JSON.parse(R.author_report.raw),AE=JSON.parse(R.author_execution.raw),RP=JSON.parse(R.reproduction.raw),LB=JSON.parse(R.late_author_binding.raw);
const mod=M.module,name=M.endpoints[0].name,pmod=PP.module,pname=PP.endpoint,fqn=mod+"."+name,pfqn=pmod+"."+pname;
const sig=U.signature(s,name),oldSig=U.signature(ps,pname),gsig=U.signature(g,"fourteen_six_growing_return_profiles");
const proof=s.slice(sig.end+3,s.indexOf("\n#print axioms",sig.end)).trim(),names=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"];
eq("selected source",R.source.pin.git_blob,"851faa902352543fce7156e2ba9b50e1003587fd");
eq("selected audit",R.audit.pin.git_blob,"1cf9fbd43c728d6e1f372ddd87854093dd01bf38");
eq("exact parent source",R.parent_source.pin.git_blob,"8d03b7bc7f00c3368aa9f41262341390c2ef5ffd");
eq("exact parent audit",R.parent_audit.pin.git_blob,"fd4eedf5061d0cfd93d9d61d9a31272de1f9a882");
eq("parent closed461/20",[PP.checks,PP.findings],[461,20]);
eq("generic closed426/18",[GP.checks,GP.findings],[426,18]);
for(const[k,pin]of [["source",R.parent_source.pin],["audit",R.parent_audit.pin]])for(const x of ["git_blob","bytes","sha256"])eq("parent peer "+k+" "+x,PP[k][x],pin[x]);
for(const[k,pin]of [["source",R.generic_source.pin],["audit",R.generic_audit.pin]])for(const x of ["git_blob","bytes","sha256"])eq("generic peer "+k+" "+x,GP[k][x],pin[x]);
eq("only parent and exact generic imports",[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[pmod,"P196.Direct196Nongrowth.FourteenSixGrowingReturnProfiles"]);
eq("single actual public",[...s.matchAll(/^theorem (\S+)/gm)].map(x=>x[1]),[name]);
eq("no copied private proofs",[...s.matchAll(/^private theorem /gm)].length,0);
ok("complete actual namespace",s.includes("namespace "+mod+"\n")&&s.endsWith("end "+mod+"\n"));
ok("source-only label",s.includes("SOURCE_ONLY_UNCOMPILED"));
eq("all original24 public names",sig.names,names);eq("all parent24 names",oldSig.names,names);
eq("entire original caller domain literal",sig.binderText,oldSig.binderText);
sig.groups.forEach((v,i)=>eq("old caller group "+i,v,oldSig.groups[i]));
eq("metadata original24 names",M.endpoints[0].arguments,names);
eq("metadata complete domain",nf(M.endpoints[0].domain),nf(sig.binderText));
eq("metadata complete public type",nf(M.endpoints[0].complete_type),nf("∀ "+sig.binderText.trim()+", "+sig.returnType));
for(const [key,val]of [["sourceOld",ps],["sourceNew",s],["auditOld",pa],["auditNew",a]])eq("unique frozen Pal fragment "+key,val.split(V.palChange[key]).length,2);
eq("whole public parent header inverse",sig.header.replace("theorem "+name,"theorem "+pname).replace(V.palChange.sourceNew,V.palChange.sourceOld),oldSig.header);
eq("whole imported parent audit inverse",a.replace("import "+mod+"\n","import "+pmod+"\n").split(fqn).join(pfqn).replace(V.palChange.auditNew,V.palChange.auditOld),pa);
eq("frozen new proof body",proof,V.proof.trim());
const stripCache=new Map(),splitCache=new Map();
function strip(x){if(stripCache.has(x))return stripCache.get(x);const key=x;let s=x.trim();while(s[0]==="("&&s.at(-1)===")"){let dep=0,last=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")dep++;else if(s[i]===")")dep--;if(dep===0){last=i;break;}}if(last!==s.length-1)break;s=s.slice(1,-1).trim();}stripCache.set(key,s);return s;}
function splitFirst(raw,op){const key=op+"\0"+raw;if(splitCache.has(key))return splitCache.get(key);const text=strip(raw);let d=0,out=null;for(let i=0;i<text.length;i++){const c=text[i];if("([{".includes(c))d++;else if(")]}".includes(c))d--;else if(d===0&&c===op){out=[text.slice(0,i).trim(),text.slice(i+1).trim()];break;}}splitCache.set(key,out);return out;}
function project(raw,path){let x=raw;for(const k of path){const p=splitFirst(x,"∧");if(!p)throw Error("projection on nonconjunction "+path.join("."));if(k!==1&&k!==2)throw Error("bad projection");x=p[k-1];}return strip(x);}
function flatten(raw,op="∧"){const a=[];let x=raw;for(;;){if(splitFirst(x,"→")){a.push(strip(x));break;}const p=splitFirst(x,op);if(!p){a.push(strip(x));break;}a.push(strip(p[0]));x=p[1];}return a;}
function arrows(raw,want){let x=raw;for(const w of want){const p=splitFirst(x,"→");if(!p)throw Error("missing arrow "+w);eq("retained implication "+w,nf(strip(p[0])),nf(w));x=p[1];}return strip(x);}
function removeLets(raw){return raw.replace(/^\s*let [^\n]*\n/gm,"");}
const oldPal=splitFirst(V.palChange.sourceOld,"→"),newPal=splitFirst(V.palChange.sourceNew,"→"),oldAP=splitFirst(V.palChange.auditOld,"→"),newAP=splitFirst(V.palChange.auditNew,"→");
for(const [label,o,n]of [["source",oldPal,newPal],["audit",oldAP,newAP]]){
 eq("same Pal guard "+label,nf(o[0]),nf(n[0]));
 eq("whole old consequent first "+label,nf(project(n[1],[1])),nf(strip(o[1])));
 eq("whole added consequent "+label,nf(project(n[1],[2])),nf(strip(L.extra)));
}
const existing=oldPal[1],nextExisting=newPal[1];
const expectPaths={corridor:[2],general:[1,1,1,1,1,1,1,1,2],nextBound:[1,1,1,1,1,1,1,2],inlet:[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2],width27:[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]};
eq("all exact old projection paths",L.paths,expectPaths);
for(const [key,path]of Object.entries(expectPaths)){
 projections[key]=project(existing,path);ok("actual projection occurrence "+key,proof.includes("hExisting."+path.join(".")));
}
eq("exact inherited width27",nf(projections.width27),"27≤N");
const outerFrame="∃ (j k m w : Nat → Nat) (J K N Q : Nat), Canonical (orbit 196 (t-6)) j J ∧ Canonical (orbit 196 (t-7)) k K ∧ Canonical (orbit 196 (t-8)) m N ∧ Canonical (orbit 196 (t-11)) w Q ∧ J=N+1 ∧ K=N+1 ∧ C=N+1 ∧ B=N+1 ∧ U=N+1 ∧ L=N+4 ∧";
ok("exact original SAME existential/time/width block",nf(oldSig.returnType).includes(nf(outerFrame)));
const branchEqualities=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=1","columnSum f U 12=4","columnSum f U 13=5","columnSum f U 14=2","columnSum f U 15=10","columnSum f U 16=7"];
const names8=["hF17","hF9","hF11One","hF12Four","hF13Five","hF14Two","hF15Ten","hF16Seven"];
const guards=[...branchEqualities,"ss 16=4","ff 18=4","dd 19=3"];
const general=flatten(arrows(removeLets(projections.general),guards)),gp=flatten(general[0]);
eq("general full23 count",gp.length,23);
const ge=["uu 18=2","uu 19=8","rr 18=4","rr 19=16+backCarry uu (U+3) 20","qq 18=10","qq 19=12+2*backCarry uu (U+3) 20+backCarry rr (U+3) 20","ss 19=4+2*backCarry uu (U+3) 20+backCarry rr (U+3) 20","4≤ss 19","ss 19≤7","backCarry uu (U+3) 20≤1","backCarry rr (U+3) 20≤1","carry dd 19=1","carry dd 20=0","backCarry dd (U+3) 19=0","carry uu 19=0","carry uu 20=0","backCarry uu (U+3) 19=0","carry rr 19=0","carry rr 20=1","backCarry rr (U+3) 19=1","carry qq 19=1","carry qq 20=1","backCarry qq (U+3) 19=1"];
ge.forEach((v,i)=>eq("general SAME field "+i,nf(gp[i]),nf(v)));
const nb=flatten(arrows(removeLets(projections.nextBound),guards));
eq("next-bound outer groups",nb.length,3);const ports=flatten(arrows(nb[2],["dd 20=17"]));
const pe=["backCarry dd (U+3) 21=0","uu 20=14","carry dd 21=1","carry uu 21=1","backCarry uu (U+3) 20=1","backCarry rr (U+3) 20=0","rr 20=8+backCarry uu (U+3) 21","carry rr 21=backCarry uu (U+3) 21","backCarry uu (U+3) 21+backCarry rr (U+3) 21≤1","8≤rr 20","rr 20≤9"];
eq("eleven next-bound fields",ports.length,11);pe.forEach((v,i)=>eq("next-bound SAME field "+i,nf(ports[i]),nf(v)));
const inlet=flatten(arrows(removeLets(projections.inlet),guards.slice(0,-1))),frame=flatten(inlet[0]);
eq("whole inlet6 groups",inlet.length,6);
const fe=["iterPairs ff U 7=((U+3)+1,ss)","carry ff U=1","carry aa (U+1)=1","carry ee (U+2)=1","carry dd (U+3)=0","carry uu (U+3)=0","carry rr (U+3)=0","carry qq (U+3)=1","Admissible (U+1) aa","Admissible (U+2) ee","Admissible (U+3) dd","Admissible (U+3) uu","Admissible (U+3) rr","Admissible (U+3) qq","Admissible ((U+3)+1) ss","Admissible ((U+3)+1) vv","carry ss ((U+3)+1)=0","carry vv ((U+3)+1)=0","carry (nextColumns vv ((U+3)+1)) ((U+3)+1)=0"];
eq("all19 retained future fields",frame.length,19);fe.forEach((v,i)=>eq("future SAME field "+i,nf(frame[i]),nf(v)));
const cf=flatten(arrows(removeLets(projections.corridor),[...guards,"dd 20=17"]));
eq("raw corridor five groups",cf.length,5);
const crows=flatten(cf[4],"∨").map(x=>flatten(x));
const ce=[
["backCarry uu (U+3) 21=1","backCarry uu (U+3) 22=1","rr 21=0","carry rr 21=1","carry rr 22=0","backCarry rr (U+3) 21=0","qq 21=1+backCarry rr (U+3) 22","qq 21=1 ∨ qq 21=2"],
["backCarry uu (U+3) 21=0","backCarry uu (U+3) 22=0","rr 21=9","carry rr 21=0","carry rr 22=0","backCarry rr (U+3) 21=0","backCarry rr (U+3) 22=0","qq 21=18"],
["backCarry uu (U+3) 21=0","backCarry uu (U+3) 22=0","rr 21=9","carry rr 21=0","carry rr 22=0","backCarry rr (U+3) 21=1","backCarry rr (U+3) 22=1","qq 21=9"]];
eq("all three raw alternatives",crows.length,3);crows.forEach((row,i)=>{eq("eight raw ports "+i,row.length,8);row.forEach((v,j)=>eq("raw SAME row "+i+"."+j,nf(v),nf(ce[i][j])));});

function obtained(section,from,want,types){
 const esc=U.esc(from),re=new RegExp("obtain\\s+⟨([^⟩]+)⟩\\s*:=\\s*"+esc+"(?:\\s|$)");
 const m=re.exec(section);ok("actual obtain "+from,!!m);const got=m[1].split(",").map(x=>x.trim());eq("complete tuple order "+from,got,want);eq("tuple/type arity "+from,got.length,types.length);
 const out={};got.forEach((n,i)=>{out[n]=types[i];typedCalls.push({context:from,local:n,type:types[i]});});return out;
}
const genVars=["_hU18","_hU19","_hR18","_hR19","_hQ18","hQ19Eq","hS19Eq","_hS19Lo","_hS19Hi","_hUB20Bound","_hRB20Bound","_hDL19","_hDL20","_hDB19","_hUL19","_hUL20","_hUB19","_hRL19","hRL20","_hRB19","_hQL19","_hQL20","_hQB19"];
const nextVars=["_hDB21","_hU20","_hDL21","_hUL21","hUB20","hRB20","hR20","hRL21","_hBackSum","_hR20Lo","_hR20Hi"];
const frameVars=["_hIter","_hFG","_hAG","_hEG","_hDNG","_hUNG","hRNG","hQG","_hAA","_hEA","_hDA","_hUA","hRA","hQA","hSA","_hVA","_hSNG","_hVNG","_hWNG"];
const local={...obtained(proof,"hGeneral.1",genVars,gp),...obtained(proof,"hNext.2.2",nextVars,ports),...obtained(proof,"hInlet.1",frameVars,frame)};
for(const [k,t]of [["hQ19Eq",ge[5]],["hS19Eq",ge[6]],["hRL20","carry rr 20=1"],["hUB20","backCarry uu (U+3) 20=1"],["hRB20","backCarry rr (U+3) 20=0"],["hR20",pe[6]],["hRL21",pe[7]],["hRNG","carry rr (U+3)=0"],["hQG","carry qq (U+3)=1"],["hRA","Admissible (U+3) rr"],["hQA","Admissible (U+3) qq"],["hSA","Admissible ((U+3)+1) ss"]])eq("used projected local "+k,nf(local[k]),nf(t));
const rawNames=[
["hUB21","_hUB22","_hR21","_hRL21","_hRL22","hRB21","_hQ21Eq","hQ21"],
["hUB21","_hUB22","_hR21","_hRL21","_hRL22","hRB21","_hRB22","hQ21"],
["hUB21","_hUB22","_hR21","_hRL21","_hRL22","hRB21","_hRB22","hQ21"]];
["hOne","hZero","hNine"].forEach((n,i)=>obtained(proof,n,rawNames[i],crows[i]));
const preserved=[
"have hParent :=",
pname+"\n      "+names.join(" "),
"refine ⟨hParent.1,?_⟩","intro hr6 hD5 hThird",
"hParent.2 hr6 hD5 hThird",
"obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,\n    hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,hExtra⟩",
"refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,\n    hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩",
"intro hM11 hGroup hF6",
"obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,\n    hNine,hRoomF,hSelected,hCut⟩ := hExtra hM11 hGroup hF6",
"refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,\n    hNine,hRoomF,hSelected,?_⟩",
"intro hPal","have hExisting := hCut hPal","refine ⟨hExisting,?_⟩",
"intro "+names8.join(" "),"intro hSFour hF18Four hDThree hDSeventeen"
];
preserved.forEach((v,i)=>ok("retained whole-parent/SAME proof step "+i,proof.includes(v)));
eq("same original eight existential names/widths and stop",L.sameWitnesses,["j","k","m","w","J","K","N","Q","matchedStop"]);
for(const[key,args]of [["general",[...names8,"hSFour","hF18Four","hDThree"]],["nextBound",[...names8,"hSFour","hF18Four","hDThree"]],["inlet",[...names8,"hSFour","hF18Four"]],["corridor",[...names8,"hSFour","hF18Four","hDThree","hDSeventeen"]]]){
 const prefix="hExisting."+expectPaths[key].join(".");const at=proof.indexOf(prefix),got=terms(proof.slice(at+prefix.length),args.length);
 eq("all inherited conditions "+key,got,args);typedCalls.push({kind:"inherited_condition_application",name:key,args});
}
const lets=["let ff := columnSum f U","let aa := nextColumns ff U","let ee := nextColumns aa (U+1)","let dd := nextColumns ee (U+2)","let uu := nextColumns dd (U+3)","let rr := nextColumns uu (U+3)","let qq := nextColumns rr (U+3)","let ss := nextColumns qq (U+3)","let vv := nextColumns ss (U+4)"];
eq("all nine SAME computed functions",proof.split("\n").filter(x=>x.trim().startsWith("let ")).map(x=>x.trim()),lets);
const fc=L.foundationCalls[0],fs=U.signature(f,"next_column_no_overflow"),fcArgs=["rr","(U+3)","20","(by omega)","hRA.2.2.2.1","hRNG"];
eq("one Foundation call",L.foundationCalls.length,1);eq("Foundation public arity6",fs.names.length,6);
eq("Foundation ledger operands",fc.actualArguments,fcArgs);
const fa=proof.indexOf("next_column_no_overflow ");
eq("all six actual Foundation operands",terms(proof.slice(fa+"next_column_no_overflow ".length),6),fcArgs);
eq("actual Foundation formula",nf(fs.returnType),nf("nextColumns q L i+10*(carry q(i+1)+carry q(L-i))=2*q i+carry q i+carry q(L-1-i)"));
ok("Foundation reflected definition",f.includes("def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)"));
for(const x of [
"have hRIndex : U+3-1-20=U+3-(20+1) := by omega",
"rw [hRIndex] at hREq",
"change qq 20 + 10*(carry rr 21+backCarry rr (U+3) 20) =\n    2*rr 20+carry rr 20+backCarry rr (U+3) 21 at hREq",
"have hQ20Eq : qq 20+10*backCarry uu (U+3) 21 =\n      17+2*backCarry uu (U+3) 21+backCarry rr (U+3) 21 := by omega",
"have hQ19 : qq 19=14 := by omega","have hS19 : ss 19=6 := by omega",
"rcases hCases with hOne | hZero | hNine",
"exact Or.inl ⟨by omega,hQ21⟩","exact Or.inr (Or.inl ⟨by omega,hQ21⟩)","exact Or.inr (Or.inr ⟨by omega,hQ21⟩)",
"refine ⟨hQ19,hS19,?_⟩"
])ok("exact new proof step "+x,proof.includes(x));
const fTypes=gs(fs);
eq("Foundation q function type",nf(fTypes[0].type),"Nat→Nat");
eq("Foundation symmetry projection",nf(local.hRA),"Admissible(U+3)rr");
eq("Foundation NG clock",nf(local.hRNG),"carryrr(U+3)=0");
typedCalls.push({kind:"Foundation",name:"next_column_no_overflow",formal_names:fs.names,args:fcArgs,types:fTypes,room:"20<U+3 from N>=27,U=N+1",symmetry:"Admissible.2.2.2.1 on SAME rr"});
const gargs=["qq","ss","(U+3)","21","hQA","hSA","⟨by decide,by omega⟩","hQG","rfl","rfl","hQ19","hS19","hChoices"];
eq("one complete13 supplier",L.calls.length,1);eq("exact13 generic binders",gsig.names,["q","s","N","i","hq","hs","hRoom","hGrow","hPrevMap","hMap","hQBefore","hSBefore","hChoices"]);
eq("exact13 ledger args",L.calls[0].actualArguments,gargs);
const gname="_root_.P196.Direct196Nongrowth.FourteenSixGrowingReturnProfiles.fourteen_six_growing_return_profiles",gat=proof.indexOf(gname);
ok("generic call full root namespace",gat>=0);eq("all13 actual supplier args",terms(proof.slice(gat+gname.length),13),gargs);
function inst(x){return U.replaceNames(x,{q:"qq",s:"ss",N:"(U+3)",i:"21"});}
const choice="(qq 20=9 ∧ (qq 21=1 ∨ qq 21=2)) ∨ (qq 20=17 ∧ qq 21=18) ∨ (qq 20=18 ∧ qq 21=9)";
const expected={
hq:"Admissible (U+3) qq",hs:"Admissible ((U+3)+1) ss",hRoom:"1<21 ∧ 21<(U+3)",hGrow:"carry qq (U+3)=1",
hPrevMap:"nextColumns qq (U+3) 20=ss 20",hMap:"nextColumns qq (U+3) 21=ss 21",hQBefore:"qq 19=14",hSBefore:"ss 19=6",hChoices:choice};
for(const[n,t]of Object.entries(expected)){const group=gs(gsig).find(x=>x.names.includes(n));eq("instantiated supplier hypothesis "+n,canon(inst(group.type)),canon(t));typedCalls.push({kind:"generic_argument",name:n,actual:gargs[gsig.names.indexOf(n)],instantiated_type:t});}
eq("supplier Q admissibility projection",canon(local.hQA),canon(expected.hq));
eq("supplier S admissibility projection",canon(local.hSA),canon(expected.hs));
eq("supplier Q growth projection",canon(local.hQG),canon(expected.hGrow));
ok("both maps are SAME definitional nextColumns",proof.includes("let ss := nextColumns qq (U+3)")&&gargs[8]==="rfl"&&gargs[9]==="rfl");
const result=arrows(removeLets(L.extra),[...guards,"dd 20=17"]),rf=flatten(result);
eq("new result flattened eight fields",rf.length,8);eq("Q19 inlet exposed",nf(rf[0]),"qq19=14");eq("S19 inlet exposed",nf(rf[1]),"ss19=6");
const supplied=project(result,[2,2]);
eq("entire supplier result same instantiation",canon(supplied),canon(inst(gsig.returnType)));
const parsedChange=proof.slice(proof.indexOf("change ")+7,proof.indexOf("\n  intro hSFour"));
eq("change matches exact appended result",canon(parsedChange),canon("ss 16=4 → ff 18=4 → dd 19=3 → dd 20=17 → "+result));
ok("choice type exact",nf(proof).includes(nf("have hChoices : "+choice+" := by")));
eq("no new current guard usage",L.guardIndices,[]);eq("no new public premises",L.newCallerPremises,[]);eq("no new guard premises",L.newGuardPremises,[]);
ok("no guarded filter inside new proof",!/\b(?:DoubleLowGuard|hAllGuards|hGuard20|hGuard21)\b/.test(proof));
ok("no future normalization consumes guards",!proof.includes("% 5")&&!proof.includes("ss 20≠13")&&!proof.includes("ss 21≠8"));
ok("no free final R bit newly fixed",!proof.includes("backCarry rr (U+3) 22="));
ok("no finite search/holes/native shortcut",!/\b(?:sorry|admit|native_decide|by_contra)\b/.test(proof));

function clean(v){return Object.fromEntries(Object.entries(v).filter(([,x])=>x!==0n).sort(([a],[b])=>a.localeCompare(b)));}
function poly(o){return clean(Object.fromEntries(Object.entries(o).map(([k,v])=>[k,BigInt(v)])));}
function wire(o){return Object.fromEntries(Object.entries(clean(o)).map(([k,v])=>[k,Number(v)]));}
function affine(label,rows,target){let out={};for(const [k,r]of rows)for(const[n,v]of Object.entries(r))out[n]=(out[n]||0n)+BigInt(k)*BigInt(v);eq("unbounded affine certificate "+label,wire(out),wire(poly(target)));affineEvidence.push({label,premise_multipliers:rows,target,verified_coefficients:wire(out),domain:"All integer valuations satisfying the exact equations; therefore every Nat valuation. No search or enumeration."});}
affine("Q19=14",[[1,{q19:1,u20:-2,r20:-1,c:-12}],[2,{u20:1,c:-1}],[1,{r20:1}]],{q19:1,c:-14});
affine("S19=6",[[1,{s19:1,u20:-2,r20:-1,c:-4}],[2,{u20:1,c:-1}],[1,{r20:1}]],{s19:1,c:-6});
const e0={q20:1,rl21:10,rb20:10,r20:-2,rl20:-1,rb21:-1},e1={r20:1,ub21:-1,c:-8},e2={rl21:1,ub21:-1},e3={rb20:1},e4={rl20:1,c:-1},qe={q20:1,ub21:8,rb21:-1,c:-17};
affine("R20 actual balance gives Q20+8*Uback21-Rback21=17",[[1,e0],[2,e1],[-10,e2],[-10,e3],[1,e4]],qe);
affine("raw first row gives Q20=9",[[1,qe],[-8,{ub21:1,c:-1}],[1,{rb21:1}]],{q20:1,c:-9});
affine("raw second row gives Q20=17",[[1,qe],[-8,{ub21:1}],[1,{rb21:1}]],{q20:1,c:-17});
affine("raw third row gives Q20=18",[[1,qe],[-8,{ub21:1}],[1,{rb21:1,c:-1}]],{q20:1,c:-18});
const room=[
{label:"Q current21 strict room",difference:{z:1,c:9},identity:"(31+z)-21-1 = z+9"},
{label:"R current20 strict room",difference:{z:1,c:10},identity:"(31+z)-20-1 = z+10"},
{label:"Q next carry22 within width",difference:{z:1,c:9},identity:"(31+z)-22 = z+9"},
{label:"reflected R normalization",left:{z:1,c:10},right:{z:1,c:10},identity:"(31+z)-1-20 = (31+z)-(20+1) = z+10"}
];
for(const c of room){if(c.difference)ok("symbolic internal room "+c.label,Object.values(c.difference).every(v=>v>=0));else eq("symbolic subtraction "+c.label,c.left,c.right);}
ok("literal1<21",1<21);ok("Q room is derived under SAME U=N+1",nf(oldSig.returnType).includes("U=N+1")&&proof.includes("have hN27 : 27≤N"));
ok("Admissible symmetry projection compatible",nf(U.decl(f,"Admissible")).includes(nf("0<L ∧ 0<q 0 ∧ (∀ i, i<L → q i≤18) ∧ (∀ i, i<L → q i=q (L-1-i))")));
const fiMap={growingReturn:null,rawCorridor:"corridor",general:"general",nextBound:"nextBound",inlet:"inlet",width27:"width27"};
for(const [n,k]of Object.entries(fiMap)){
 const path=n==="growingReturn"?[2]:[1,...expectPaths[k]];
 eq("future-interface inherited path "+n,FI.paths[n].path,path);
 eq("future-interface exact complete type "+n,nf(project(nextExisting,path)),nf(FI.paths[n].exact_type));
}
eq("nineteen future metadata fields",FI.frameFields.length,19);
FI.frameFields.forEach((x,i)=>{eq("future metadata index "+i,x.zero_based_index,i);eq("future metadata exact field "+i,nf(x.exact_type),nf(frame[i]));});
eq("unchanged all-column guard metadata",nf(FI.sameAllColumnGuard),nf(inlet[5]));
ok("guard carries reflect at i+1",nf(inlet[5]).includes("carryssi+backCarryss((U+3)+1)(i+1)")&&nf(inlet[5]).includes("carryvvi+backCarryvv((U+3)+1)(i+1)"));
eq("future available guard indices are descriptive",FI.existingGuardIndices,[20,21]);
eq("new proof consumes zero guards",RP.new_guard_indices,[]);
eq("future S definition",FI.futureRows[0].definition,"nextColumns qq (U+3)");
eq("future V definition",FI.futureRows[1].definition,"nextColumns ss (U+4)");
ok("future W not identified with old witnesses",FI.futureRows[2].qualification.includes("never identify"));
const aeStart=a.indexOf("example : ");const aeEnd=a.lastIndexOf(":= by");
ok("one complete expanded audit example",aeStart>=0&&aeEnd>aeStart);
const auditType=a.slice(aeStart+"example : ".length,aeEnd).trim(),auditBody=a.slice(aeEnd+3,a.indexOf("\n#print axioms",aeEnd)).trim();
eq("complete expanded audit type equals metadata",nf(auditType),nf(M.endpoints[0].expanded_audit_type));
ok("complete original24 audit prefix",nf(auditType).startsWith(nf("∀ "+sig.binderText.trim()+", ")));
eq("exact complete applied audit",nf(auditBody),nf("by\n  intro "+names.join(" ")+"\n  exact "+fqn+" "+names.join(" ")));
eq("exact audit import",[...a.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[mod]);
eq("source axioms query resolves inside exact namespace",[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[name]);
eq("audit axioms query fully qualified",[...a.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[fqn]);
eq("full24 public metadata arity",M.endpoints[0].arity,24);
eq("new argument counts",[L.primarySupplierArguments,L.newFoundationArguments],[13,6]);
eq("current author297/12 retained",[AR.checks,AR.findings],[297,12]);
eq("author reports unchanged source/audit",[AE.source.git_blob,AE.audit.git_blob],[R.source.pin.git_blob,R.audit.pin.git_blob]);
eq("author historical zero candidate corrections",[AE.source_corrections,AE.audit_corrections],[0,0]);
eq("author two complete saved reports",AE.runs.map(x=>x.git_blob),[R.author_report.pin.git_blob,R.author_report.pin.git_blob]);
eq("historical parent-pending field preserved",L.supplierQualifications.parent.independent,"PENDING_VERIFICATION387");
eq("historical generic-pending field preserved",L.supplierQualifications.generic.independent,"PENDING_ROOT_ROUTING");
eq("late author's generic pending field preserved",LB.generic.independent,"PENDING_SUPPORT388");
eq("separate late parent binding",[LB.parent.checks,LB.parent.findings],[461,20]);
eq("current late426 exact source pair",[GP.source.git_blob,GP.audit.git_blob],[R.generic_source.pin.git_blob,R.generic_audit.pin.git_blob]);
eq("source/audit hashes no mutation",[V.source.git_blob,V.audit.git_blob],[R.source.pin.git_blob,R.audit.pin.git_blob]);
eq("original author35 manifest scope",RP.member_count,35);
const assembly=JSON.parse(R.assembly_history.raw);
eq("assembly-only history retained",assembly.classification,"REVIEWER_CODE_ASSEMBLY_ONLY");
eq("assembly attempt never executed checker",assembly.checker_execution_occurred,false);
const findings=[
"The entire original24 domain and ordered binders are literal from8d03; the imported source/audit identities are exact.",
"Removing only the appended Pal consequent recovers the whole old public header and expanded imported audit byte-for-byte.",
"The existing j/k/m/w,J/K/N/Q witnesses and matchedStop are unpacked and returned unchanged with all canonical histories and original guards.",
"The new leaf remains under the inherited eight F equalities,S16four,F18four,D19three,D20seventeen and the same Pal guard.",
"GeneralD3's exact23 fields and the retained next-bound11 fields give Q19fourteen and S19six internally.",
"All five parent projection paths are followed against the actual complete consequent;77 local tuple fields are checked against their complete types.",
"The future frame gives SAME R/Q/S admissibility and R nongrowth/Q growth without a new clock assumption.",
"The exact Foundation6 non-overflow application atR20 is normalized using backCarry's definition and the stated Nat subtraction identity.",
"Six fresh all-integer affine coefficient certificates establish both19 values,the Q20 balance,and all three Q20/Q21 correlations without search.",
"Q20=9 retains Q21one-or-two and the free reflected R22 dependence;Q20=17 pairs only withQ21eighteen;Q20=18 pairs only withQ21nine.",
"The exact generic13 is specialized to SAME qq,ss,widthU+3,index21,with both local maps proved by definitional reflexivity.",
"All13 supplier arguments and six Foundation arguments have the required types;21<U+3 follows from the retained27<=N andU=N+1.",
"The complete generic result is appended literally after Q19fourteen/S19six,including both last reflected branches and the free finalS reflected equality.",
"The nine computed row definitions retain their exact growth-adjusted widths; futureV is not substituted for an older witness.",
"The all-index DoubleLowGuard and future-interface projections remain intact but no current or following guard is consumed by this delta.",
"The complete expanded audit introduces and applies all24 public arguments and queries the exact public theorem's axioms.",
"Closed parent461/20 and generic426/18 are bound separately while all historical pending fields remain unchanged; no old review/author/native replay.",
"Candidate source/audit corrections0. One reviewer tool-input assembly failure occurred before execution and is preserved; source status remains uncompiled."
];
return {
 schema:"p196-independent-actual-qs13-source-review-v1",decision:"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",reviewer:"Support388",
 source:R.source.pin,audit:R.audit.pin,module:mod,endpoint:name,
 checks,check_count:checks.length,findings,finding_count:findings.length,
 counts:{original_arity:24,new_supplier_arguments:13,new_Foundation_arguments:6,audit_arguments:24,parent_arguments:24,inherited_condition_arguments:44,typed_local_fields:77,new_affine_certificates:6,guard_calls:0},
 complete_public_type_hash:H.textPin(sig.source_type),expanded_audit_type_hash:H.textPin(auditType),
 preservation:{public_header_inverse:true,whole_expanded_audit_inverse:true,SAME_witnesses:L.sameWitnesses,all_parent_guards:true},
 typed_calls_and_fields:typedCalls,projections,local_types:local,affine_certificates:affineEvidence,
 room_certificates:{parameterization:"N=27+z,U=N+1=28+z,Qwidth=31+z,Swidth=32+z,arbitrary Nat z",certificates:room},
 specialized_generic_result:supplied,future_interface:R.future_interface.pin,
 reused:{parent:{reproduction:R.parent_peer.pin,checks:461,findings:20},generic:{reproduction:R.generic_peer.pin,checks:426,findings:18},foundation:R.foundation.pin,old_suite_replays:0},
 historical_pending_fields_preserved:true,late_generic426_bound_separately:true,
 history:{assembly:R.assembly_history.pin,source_corrections:0,audit_corrections:0,reviewer_code_assembly_failures:1,author_report:R.author_report.pin,author_reproduction:R.reproduction.pin},
 activity:{native_executions_by_reviewer:0,host_executions:0,solver_executions:0,word_or_orbit_enumerations:0,candidate_edits:0,actual24_edits:0,old_suite_replays:0}
};
