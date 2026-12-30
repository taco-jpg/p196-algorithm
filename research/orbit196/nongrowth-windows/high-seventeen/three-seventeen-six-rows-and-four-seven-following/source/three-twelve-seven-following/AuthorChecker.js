const{H,U,tree,flatten,canon,terms,gs,bareDecl,form,ast,plus,scale,clean}=new Function(input.raws.utilities+"return{H,U,tree,flatten,canon,terms,gs,bareDecl,form,ast,plus,scale,clean};")();

const checks=[],eq=(a,b,label)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(label);checks.push({label,pass:true});},ok=(v,label)=>{if(!v)throw Error(label);checks.push({label,pass:true});};
for(const[k,v]of Object.entries(input.raws))eq(H.textPin(v),input.pins[k],"whole "+k);
const s=input.raws.source,a=input.raws.audit,p=input.raws.parent,m=JSON.parse(input.raws.metadata);
const name="three_growing_three_twelve_seven_small_profiles",mod="P196.Direct196Nongrowth.ThreeTwelveSevenFollowing";
eq(H.textPin(s).git_blob,"6be10dfe794cbdef7fac7a06de5acb120c3a7a67","selected source");
eq(H.textPin(a).git_blob,"b5f365d58339b934d210ad3d433371c703893085","selected audit");
eq(H.textPin(p).git_blob,"b13f298acc765eb46ca97714cb43e608b5319561","literal helper parent");
for(const n of["back_bit","growing_balance","column_constraints"])eq(bareDecl(s,n),bareDecl(p,n),"literal helper "+n);
const sig=U.signature(s,name),as=U.signature(a,"audit_"+name),body=bareDecl(s,name),groups=gs(sig);
eq(sig.names.length,22,"full22");eq(sig.source_type,as.source_type,"complete imported audit type");eq(sig.source_type,m.complete_type,"complete metadata type");
const intended=[["f a e d","Nat → Nat"],["N i","Nat"],["hf","Admissible N f"],["ha","Admissible (N+1) a"],["he","Admissible (N+2) e"],["hd","Admissible (N+3) d"],["hi0","0<i"],["hi","i<N"],["hFG","carry f N=1"],["hAG","carry a (N+1)=1"],["hEG","carry e (N+2)=1"],["hFA","nextColumns f N i=a i"],["hAE","nextColumns a (N+1) i=e i"],["hED","nextColumns e (N+2) i=d i"],["hFPrev","f (i-1)=3"],["hAPrev","a (i-1)=12"],["hEPrev","e (i-1)=7"],["hDBack","backCarry d (N+3) i=0"]];
eq(groups.length,intended.length,"all binder groups");groups.forEach((g,j)=>{eq(g.names,intended[j][0].split(" "),"names "+j);eq(canon(g.type),canon(intended[j][1]),"type "+j);});
const top=flatten(tree(sig.returnType)),common=["carry f i=0","carry a i=1","carry e i=0","backCarry a (N+1) i=0","8≤d i","d i≤9"];
eq(top.length,7,"six common plus correlated alternatives");common.forEach((v,j)=>eq(canon(top[j]),canon(v),"common "+j));
function ors(t){return t.op==="or"?[...ors(t.l),...ors(t.r)]:[t.raw];}
const rows=ors(tree(top[6]));eq(rows.length,3,"three correlated A alternatives");
const rowExpected=[
["a i=7","e i=10","d i=8","carry a (i+1)=0","carry e (i+1)=1","backCarry e (N+2) i=1"],
["a i=8","e i=11","d i=9","carry a (i+1)=0","carry e (i+1)=1","backCarry e (N+2) i=1","backCarry d (N+3) (i+1)=0"],
["a i=9","e i=2","d i=9","carry a (i+1)=1","carry e (i+1)=0","backCarry e (N+2) i=0","backCarry a (N+1) (i+1)=0","backCarry d (N+3) (i+1)=0"]];
rows.forEach((raw,j)=>{const fs=flatten(tree(raw)),expected=rowExpected[j];eq(fs.length,expected.length+1,"row field count "+j);expected.forEach((v,k)=>eq(canon(fs[k]),canon(v),"row "+j+" field "+k));const fs2=ors(tree(fs.at(-1)));eq(fs2.length,2,"two F alternatives "+j);fs2.forEach((f,k)=>{const got=flatten(tree(f)),fv=4+j+9*k;eq(got.length,3,"three F fields "+j+"."+k);["f i="+fv,"carry f (i+1)="+k,"backCarry f N i="+k].forEach((v,n)=>eq(canon(got[n]),canon(v),"F field "+j+"."+k+"."+n));});});
const calls=[
["hFP","column_constraints",["f","N","(i-1)","hf","(by omega)"]],
["hAP","column_constraints",["a","(N+1)","(i-1)","ha","(by omega)"]],
["hEP","column_constraints",["e","(N+2)","(i-1)","he","(by omega)"]],
["hFC","column_constraints",["f","N","i","hf","hi"]],
["hAC","column_constraints",["a","(N+1)","i","ha","(by omega)"]],
["hEC","column_constraints",["e","(N+2)","i","he","(by omega)"]],
["hDC","column_constraints",["d","(N+3)","i","hd","(by omega)"]],
["eF","growing_balance",["f","N","i","hf","hi0","hi","hFG"]],
["eA","growing_balance",["a","(N+1)","i","ha","hi0","(by omega)","hAG"]],
["eE","growing_balance",["e","(N+2)","i","he","hi0","(by omega)","hEG"]]];
let argc=0;for(const[out,fn,args]of calls){const marker="  have "+out+" := "+fn+" ",i=body.indexOf(marker);ok(i>=0,"call "+out);const got=terms(body.slice(i+marker.length,body.indexOf("\n",i)));eq(got.length,U.signature(s,fn).names.length,"arity "+out);got.forEach((v,j)=>eq(v,args[j],"operand "+out+"."+j));argc+=got.length;}eq(argc,56,"all56 helper arguments");
const am="  exact "+mod+"."+name;eq(terms(a.slice(a.indexOf(am)+am.length,a.indexOf("\n\n#print"))),sig.names,"all22 audit operands");
ok(body.includes("have hPIndex : i-1+1=i := by omega")&&body.includes("rw [hPIndex] at hFP hAP hEP"),"previous/current index alignment");
for(const[map,out]of[["hFA","eF"],["hAE","eA"],["hED","eE"]])ok(body.includes("rw ["+map+"] at "+out),"SAME local transition "+out);
const intermediates=[["hFLow","carry f i=0"],["hALow","carry a i=1"],["hELow","carry e i=0"],["hFPrevBack","backCarry f N (i-1)=0"],["hAPrevBack","backCarry a (N+1) (i-1)=1"],["hEPrevBack","backCarry e (N+2) (i-1)=0"],["hDSmall","d i≤9"],["hAUpper","a i≤13"],["hAChoices","a i=7 ∨ a i=8 ∨ a i=9"],["hABack","backCarry a (N+1) i=0"],["hDLower","8≤d i"]];
for(const[n,t]of intermediates)ok(body.includes("have "+n+" : "+t+" := by omega"),"scalar derived "+n);
ok(body.includes("refine ⟨hFLow,hALow,hELow,hABack,hDLower,hDSmall,?_⟩"),"common proof order");
ok(body.includes("rcases hAChoices with hSeven | hEight | hNine"),"three A cases");
for(const[k,lo,hi]of[[0,"hFour","hThirteen"],[1,"hFive","hFourteen"],[2,"hSix","hFifteen"]]){
ok(body.includes("have hFChoices : f i="+(4+k)+" ∨ f i="+(13+k)+" := by omega"),"F alternatives "+k);
ok(body.includes("exact Or.inl ⟨"+lo+",(by omega),(by omega)⟩")&&body.includes("exact Or.inr ⟨"+hi+",(by omega),(by omega)⟩"),"both F constructors "+k);
}
for(const raw of["refine ⟨hSeven,hETen,hDEight,hANextLow,hENextLow,hEBack,?_⟩","refine ⟨hEight,hEEleven,hDNine,hANextLow,hENextLow,hEBack,hDNextBack,?_⟩","refine ⟨hNine,hETwo,hDNine,hANextLow,hENextLow,hEBack,hANextBack,hDNextBack,?_⟩"])ok(body.includes(raw),"row proof constructor");
for(const[label,raw]of[["source",s],["audit",a]]){ok(!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(raw.replace(/\/-[\s\S]*?-\//g,"")),"no holes "+label);eq([...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[mod+"."+name],"axiom query "+label);ok(raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),"namespaces "+label);}
eq([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[name],"one public");eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"],"Foundation only");eq([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[mod],"audit imports selected source");
eq(canon(U.signature(s,"growing_balance").returnType),canon("nextColumns q L i+10*(carry q (i+1)+backCarry q L (i-1))=q i+q (i-1)+carry q i+backCarry q L i"),"literal grow formula");
const cp=flatten(tree(U.signature(s,"column_constraints").returnType));
for(const[j,t]of[[5,"10*carry q (i+1)≤q i+carry q i"],[6,"q i+carry q i≤10*carry q (i+1)+9"],[7,"10*backCarry q L i≤q i+backCarry q L (i+1)"],[8,"q i+backCarry q L (i+1)≤10*backCarry q L i+9"]])eq(canon(cp[j]),canon(t),"literal scalar inlet "+j);

const C=n=>clean({$:n}),V=n=>({[n]:1}),add=(...xs)=>xs.reduce(plus,{}),sub=(a,b)=>plus(a,scale(b,-1)),steps=[],identities=[];
function interval(p,r){let lo=p.$||0,hi=lo;for(const[k,v]of Object.entries(p)){if(k==="$")continue;const z=r[k];if(!z)throw Error("unbound scalar "+k);lo+=v*(v<0?z[1]:z[0]);hi+=v*(v<0?z[0]:z[1]);}return[lo,hi];}
function quotient(label,p,r,n){const[lo,hi]=interval(p,r);eq([Math.max(0,Math.ceil((lo-9)/10)),Math.floor(hi/10)],[n,n],"quotient "+label);steps.push({label,numerator:p,variable_ranges:r,interval:[lo,hi],result:n});return C(n);}
function identity(label,p,q){eq(p,q,"affine "+label);identities.push({label,left:p,right:q});return p;}
for(const[n,k]of[[3,0],[12,1],[7,0]]){quotient("previous"+n+".low",add(C(n),V("oldLow")),{oldLow:[0,1]},k);quotient("previous"+n+".back",add(C(n),V("currentBack")),{currentBack:[0,1]},k);}
const AF=identity("first grow",sub(add(V("F"),C(3),V("bF")),scale(V("kF"),10)),clean({F:1,$:3,bF:1,kF:-10}));
const EA=identity("second grow",sub(add(V("A"),C(12),C(1),V("bA")),scale(add(V("kA"),C(1)),10)),clean({A:1,$:3,bA:1,kA:-10}));
const DE=identity("third grow",sub(add(V("E"),C(7),V("bE")),scale(V("kE"),10)),clean({E:1,$:7,bE:1,kE:-10}));
identity("A<=13 from F lower upper and current reflected bit",add(form(ast("F≤10*kF+9")),form(ast("bF≤1"))),sub(C(13),AF));
identity("D<=9 from reflected zero and nonnegative after bit",add(form(ast("D+afterD≤9")),V("afterD")),form(ast("D≤9")));
const coverage=[[0,6],[7,7],[8,8],[9,9],[10,13]];eq([coverage[0][0],coverage.at(-1)[1]],[0,13],"A bound coverage");for(let j=1;j<coverage.length;j++)eq(coverage[j][0],coverage[j-1][1]+1,"adjacent A intervals "+j);
const caseCertificates=[];
{
const r={A:[0,6],afterA:[0,1],bE:[0,1]};
const kA=quotient("A<=6.lower",add(V("A"),C(1)),r,0),bA=quotient("A<=6.back",add(V("A"),V("afterA")),r,0);
const E=identity("A<=6.E",sub(add(V("A"),C(3),bA),scale(kA,10)),clean({A:1,$:3}));
const kE=quotient("A<=6.E.lower",E,r,0),D=identity("A<=6.D",sub(add(E,C(7),V("bE")),scale(kE,10)),clean({A:1,$:10,bE:1}));
const range=interval(D,r);ok(range[0]>9,"A<=6 contradicts D<=9");caseCertificates.push({A:[0,6],E,D,range,contradiction:"D>=10 and D<=9"});
}
{
const r={A:[10,13],afterA:[0,1],afterE:[0,1]};
const kA=quotient("A>=10.lower",add(V("A"),C(1)),r,1),bA=quotient("A>=10.back",add(V("A"),V("afterA")),r,1);
const E=identity("A>=10.E",sub(add(V("A"),C(3),bA),scale(kA,10)),clean({A:1,$:-6}));
const kE=quotient("A>=10.E.lower",E,r,0),bE=quotient("A>=10.E.back",add(E,V("afterE")),r,0);
const D=identity("A>=10.D",sub(add(E,C(7),bE),scale(kE,10)),clean({A:1,$:1}));
const range=interval(D,r);ok(range[0]>9,"A>=10 contradicts D<=9");caseCertificates.push({A:[10,13],E,D,range,contradiction:"D>=11 and D<=9"});
}
for(const av of[7,8]){
const r={afterA:[0,1],afterE:[0,1]},kA=quotient("A"+av+".lower",C(av+1),r,0),bA=quotient("A"+av+".back",add(C(av),V("afterA")),r,0);
const E=identity("A"+av+".E",sub(add(C(av+3),bA),scale(kA,10)),C(av+3));
const kE=quotient("A"+av+".E.lower",E,r,1),bE=quotient("A"+av+".E.back",add(E,V("afterE")),r,1);
const D=identity("A"+av+".D",sub(add(E,C(7),bE),scale(kE,10)),C(av+1));
caseCertificates.push({A:av,E,D,kA,bA,kE,bE,afterD:av===8?0:"free_bit"});
}
{
const r={bA:[0,1],afterE:[0,1]},kA=quotient("A9.lower",C(10),r,1);
const E=identity("A9.E",sub(add(C(12),V("bA")),scale(kA,10)),clean({$:2,bA:1}));
const kE=quotient("A9.E.lower",E,r,0),bE=quotient("A9.E.back",add(E,V("afterE")),r,0);
const D=identity("A9.D",sub(add(E,C(7),bE),scale(kE,10)),clean({$:9,bA:1}));
identity("A9 D<=9 forces bA=0",sub(C(9),D),scale(V("bA"),-1));
eq(interval(C(2),{}),[2,2],"A9 E=2 when bA=0");
identity("A9 afterA=0",form(ast("9+afterA≤9")),scale(V("afterA"),-1));
caseCertificates.push({A:9,E:C(2),D:C(9),kA,bA:C(0),kE,bE,afterA:0,afterD:0});
}
identity("D9 afterD=0",form(ast("9+afterD≤9")),scale(V("afterD"),-1));
{
const r={A:[7,9],bF:[0,1],afterF:[0,1]},F=identity("kF0 candidate",sub(add(V("A"),scale(V("bF"),-1)),C(3)),clean({A:1,bF:-1,$:-3}));
const bF=quotient("kF0 forces bF0",add(F,V("afterF")),r,0);
identity("low F=A-3",sub(add(V("A"),scale(bF,-1)),C(3)),clean({A:1,$:-3}));
}
{
const bF=quotient("kF1 forces bF1",add(V("F"),V("afterF")),{F:[10,18],afterF:[0,1]},1);
identity("high F=A+6",sub(add(V("A"),C(7)),bF),clean({A:1,$:6}));
}
const sixRows=[{F:4,A:7,E:10,D:8,kF:0,bF:0,kA:0,bA:0,kE:1,bE:1},{F:13,A:7,E:10,D:8,kF:1,bF:1,kA:0,bA:0,kE:1,bE:1},{F:5,A:8,E:11,D:9,kF:0,bF:0,kA:0,bA:0,kE:1,bE:1},{F:14,A:8,E:11,D:9,kF:1,bF:1,kA:0,bA:0,kE:1,bE:1},{F:6,A:9,E:2,D:9,kF:0,bF:0,kA:1,bA:0,kE:0,bE:0},{F:15,A:9,E:2,D:9,kF:1,bF:1,kA:1,bA:0,kE:0,bE:0}];
for(let j=0;j<sixRows.length;j++){const z=sixRows[j];eq(z.F,z.kF===0?z.A-3:z.A+6,"correlated F row "+j);eq(z.A+10*z.kF,z.F+3+z.bF,"first identity row "+j);eq(z.E+10*z.kA,z.A+3+z.bA,"second identity row "+j);eq(z.D+10*z.kE,z.E+7+z.bE,"third identity row "+j);}
const findings=["Full22 public arguments retain all four admissible widths, three grow premises, three SAME local maps, previous3/12/7 and reflectedDzero.","Three helper bodies are literal from the already reviewed b13f source; ten calls/56 operands and all22 imported-audit operands checked.","Previous column quotients give incoming lower0/1/0 and previous reflected0/1/0.","A<=13 is an affine consequence of the F lower equation and reflected-bit bound, not an added premise.","The disjoint A intervals0..6 and10..13 force D>=10 or D>=11 and contradict reflectedDzero.","A7/8/9 yield correlated E10/11/2,D8/9/9; the A9 reflected carry and following reflectedA are forced zero.","Each A branch splits by F lower carry into F=A-3 with reflectedFzero or F=A+6 with reflectedFone.","D9 forces the following reflectedDzero; other following bits remain unfixed.","All returned coefficients and carry fields are checked against source type and constructor order.","The interval certificates apply to unbounded natural coefficients subject to the stated column equations; no orbit enumeration.","No source or audit correction, new actual premise, following S guard, native execution or global closure is asserted."];
return{schema:"p196-three-twelve-seven-following-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:H.textPin(s),audit:H.textPin(a),checks,check_count:checks.length,findings,finding_count:findings.length,full_arity:22,helper_calls:10,helper_arguments:56,scalar_certificate:{method:"unbounded Nat affine identities, integral quotient intervals and exhaustive symbolic interval split; no orbit enumeration",quotients:steps,identities,coverage,cases:caseCertificates,six_correlated_rows:sixRows},source_edits:0,audit_edits:0,native:0,old_proof_replays:0};
