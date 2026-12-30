const{H,U,tree,flatten,canon,terms,gs,bareDecl,form,ast,plus,scale,clean}=new Function(input.raws.utilities+"return{H,U,tree,flatten,canon,terms,gs,bareDecl,form,ast,plus,scale,clean};")();

const checks=[],eq=(a,b,l)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(l);checks.push({label:l,pass:true});},ok=(v,l)=>{if(!v)throw Error(l);checks.push({label:l,pass:true});};
for(const[k,v]of Object.entries(input.raws))eq(H.textPin(v),input.pins[k],"whole "+k);
const s=input.raws.source,a=input.raws.audit,p=input.raws.parent,m=JSON.parse(input.raws.metadata),mod=m.module;
eq(H.textPin(s).git_blob,"4d074a92bc0ef718e8a1d958c028fbea37d5e43c","selected source");eq(H.textPin(a).git_blob,"e244d079c6601a7a072e940a45e49cf14047c932","selected audit");eq(H.textPin(p).git_blob,"08606b22bcc6b8abf32630e6d72cfc4d5fbd8629","literal helper parent");
for(const n of["back_bit","nongrowing_balance","growing_balance","column_constraints"])eq(bareDecl(s,n),bareDecl(p,n),"literal helper "+n);
const names=["four_nongrowing_five_six_fourteen_fifteen_profiles","growing_nine_mixed_small_profile"],arities=[23,13],sigs=names.map(n=>U.signature(s,n)),bodies=names.map(n=>bareDecl(s,n));
const old23=U.signature(p,"four_nongrowing_two_three_eleven_twelve_profiles"),old13=U.signature(p,"growing_nine_mixed_five_six_profile");
eq(sigs[0].binderText,old23.binderText.replace("backCarry j W i=1","backCarry j W i=0").replace("f i=2 ∨ f i=3 ∨ f i=11 ∨ f i=12","f i=5 ∨ f i=6 ∨ f i=14 ∨ f i=15"),"all full23 binders with exact two intended changes");
eq(sigs[1].binderText,old13.binderText.replace("hChoices : k i=5 ∨ k i=6","hSmall : k i≤8"),"all full13 binders with exact weaker last premise");
for(let n=0;n<2;n++){const sig=sigs[n],audit=U.signature(a,"audit_"+names[n]);eq(sig.names.length,arities[n],"full arity "+n);eq(sig.source_type,audit.source_type,"full imported type "+n);eq(sig.source_type,m.endpoints[n].complete_type,"metadata type "+n);const mark="  exact "+mod+"."+names[n],i=a.indexOf(mark);ok(i>=0,"audit call "+n);eq(terms(a.slice(i+mark.length,a.indexOf("\n\n#print",i))),sig.names,"all audit arguments "+n);}
function ors(t){return t.op==="or"?[...ors(t.l),...ors(t.r)]:[t.raw];}
const top=flatten(tree(sigs[0].returnType)),commons=["carry k (i+1)=0","carry j (i+1)=0","carry c (i+1)=0","carry b (i+1)=1","k i=1"];eq(top.length,6,"five common plus rows");commons.forEach((v,j)=>eq(canon(top[j]),canon(v),"common "+j));
const expectedRows=[[5,3,6,12,0,0,0,0],[6,3,6,12,0,0,0,1],[14,4,8,16,1,0,0,1],[15,4,8,17,1,0,1,0]],rows=ors(tree(top[5]));eq(rows.length,4,"four correlated rows");
rows.forEach((r,j)=>{const fields=flatten(tree(r)),v=expectedRows[j],wanted=["f i="+v[0],"j i="+v[1],"c i="+v[2],"b i="+v[3],...["k","j","c","b"].map((q,k)=>"backCarry "+q+" W (i+1)="+v[k+4])];eq(fields.length,8,"eight correlated fields "+j);wanted.forEach((w,k)=>eq(canon(fields[k]),canon(w),"row "+j+"."+k));});
eq(flatten(tree(sigs[1].returnType)).map(x=>canon(x)),["m i=k i+10","carry m (i+1)=1"].map(x=>canon(x)),"complete generalized mixed result");
ok(!s.includes("GrowingMatchedOneEleven"),"no incompatible matched-phase import");

const calls=[
[0,"hKC","column_constraints",["k","W","i","hk","hi"]],
[0,"hJCst","column_constraints",["j","W","i","hj","hi"]],
[0,"hCC","column_constraints",["c","W","i","hc","hi"]],
[0,"hBC","column_constraints",["b","W","i","hb","hi"]],
[0,"eKJ","nongrowing_balance",["k","W","i","hk","hi","hKNG"]],
[0,"eJC","nongrowing_balance",["j","W","i","hj","hi","hJNG"]],
[0,"eCB","nongrowing_balance",["c","W","i","hc","hi","hCNG"]],
[0,"eBF","nongrowing_balance",["b","W","i","hb","hi","hBNG"]],
[1,"hMC","column_constraints",["m","N","i","hm","hRoom.2"]],
[1,"hBalance","growing_balance",["m","N","i","hm","hRoom.1","hRoom.2","hGrow"]]];
let count=0;for(const[n,out,fn,wanted]of calls){const body=bodies[n],mark="  have "+out+" := "+fn+" ",i=body.indexOf(mark);ok(i>=0,"call "+out);const got=terms(body.slice(i+mark.length,body.indexOf("\n",i)));eq(got.length,U.signature(s,fn).names.length,"arity "+out);got.forEach((v,j)=>eq(v,wanted[j],"operand "+out+"."+j));count+=got.length;}eq(count,56,"all56 helper arguments");
for(const text of["obtain ⟨hKL,hJL,hCL,hBL⟩ := hLower","obtain ⟨hKB,hJB,hCBk,hBB⟩ := hBack","rw [hKJ,hKL,hKB] at eKJ","rw [hJC,hJL,hJB,hJNextLow] at eJC","rw [hCB,hCL,hCBk,hCNextLow] at eCB","rw [hBF,hBL,hBB,hBNextLow] at eBF"])ok(bodies[0].includes(text),"exact rewritten frame "+text);
for(const[n,t]of[["hJNextLow","carry j (i+1)=0"],["hCNextLow","carry c (i+1)=0"],["hBLo","9≤b i"],["hBNextLow","carry b (i+1)=1"],["hKNine","k i=9"],["hKNextBack","backCarry k W (i+1)=0"],["hJNine","j i=9"],["hJNextBack","backCarry j W (i+1)=0"],["hCEighteen","c i=18"],["hKOne","k i=1"]])ok(bodies[0].includes("have "+n+" : "+t+" := by omega"),"derived scalar "+n);
ok(bodies[0].includes("by_cases hZero : carry k (i+1)=0"),"explicit K-next-one exclusion");
const combined="f i+11=16*k i+8*backCarry k W (i+1)+4*backCarry j W (i+1)+2*backCarry c W (i+1)+backCarry b W (i+1)";ok(bodies[0].replace(/\s/g,"").includes(combined.replace(/\s/g,"")),"exact combined identity source");
ok(bodies[0].includes("refine ⟨hKNextLow,hJNextLow,hCNextLow,hBNextLow,hKOne,?_⟩"),"five common constructors");
for(const text of["Or.inl ⟨hFive","Or.inr (Or.inl ⟨hSix","Or.inr (Or.inr (Or.inl ⟨hFourteen","Or.inr (Or.inr (Or.inr ⟨hFifteen"])ok(bodies[0].includes(text),"four branch constructors "+text);
ok(bodies[1].includes("rw [hMK,hPrevious,hLower,hPreviousBack,hBack] at hBalance"),"mixed exact grow rewrite");ok(bodies[1].includes("have hMLo : 9≤m i := by omega"),"mixed reflected-one lower");ok(bodies[1].includes("have hNextLow : carry m (i+1)=1 := by omega"),"mixed next lower one");ok(bodies[1].includes("exact ⟨by omega,hNextLow⟩"),"mixed equality constructor");
eq(canon(U.signature(s,"nongrowing_balance").returnType),canon("nextColumns q L i+10*(carry q (i+1)+backCarry q L i)=2*q i+carry q i+backCarry q L (i+1)"),"NG helper formula");eq(canon(U.signature(s,"growing_balance").returnType),canon("nextColumns q L i+10*(carry q (i+1)+backCarry q L (i-1))=q i+q (i-1)+carry q i+backCarry q L i"),"growing helper formula");
for(const[label,raw]of[["source",s],["audit",a]]){ok(!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(raw.replace(/\/-[\s\S]*?-\//g,"")),"no holes "+label);eq([...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),names.map(n=>mod+"."+n),"exact full queries "+label);}
eq([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),names,"two public endpoints");eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"],"Foundation-only source");eq([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[mod],"audit import");

const C=n=>clean({$:n}),V=n=>({[n]:1}),add=(...xs)=>xs.reduce(plus,{}),sub=(a,b)=>plus(a,scale(b,-1)),identities=[],quotients=[];
function interval(p,rs){let lo=p.$||0,hi=lo;for(const[k,v]of Object.entries(p)){if(k==="$")continue;const r=rs[k];if(!r)throw Error("unbound "+k);lo+=v*(v<0?r[1]:r[0]);hi+=v*(v<0?r[0]:r[1]);}return[lo,hi];}
function ident(label,p,q){eq(p,q,"identity "+label);identities.push({label,left:p,right:q});return p;}
function quotient(label,p,rs,n,width=10){const z=interval(p,rs),got=[Math.max(0,Math.ceil((z[0]-(width-1))/width)),Math.floor(z[1]/width)];eq(got,[n,n],"quotient "+label);quotients.push({label,numerator:p,ranges:rs,interval:z,width,result:n});return C(n);}
for(const q of["K","J","C"])ident(q+"<=9 from reflected0",add(form(ast(q+"+after"+q+"≤9")),V("after"+q)),form(ast(q+"≤9")));
quotient("J next lower0",V("J"),{J:[0,9]},0);quotient("C next lower0",V("C"),{C:[0,9]},0);
ident("B>=9 from reflected1",add(form(ast("10≤B+afterB")),form(ast("afterB≤1"))),form(ast("9≤B")));quotient("B next lower1",add(V("B"),C(1)),{B:[9,18]},1);
ident("K next lower1 forces K>=9",form(ast("10≤K+1")),form(ast("9≤K")));
ident("K9 reflected0 forces afterK0",form(ast("9+x≤9")),scale(V("x"),-1));
const Jnine=ident("K-next1 J9",sub(add(C(18),C(1)),C(10)),C(9));
ident("J9 reflected0 forces afterJ0",form(ast("9+y≤9")),scale(V("y"),-1));
const Cbad=ident("K-next1 C18",scale(Jnine,2),C(18));ok(Cbad.$>9,"K-next1 contradicts C<=9");
const J=ident("J polynomial",add(scale(V("K"),2),C(1),V("x")),clean({K:2,$:1,x:1}));
const CC=ident("C polynomial",add(scale(J,2),V("y")),clean({K:4,$:2,x:2,y:1}));
const B=ident("B polynomial",add(scale(CC,2),V("z")),clean({K:8,$:4,x:4,y:2,z:1}));
const F=ident("F polynomial",sub(add(scale(B,2),C(1),V("w")),C(20)),clean({K:16,$:-11,x:8,y:4,z:2,w:1}));
const bits=clean({x:8,y:4,z:2,w:1});ident("combined positive identity",add(F,C(11)),add(scale(V("K"),16),bits));
const br=interval(bits,{x:[0,1],y:[0,1],z:[0,1],w:[0,1]});eq(br,[0,15],"weighted bit interval");
const lowerK=Math.ceil((5+11-br[1])/16),upperK=Math.floor((15+11-br[0])/16);eq([lowerK,upperK],[1,1],"K1 by exact integral bounds");
const rowCertificates=[];
for(let j=0;j<expectedRows.length;j++){const row=expectedRows[j],f=row[0],wanted=row.slice(4),weights=[8,4,2,1];let residue=f-5;const decoded=[];for(let b=0;b<4;b++){const weight=weights[b],bit=Math.floor(residue/weight);quotient("F"+f+" bit"+b,C(residue),{},bit,weight);ok(bit===0||bit===1,"binary decoded "+j+"."+b);decoded.push(bit);residue-=weight*bit;}eq(residue,0,"zero final residue "+j);eq(decoded,wanted,"exact following bits "+j);const[x,y,z,w]=decoded,Jv=3+x,Cv=2*Jv+y,Bv=2*Cv+z,Fv=2*Bv+1+w-20;eq([Fv,Jv,Cv,Bv],row.slice(0,4),"all correlated coefficients "+j);rowCertificates.push({F:f,K:1,J:Jv,C:Cv,B:Bv,following_reflected:decoded,following_lower:[0,0,0,1]});}
ident("mixed M>=9",add(form(ast("10≤M+afterM")),form(ast("afterM≤1"))),form(ast("9≤M")));
const M=ident("mixed balance polynomial",sub(add(V("K"),scale(add(V("n"),C(1)),10)),C(10)),clean({K:1,n:10}));
const mixedBounds=[9-8,18-0];eq([Math.ceil(mixedBounds[0]/10),Math.floor(mixedBounds[1]/10)],[1,1],"mixed following lower1 from exact multiple");
ident("mixed result with n1",add(V("K"),C(10)),clean({K:1,$:10}));
const findings=["Full23 changes only the intended reflectedJ premise and four F alternatives relative to the retained full23 context; all widths/maps/lower carries remain exact.","Full13 retains the unequal current-lower0/previous-reflected1 phase and weakens K5-or6 to K<=8.","Four helpers are literal08606 and reuse the closed362/18 source review; no old proof replay.","Ten helper calls56 operands and all36 imported-audit operands are exact.","Reflected-zero J/C imply their following lower carries0; reflected-one B with current lower1 forces following lower1.","K following lower1 would give K9,J9,C18, contradicting current reflectedCzero.","The four SAME nongrowing balances give F+11=16K+8x+4y+2z+w.","F in5..15 and weighted bits0..15 force K1 through exact integral lower/upper bounds.","The four specified F residues0,1,9,10 uniquely determine all four following reflected bits and correlated current rows.","The mixed small-output theorem follows from M>=9,K<=8 and M=K+10n, forcing n1; the following reflectedM bit remains free.","No following guard, actual196 occurrence, hidden F admissibility, native execution or global closure is asserted."];
return{schema:"p196-D3-upstream-four-and-mixed-small-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:H.textPin(s),audit:H.textPin(a),checks,check_count:checks.length,findings,finding_count:findings.length,full_arities:[23,13],helper_calls:10,helper_arguments:56,audit_arguments:36,scalar_certificates:{identities,quotients,weighted_bit_range:br,K_bounds:[lowerK,upperK],rows:rowCertificates,mixed_exact_multiple_bounds:mixedBounds,method:"unbounded Nat affine identities, exact integer intervals and the four supplied disjuncts; no orbit enumeration"},source_edits:0,audit_edits:0,native:0,old_proof_replays:0};
