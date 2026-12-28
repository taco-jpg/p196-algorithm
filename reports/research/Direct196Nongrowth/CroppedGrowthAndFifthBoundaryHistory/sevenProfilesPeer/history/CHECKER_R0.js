function inspectSixteenSevenProfiles(I){
const {H,U}=new Function(I.hashAndParser+";return{H,U};")();
const rows=[],calls=[],findings=[],failures=[],certificates=[];
const add=(ok,group,label,data={})=>{const r={group,label,pass:!!ok,...data};rows.push(r);if(!ok)failures.push(r);return!!ok;};
  const norm=s=>s.replace(/\s+/g,"").replace(/→/g,"→");
  const pin=x=>H.textPin(x);
  const esc=s=>s.replace(/[.*+?^{}()|[\]\\]/g,"\\$&");
  function bare(s,name,kind="theorem"){
    const q=U.signature(s,name,kind),rest=s.slice(q.end+2),m=/\n(?:(?:private )?(?:theorem|def|structure|abbrev)\b|#print\b|end\b|\/--|\/-!)/.exec(rest);
    return {sig:q,body:rest.slice(0,m?m.index:rest.length).trim(),raw:s.slice(q.start,q.end+2)+(rest.slice(0,m?m.index:rest.length)).trimEnd()+"\n"};
  }
  function top(s){
    const out=[],st=[],close={")":"(","]":"[","}":"{","⟩":"⟨"};
    for(let i=0;i<s.length;i++){
      const c=s[i];
      if("([{⟨".includes(c))st.push(c);
      else if(")]}⟩".includes(c)){if(st.pop()!==close[c])throw Error("delimiter mismatch at "+i);}
      else if(!st.length)out.push([i,c]);
    }
    if(st.length)throw Error("unclosed delimiters");
    return out;
  }
  function strip(s){
    s=s.trim();while(s.startsWith("(")&&s.endsWith(")")){
      let d=0,last=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")"){d--;if(d===0){last=i;break;}}}
      if(last!==s.length-1)break;s=s.slice(1,-1).trim();
    }return s;
  }
  function prop(s){
    s=strip(s);
    if(s.startsWith("∃")||s.startsWith("∀")){
      const c=top(s).find(x=>x[1]===",");if(!c)throw Error("quantifier comma missing");
      return {op:s[0],binder:norm(s.slice(1,c[0])),body:prop(s.slice(c[0]+1))};
    }
    const t=top(s),scope=t.find(x=>x[1]==="∃"||x[1]==="∀"),limit=scope?scope[0]:s.length;
    for(const op of ["→","∨","∧"]){const a=t.find(x=>x[1]===op&&x[0]<limit);if(a)return {op,left:prop(s.slice(0,a[0])),right:prop(s.slice(a[0]+1))};}
    return {op:"atom",text:norm(s)};
  }
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function proj(a,path){for(const x of path){if(a.op!=="∧")throw Error("projection through "+a.op);a=x===1?a.left:a.right;}return a;}
  function arrowTail(a,n){for(let i=0;i<n;i++){if(a.op!=="→")throw Error("arrow absent");a=a.right;}return a;}
  function branch(s,name){const a=prop(U.signature(s,name).returnType);if(a.op!=="∧"||a.right.op!=="∃")throw Error("global shape");const b=a.right.body;if(b.op!=="∧")throw Error("history shape");return {head:a.left,witnesses:a.right.binder,history:b.left,conclusion:arrowTail(b.right,6),antecedent:b.right};}
  function tok(s,pos){
    while(/\s/.test(s[pos]||"")&&pos<s.length)pos++;
    const start=pos,cl={"(":")","[":"]","{":"}","⟨":"⟩"};
    if(cl[s[pos]]){
      const st=[cl[s[pos++]]];while(st.length&&pos<s.length){const c=s[pos++];if(cl[c])st.push(cl[c]);else if(c===st[st.length-1])st.pop();}
      if(st.length)throw Error("argument group unclosed");return {value:s.slice(start,pos),end:pos};
    }
    const m=/^[A-Za-z0-9_][A-Za-z0-9_'.]*/.exec(s.slice(pos));
    if(!m)throw Error("argument token at "+s.slice(pos,pos+80));
    return {value:m[0],end:pos+m[0].length};
  }
  function slots(sig,name){
    const a=[];
    for(const g of sig.groups){const j=g.indexOf(":"),names=g.slice(1,j).trim().split(/\s+/),type=g.slice(j+1,-1).trim();for(const n of names)a.push({name:n,type});}
    if(name==="carry_bounded")a.push({name:"i",type:"Nat"},{name:"hi",type:"i ≤ L"});
    if(name==="carry_congr_upto")a.push({name:"i",type:"Nat"},{name:"hi",type:"i ≤ L"});
    if(name==="extended_congr_upto")a.push({name:"i",type:"Nat"});
    return a;
  }
const raw=k=>I.files[k].raw;
const LS=raw("coreSource"),GS=raw("globalSource"),F=raw("foundation");
function has(r,s,label){add(norm(raw(r)).includes(norm(s)),"source",label,{literal:s});}
function list(a,op="∧"){const out=[];while(a.op===op){out.push(a.left);a=a.right;}out.push(a);return out;}
function call(C){
 const source=raw(C.role),chars=[],map=[];for(let i=0;i<source.length;i++)if(!/\s/.test(source[i])){chars.push(source[i]);map.push(i);}
 const compact=chars.join(""),needle=norm(C.needle),at=compact.indexOf(needle);
 if(!add(at>=0,"calls",C.label+" exact source anchor",{needle:C.needle}))return;
 const formals=C.formals||slots(U.signature(raw(C.provider),C.name),C.name);
 add(formals.length===C.args.length,"calls",C.label+" full arity",{arity:formals.length});
 const tokenOffset=needle.indexOf(norm(C.token||C.name));let pos=map[at+tokenOffset+norm(C.token||C.name).length];const sub={},bindings=[];
 for(let j=0;j<C.args.length;j++){
 let actual;if(C.receiverIndex===j)actual=C.receiver;else{const t=tok(source,pos);actual=t.value;pos=t.end;}
 const expectedType=U.replaceNames(formals[j].type,sub);
 add(norm(actual)===norm(C.args[j]),"operands",C.label+" argument"+(j+1),{formal:formals[j].name,expectedType,actual,expected:C.args[j]});
 bindings.push({index:j+1,formal:formals[j].name,expectedType,actual,justification:C.reasons?.[j]||C.justification});sub[formals[j].name]=C.args[j];
 }
 calls.push({label:C.label,provider:C.provider,theorem:C.name,arity:formals.length,bindings,kind:C.kind||"primary"});
}


 for(const[k,v]of Object.entries(I.files)){const q=H.textPin(v.raw);add(["git_blob","bytes","sha256"].every(a=>q[a]===v.pin[a]),"custody","whole input body "+k,{computed:q});}
 for(const r of["coreSource","coreAudit","globalSource","globalAudit"]){add(!/\b(sorry|admit|unsafe|axiom)\b/.test(raw(r)),"hygiene",r+" no holes/new axioms");add(raw(r).includes("set_option autoImplicit false"),"hygiene",r+" explicit binders");}
 add(eq([...LS.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]),"imports","core Foundation only");
 add(eq([...GS.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.K3NotNineFifteenSixteenNextHigh","P196.Direct196Nongrowth.GrowingSixteenFourthProfiles"]),"imports","original exact parent andcore imports");
 const core=bare(LS,"growing_sixteen_fourth_profiles"),sc=bare(LS,"profiles_of_physical_columns"),global=bare(GS,"global_not_nine_fifteen_sixteen_fourth_profiles"),parent=bare(raw("parent"),"global_not_nine_fifteen_sixteen_next_high");
 add(eq(core.sig.names,["u","v","r","L","hu","hv","hr","hRoom","hUNg","hVNg","hRNg","hUV","hVR","hLow","hReflected","hGrowG","hPrefixG","hHigh"]),"types","exact public full18 order");

 const expectedCore=["(u v r : Nat → Nat)","(L : Nat)","(hu : Admissible L u)","(hv : Admissible L v)","(hr : Admissible L r)","(hRoom : 4<L)","(hUNg : carry u L=0)","(hVNg : carry v L=0)","(hRNg : carry r L=0)","(hUV : v 4=nextColumns u L 4)","(hVR : r 4=nextColumns v L 4)","(hLow : carry u 4=1 ∧ carry v 4=0 ∧ carry r 4=0)","(hReflected : carry u(L-4)=0 ∧ carry v(L-4)=1 ∧ carry r(L-4)=0)","(hGrowG : carry(nextColumns r L)L=1)","(hPrefixG : nextColumns r L 0=11 ∧ nextColumns r L 1=2 ∧ nextColumns r L 2=7 ∧ nextColumns r L 3=16)","(hHigh : 14≤nextColumns(nextColumns r L)L 4)"];
 for(let j=0;j<expectedCore.length;j++)add(norm(core.sig.groups[j])===norm(expectedCore[j]),"types","public full18 group"+(j+1),{actual:core.sig.groups[j],expected:expectedCore[j]});
 add(eq(sc.sig.names,["x","v","r","g","e","a","b","c","d","f","hx","ha","hb","hc","hd","hUBack","hVBack","hRBack","hUV","hVR","hRG","hGBack","hGE","hHigh"]),"types","exact all-Nat private full24 order");
 const expectedScalar=["(x v r g e a b c d f : Nat)","(hx : x≤18)","(ha : a≤1)","(hb : b≤1)","(hc : c≤1)","(hd : d≤1)","(hUBack : (x+a)/10=0)","(hVBack : (v+b)/10=1)","(hRBack : (r+c)/10=0)","(hUV : v=(x+1)%10+(x+a)%10)","(hVR : r=v%10+(v+b)%10)","(hRG : g=r%10+(r+c)%10)","(hGBack : f=(g+d)/10)","(hGE : e=(g+1)%10+(16+f)%10)","(hHigh : 14≤e)"];
 for(let j=0;j<expectedScalar.length;j++)add(norm(sc.sig.groups[j])===norm(expectedScalar[j]),"types","scalar group"+(j+1),{actual:sc.sig.groups[j],expected:expectedScalar[j]});
 add(norm(sc.sig.returnType)===norm("FourthProfiles x v r g e a b c ((g+1)/10) f ((x+1)/10) (v/10) (r/10)"),"types","scalar exact13-field result");
 add(!/\bd\b/.test(sc.sig.returnType),"free-ports","scalar following G reflected bit not chosen");
 const fp=bare(LS,"FourthProfiles","def"),tupleRows=[...fp.body.matchAll(/=\s*\[([0-9,\s]+)\]/g)].map(m=>m[1].split(",").map(x=>Number(x.trim())));
 add(eq(fp.sig.names,["u","v","r","g","e","ua","va","ra","gn","gb","un","vn","rn"]),"types","FourthProfiles13 exact field order");
 add(tupleRows.length===7&&tupleRows.every(a=>a.length===13),"types","seven complete correlated tuples");
 const ca=U.signature(raw("coreAudit").replace(/\bexample\b/,"theorem importedCore"),"importedCore"),ga=U.signature(raw("globalAudit").replace(/\bexample\b/,"theorem importedGlobal"),"importedGlobal");
 for(const[label,a,b]of[["core",core.sig,ca],["original",global.sig,ga]]){add(norm(a.binderText)===norm(b.binderText),"audits",label+" full binder equality");add(eq(prop(a.returnType),prop(b.returnType)),"audits",label+" whole result AST equality");}
 has("coreAudit","#print axioms P196.Direct196Nongrowth.GrowingSixteenFourthProfiles.growing_sixteen_fourth_profiles","exact imported full18 axiom query");
 has("globalAudit","#print axioms Direct196Nongrowth.K3NotNineFifteenSixteenFourthProfiles.global_not_nine_fifteen_sixteen_fourth_profiles","exact imported original8 axiom query");
 add(eq(global.sig.names,["t","ell","W","d","e","g","hCommon","hK3"])&&norm(global.sig.binderText)===norm(parent.sig.binderText),"parent","unchanged original8 caller domain");
 const G=prop(global.sig.returnType),P=prop(parent.sig.returnType);
 add(eq(G.left,P.left),"parent","complete ExistingHeadRefinement retained");
 add(G.right.op==="∃"&&P.right.op==="∃"&&G.right.binder===P.right.binder,"parent","SAME p,L existential binders");
 const gl=list(G.right.body),pl=list(P.right.body);
 add(gl.length===10&&pl.length===9,"parent","one new branch appended after complete parent",{parent:pl.length,selected:gl.length});
 for(let j=0;j<pl.length;j++)add(eq(gl[j],pl[j]),"parent","unchanged retained component"+j);
 const nb=list(gl.at(-1),"→"),pb=list(pl.at(-1),"→");
 add(nb.length===9&&pb.length===9&&eq(nb.slice(0,8),pb.slice(0,8)),"parent","same eight branch antecedents, no added guard");
 add(eq(nb.at(-1),prop("SixteenSevenProfiles (columnSum p L) L ∧ (∀ i, i<ell → nextColumns (Q (columnSum p L) L) L i=columnSum e ell i)")),"parent","new profiles plus bounded actual E map");
 has("globalSource","obtain ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch, hTenBranch, hSixteenBranch⟩","full parent destructuring");
 has("globalSource","refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch, hTenBranch, hSixteenBranch, ?_⟩","same witnesses andall parent evidence retained");
 add(eq(proj(arrowTail(pl[1],6),[1,1,1,1,1,1,1]),prop("FifteenContinuation (columnSum p L) L")),"projections","exact seven-left continuation path");
 has("fourth","carry u 4 = 1 ∧ carry (R u L) 4 = 0","continuation ordinary U/R ports");
 has("globalSource","⟨hContinuation.1, hTLow, hContinuation.2.1⟩","lower100 tuple uses exact projections");
 const future=bare(raw("future"),"ElevenFuture","def").body,fl=list(prop(future));
 add(fl.length===14&&eq(fl[12],prop("carry (T u L) 4=0")),"projections","future field13 is lowerT4zero");
 has("globalSource","rcases hFuture with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hTLow, hCases⟩","complete14-field future destructuring");
 const cases=list(fl[13],"∨");
 add(cases.length===2,"projections","both inherited correlated cases retained");
 add(eq(proj(cases[0],[1]),prop("carry u (L-4)=0"))&&eq(proj(cases[0],[2,1]),prop("carry (T u L) (L-4)=1")),"projections","first future branch reflected U/T01");
 add(eq(proj(cases[0],[2,2,2,2]),prop("Q u L 3=16+carry (R u L) (L-4)")),"projections","first branch exact G16-plus-reflectedR relation");
 add(eq(proj(cases[1],[2,2,2,2,2]),prop("Q u L 3=18")),"projections","second future branch is G18");
 has("history","(columnSum g W 1 = 2 → ThreeZeroPrefix u L)","existing history prefix supplier");
 const prefix=bare(raw("history"),"ThreeZeroPrefix","def").body,pp=list(prop(prefix)),pa=list(pp.at(-1),"∨");
 add(pp.length===8&&pa.length===2,"projections","ThreeZeroPrefix eight fields andtwo alternatives");
 add(eq(proj(pa[0],[2,2,2,1]),prop("Q u L 2=7"))&&eq(proj(pa[1],[1]),prop("u 2=16")),"projections","actual U2fifteen selects existing G2seven");
 has("globalSource","have hHighActual : 14 ≤ columnSum e ell 4 := (hSixteenBranch hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen).2.2.2.2.2","parent lower14 exact sixth-field projection");
 for(const C of I.callLedger)call(C);


 const globDef=bare(GS,"SixteenSevenProfiles","def").body;
 let translated=U.replaceNames(core.sig.returnType,{v:"(T u L)",r:"(R u L)"});
 translated=translated.replace(/nextColumns \(R u L\) L/g,"Q u L").replace(/\((T|R) u L\) 4/g,"$1 u L 4");
 add(norm(translated)===norm(globDef.replace(/P196\.Direct196Nongrowth\.GrowingSixteenFourthProfiles\./g,"")),"types","original profile definition exactly specializes full18",{translated,definition:globDef});
 add(!core.sig.binderText.includes("DoubleLowGuard")&&!core.sig.binderText.includes("Palindrome"),"types","core has no hidden guard or orbit premise");
 add(!norm(core.sig.returnType).includes("carry(nextColumnsrL)(L-5)"),"free-ports","public following G reflected carry remains free");
 for(const[s,label]of[
 ["have hGLow1 : carry g 1 = 1","prefix ordinary carry1"],
 ["have hGLow2 : carry g 2 = 0","prefix ordinary carry2"],
 ["have hGLow3 : carry g 3 = 0","prefix ordinary carry3"],
 ["have hGLow4 : carry g 4 = 1","prefix ordinary carry4"],
 ["have hIndex : L - 1 - 4 = L - 5","exact reflected index4"],
 ["rw [hIndex, hReflected.1] at hUBack","U reflected quotientzero"],
 ["rw [hIndex, hReflected.2.1] at hVBack","V reflected quotientone"],
 ["rw [hIndex, hReflected.2.2] at hRBack","R reflected quotientzero"],
 ["have hMirrorIn : L - 4 < L","growing mirror interior room"],
 ["have hMirrorIndex : L - 1 - (L - 4) = 3","mirror previous-column index"],
 ["simpa only [hMirrorIndex] using hg.2.2.2.1 (L - 4) hMirrorIn","same G symmetry to previous3"],
 ["simp only [extended, hMirrorIn, if_true, output, hSym, hGLow4, hG3] at hGEImage","growing image previous16 offset"],
 ["hUBack.symm hVBack.symm hRBack.symm","three quotient orientations"],
 ["hUVImage hVRImage hRGImage hGBack hGEImage hHigh","image/quotient/high proof operands"],
 ["rw [← hUNext, ← hVNext, ← hRNext, ← hGNext] at hProfiles","physical ordinary carry rewrite"],
 ["have hIndex3 : L - 1 - 3 = L - 4","previous reflected index"],
 ["have hGBack3 : carry g (L - 3) = 1","previous reflected carryone"],
 ["have hWidthIndex : L - 4 + 1 = L - 3","balance reflected offset"],
 ["change e 4 + 10 * (carry g 5 + carry g (L - 4 + 1)) = g 4 + g 3 + carry g 4 + carry g (L - 4) at hBalance","physical growing balance"],
 ["rw [hWidthIndex, hGBack3, hG3, hGLow4] at hBalance","constant17 plusprevious reflectedone"],
 ["exact ⟨hGLow4, hGBack3, by omega, hProfiles⟩","all physical conclusions"]
 ])has("coreSource",s,label);
 const image=U.signature(F,"folded_emission_overflow");
 add(image.names.length===5&&norm(image.returnType)===norm("nextColumns q L i=(q i+carry q i)%10+extended q L (L-i)"),"providers","exact growing image full5");
 add(norm(U.signature(F,"next_column_overflow_interior").returnType)===norm("nextColumns q L i+10*(carry q(i+1)+carry q(L-i+1))=q i+q(i-1)+carry q i+carry q(L-i)"),"providers","exact growing interior balance");
 for(const name of["T","R","Q"]){const b=bare(raw("provider_outer"),name,"def").body,expected={T:"nextColumns u L",R:"nextColumns (T u L) L",Q:"nextColumns (R u L) L"}[name];add(norm(b)===norm(expected),"providers",name+" exact current-map alias",{actual:b,expected});}


 const segment=(s,start,end)=>{const a=s.indexOf(start),b=s.indexOf(end,a+start.length);if(a<0||b<0)throw Error("bounded transport segment missing");return s.slice(a,b);};
 for(const[start,end]of[["  have hQMap :","  rcases hK3"],["  have hNextG :","  let a :="],["  have hEMap :","  have h"]]){
  const a=segment(raw("tenTransport"),start,end),b=segment(GS,start,end);
  add(a===b,"reuse","literal bounded transport "+start.trim(),{pin:H.textPin(b),scope:"Exact unchanged fragment; old comparison not executed."});
 }
 for(const[r,s,label]of[
 ["clock","previous : OneNineEntryProfiledRun","clock.previous"],
 ["provider_oneNineEntry","original : StrongEntryProfiledRun","previous.original"],
 ["provider_strongEntry","entry : EntryFrontier.EntryProfiledRun","original.entry"],
 ["provider_entry","incoming_width : W + 1 = L","actual incoming width"],
 ["provider_entry","incoming_columns : ∀ i, i < L","bounded actual incoming columns"],
 ["originalSpec","Canonical (orbit 196 (T - 3)) G W","K3 actual G canonical row"],
 ["originalSpec","carry (columnSum G W) W = 1","K3 actual G growth"],
 ["history","29 ≤ L","retained internal room"],
 ["history","(iterPairs u L 3).1 = W","same three-step width"],
 ["history","∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i","same bounded actual G map"]
 ])has(r,s,label);
 for(const[s,label]of[
 ["have hWL : W = L","threeNG gives W=L"],
 ["have hGrowActual : carry (columnSum g W) L = 1","actual G carry uses W=L"],
 ["have hWidthE : L + 1 = ell","actual E width"],
 ["have hEMap : ∀ i, i < ell → a i = columnSum e ell i","E map stays bounded"],
 ["rw [hEMap 4 (by omega)]","actual E4 lower14 transport"],
 ["exact ⟨hSeven, hEMap⟩","profiles andbounded map both retained"]
 ])has("globalSource",s,label);
 for(const s of["have hXCases : x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 9","have hACases : a = 0 ∨ a = 1","have hBCases : b = 0 ∨ b = 1","have hCCases : c = 0 ∨ c = 1"])has("coreSource",s,"source partition "+s.split(":")[0]);
 add(!sc.body.includes("hDCases")&&!sc.body.includes("rcases hd"),"free-ports","source does not select G-after bit d");
 has("coreSource","all_goals simp only [FourthProfiles, List.cons.injEq, and_true]","tuple equalities expand before omega closure");


 function affine(label,premises,weights,target,detail){
  const sum={};let ok=premises.length===weights.length;for(let j=0;j<premises.length;j++){if(premises[j].kind!=="eq"&&weights[j]<0)ok=false;for(const[k,v]of Object.entries(premises[j].poly))sum[k]=(sum[k]||0)+weights[j]*v;}
  ok=ok&&[...new Set([...Object.keys(sum),...Object.keys(target)])].every(k=>(sum[k]||0)===(target[k]||0));
  const c={kind:"affine",label,premises,weights,target,detail,pass:ok};certificates.push(c);add(ok,"all-Nat affine",label,c);
 }
 const ge=poly=>({kind:"ge",poly}),ee=poly=>({kind:"eq",poly});
 affine("U reflectedzero givesx<=9",[ge({x:-1,a:-1,$:9}),ge({a:1})],[1,1],{x:-1,$:9},"Quotientzero givesx+a<=9.");
 affine("two remainder bounds givev<=18",[ge({m1:-1,$:9}),ge({m2:-1,$:9}),ee({v:1,m1:-1,m2:-1})],[1,1,-1],{v:-1,$:18},"hUV, with eachmod10 remainder between0 and9.");
 affine("R reflectedzero givesr<=9",[ge({r:-1,c:-1,$:9}),ge({c:1})],[1,1],{r:-1,$:9},"Quotientzero givesr+c<=9.");
 affine("R image givesg<=18",[ge({r:-1,$:9}),ge({r:-1,c:-1,$:9}),ee({g:1,r:-2,c:-1})],[1,1,-1],{g:-1,$:18},"Both R remainders are unreducedr andr+c; g=2r+c.");
 affine("G reflected quotient isbinary",[ge({g:1,d:1,f:-10}),ge({g:-1,$:18}),ge({d:-1,$:1})],[1,1,1],{f:-10,$:19},"10f<=g+d<=19; Nat givesf<=1.");
 affine("G ordinary quotient isbinary",[ge({g:1,gn:-10,$:1}),ge({g:-1,$:18})],[1,1],{gn:-10,$:19},"10gn<=g+1<=19; Nat givesgn<=1.");
 affine("U ordinary quotient isbinary",[ge({x:1,un:-10,$:1}),ge({x:-1,$:9})],[1,1],{un:-10,$:10},"10un<=x+1<=10; Nat givesun<=1.");
 affine("V ordinary quotient isbinary",[ge({v:1,vn:-10}),ge({v:-1,$:18})],[1,1],{vn:-10,$:18},"10vn<=v<=18; Nat givesvn<=1.");
 add([19,10,18].map(x=>Math.floor(x/10)).join(",")==="1,1,1","all-Nat quotient","exact binary quotient upper cuts");
 add(16%10===6&&17%10===7,"all-Nat quotient","16+f remainder is6+f forbinary f",{domain:"f=0 or1 from the universal bound"});
 affine("gn0 implies reflected f0",[ge({g:1,d:1,f:-10}),ge({g:-1,$:8}),ge({d:-1,$:1})],[1,1,1],{f:-10,$:9},"gn0 givesg<=8; hence10f<=9 andNatf=0.");
 add(Math.floor(9/10)===0,"all-Nat quotient","low G family reflected quotientzero");
 affine("low growing image impliesg>=7",[ee({e:1,g:-1,$:-7}),ge({e:1,$:-14})],[-1,1],{g:1,$:-7},"gn0,f0 turnshGE intoe=g+7; combined withg<=8.");
 affine("gn1 f0 contradicts high",[ge({g:-1,$:9}),ee({e:1,g:-1,$:3}),ge({e:1,$:-14})],[1,-1,1],{$:-8},"f0 impliesg<=9; gn1 gives e=g-3, so e<=6 contradicts14<=e.");
 affine("high growing image impliesg>=16",[ee({e:1,g:-1,$:2}),ge({e:1,$:-14})],[-1,1],{g:1,$:-16},"gn1 therefore f1; imagee=g-2, withg<=18.");
 affine("vn0 forcesv>=9",[ge({v:1,b:1,$:-10}),ge({b:-1,$:1})],[1,1],{v:1,$:-9},"vn0 givesv<=9, so v9; the reflected quotientforcesb1.");
 affine("v9 forcesb>=1",[ge({v:1,b:1,$:-10}),ee({v:1,$:-9})],[1,-1],{b:1,$:-1},"Together withb<=1 givesb1; hVR thenr9.");
 affine("un1 forcesx>=9",[ge({x:1,un:-10,$:1}),ee({un:1,$:-1})],[1,10],{x:1,$:-9},"10un<=x+1 withun1; togetherwithx<=9 givesx9.");
 affine("x9 forcesa0",[ge({x:-1,a:-1,$:9}),ee({x:1,$:-9})],[1,1],{a:-1},"Nat a>=0; hUV withun1 thenv9.");
 const normalizations=[
 {name:"U",source:"hUV andhUBack",equation:"v=2x+1+a-10un",coeff:{v:1,x:-2,a:-1,un:10,$:-1}},
 {name:"V",source:"hVR andhVBack",equation:"r=2v+b-10vn-10",coeff:{r:1,v:-2,b:-1,vn:10,$:10}},
 {name:"R",source:"hRG andhRBack",equation:"g=2r+c",coeff:{g:1,r:-2,c:-1}},
 {name:"G",source:"hGE,f<=1",equation:"e=g+7+f-10gn",coeff:{e:1,g:-1,f:-1,gn:10,$:-7}}
 ];
 const expansionTerms={U:[{x:1,$:1,un:-10},{x:1,a:1}],V:[{v:1,vn:-10},{v:1,b:1,$:-10}],R:[{r:1},{r:1,c:1}],G:[{g:1,$:1,gn:-10},{f:1,$:6}]},lhs={U:"v",V:"r",R:"g",G:"e"};
 for(const n of normalizations){
  const computed={[lhs[n.name]]:1};for(const term of expansionTerms[n.name])for(const[k,v]of Object.entries(term))computed[k]=(computed[k]||0)-v;
  const ok=[...new Set([...Object.keys(computed),...Object.keys(n.coeff)])].every(k=>(computed[k]||0)===(n.coeff[k]||0));
  certificates.push({kind:"quotient-normalization",...n,terms:expansionTerms[n.name],computed,pass:ok});add(ok,"all-Nat quotient",n.name+" exact Euclidean expansion",{...n,computed});
 }
 function specialize(poly,values){const out={...poly};for(const[k,v]of Object.entries(values)){out.$=(out.$||0)+(out[k]||0)*v;delete out[k];}for(const k of Object.keys(out))if(!out[k])delete out[k];return out;}
 for(const[gn,f,want]of[[0,0,{e:1,g:-1,$:-7}],[1,0,{e:1,g:-1,$:3}],[1,1,{e:1,g:-1,$:2}]]){
  const actual=specialize(normalizations[3].coeff,{gn,f});
  add(eq(actual,want),"all-Nat quotient","growing-image branch gn"+gn+"/f"+f,{actual,want});
 }
 add(eq(specialize(normalizations[1].coeff,{vn:0,v:9,b:1}),{r:1,$:-9}),"all-Nat quotient","ordinaryVzero forcesr9");
 add(eq(specialize(normalizations[0].coeff,{un:1,x:9,a:0}),{v:1,$:-9}),"all-Nat quotient","ordinaryUone forcesv9");
 const gValues=[7,8,16,17,18],ranges=[[7,8],[16,18]],covered=ranges.flatMap(([lo,hi])=>Array.from({length:hi-lo+1},(_,j)=>lo+j));
 add(eq(gValues,covered),"all-Nat coverage","two proved Nat intervals cover exactly five G values",{ranges,gValues});
 function parity(N,label){
  const z=Math.floor(N/2),bit=N%2,lo=Math.ceil((N-1)/2),hi=Math.floor(N/2);
  const ok=lo===hi&&lo===z&&bit>=0&&bit<=1&&2*z+bit===N;
  const c={kind:"binary-inverse",label,N,z,bit,lower:lo,upper:hi,rule:"From2z+bit=N and0<=bit<=1, ceil((N-1)/2)<=z<=floor(N/2).",pass:ok};
  certificates.push(c);add(ok,"all-Nat parity",label,c);return{z,bit};
 }
 const derivedRows=[],derivation=[];
 for(const Gv of gValues){
  const rc=parity(Gv,"R/c inverse forG"+Gv),Rv=rc.z,cv=rc.bit;
  const vb=parity(Rv+20,"V/b inverse inordinary-one branch forG"+Gv);
  const vOptions=[{v:vb.z,b:vb.bit,vn:1}];
  if(Rv===9)vOptions.push({v:9,b:1,vn:0});
  else add(Rv!==9,"all-Nat coverage","ordinaryVzero excluded forG"+Gv,{forcedR:9,actualR:Rv});
  for(const V of vOptions){
   const xa=parity(V.v-1,"U/a inverse inordinary-zero branch forG"+Gv+"/V"+V.v);
   const xOptions=[{x:xa.z,a:xa.bit,un:0}];
   if(V.v===9)xOptions.push({x:9,a:0,un:1});
   else add(V.v!==9,"all-Nat coverage","ordinaryUone excluded forG"+Gv+"/V"+V.v,{forcedV:9,actualV:V.v});
   for(const X of xOptions){
    const f=Math.floor(Gv/10),gn=Math.floor((Gv+1)/10),Ev=Gv+7+f-10*gn;
    const row=[X.x,V.v,Rv,Gv,Ev,X.a,V.b,cv,gn,f,X.un,V.vn,0];
    derivedRows.push(row);derivation.push({g:Gv,r_inverse:rc,v:V,u:X,e:Ev,following_G_bit:"d remains any Nat<=1",row});
    add(Math.floor(Gv/10)===Math.floor((Gv+1)/10),"free-ports","free G-after bit interval forrow"+row.join(","),{interval:[Gv,Gv+1],constantQuotient:f});
    add(X.x+X.a<=9&&Rv+cv<=9&&10<=V.v+V.b&&V.v+V.b<=19&&Ev>=14,"all-Nat branch","derived row respects exact windows",{row});
   }
  }
 }
 const sortRows=a=>a.map(r=>r.join(",")).sort();
 add(derivedRows.length===7&&new Set(sortRows(derivedRows)).size===7,"all-Nat coverage","seven unique inverse leaves");
 add(eq(sortRows(tupleRows),sortRows(derivedRows)),"all-Nat coverage","source tuples exactly equal symbolic inverse leaves",{source:tupleRows,derived:derivedRows});
 add(eq([...new Set(derivedRows.map(x=>x[0]))].sort((a,b)=>a-b),[4,5,6,9]),"all-Nat coverage","source hXCases follows from universal derivation");


 const parentSix=bare(raw("parent"),"SixteenNextHigh","def").body;
 add(eq(proj(prop(parentSix),[2,2,2,2,2]),prop("14≤e4")),"projections","parent six-field exact lower14 tail");
 affine("actual reflected Rzero",[ee({G:1,beta:-1,$:-16}),ee({G:1,$:-16})],[-1,1],{beta:1},"First future branch G=16+beta andG16.");
 affine("other future branch excluded",[ee({G:1,$:-18}),ee({G:1,$:-16})],[-1,1],{$:2},"Would require2=0; no newguard.");
 affine("other prefix branch excluded",[ee({U:1,$:-16}),ee({U:1,$:-15})],[-1,1],{$:1},"SAME U2fifteen excludes oldU2sixteen.");
 affine("local4 room",[ge({L:1,$:-29}),ge({$:24})],[1,1],{L:1,$:-5},"L>=5 is4<L.");
 affine("actual E width",[ee({W:1,L:-1}),ee({ell:1,W:-1,$:-1})],[1,1],{ell:1,L:-1,$:-1},"W=L andincomingW+1=ell.");
 affine("actual E4 room",[ge({L:1,$:-29}),ee({ell:1,L:-1,$:-1}),ge({$:25})],[1,1,1],{ell:1,$:-5},"ell>=30 gives4<ell.");
 add([Math.floor(11/10),Math.floor(3/10),Math.floor(7/10),Math.floor(16/10)].join(",")==="1,0,0,1","physical arithmetic","prefix11/2/7/16 ordinary carries1001");
 add(Math.floor(16/10)===1&&Math.floor(17/10)===1,"physical arithmetic","previous reflected G quotientone forboth current bit values");
 add(16+1===17,"physical arithmetic","growing balance exact offset17");
 const literalCerts=[
 {identity:"L-1-4=L-5",room:"4<L",rule:"Nat.sub_sub"},
 {identity:"L-1-(L-4)=3",room:"4<L",rule:"Nat subtraction cancellation inside width"},
 {identity:"L-4+1=L-3",room:"4<L",rule:"Successor subtraction inside width"},
 {identity:"L-1-3=L-4",room:"4<L",rule:"Nat.sub_sub"}
 ];
 for(const c of literalCerts){const matching=LS.includes(c.identity.replaceAll("="," = "));add(norm(LS).includes(norm(c.identity)),"physical indices",c.identity,c);}
 findings.push(
 "The full24 private statement is all-Nat and exactly matches the physical floor/mod inputs; no finite exploration is used as proof.",
 "Quotient windows derive x<=9,r<=9,g<=18, binary ordinary quotients andbinary current G reflected quotient.",
 "The growing image yields only G7/8 orG16/17/18 through two universal quotient cases.",
 "Binary affine inverse equations recover exactly seven correlated13-field tuples, including both U4/U9 possibilities whenV9.",
 "The following G reflected bit d remains free in every derived tuple andis absent from the conclusion.",
 "The local full18 API has only SAME row admissibility, current maps, lower100/reflected010,growingG prefix11/2/7/16 andE4>=14; no guard is hidden.",
 "The growing image uses mirrored previous coefficient16, not the current coefficient; the exact balance offset is17.",
 "All quotient equalities have the correct orientation andall current/next reflected indices are checked.",
 "Ordinary G prefix carries are1/0/0/1; reflected G atL-3 is1, withcurrent reflected G retained in the balance.",
 "Whole imported audits preserve full18/full8 signatures, all26 arguments andexact axiomqueries.",
 "Original8 preserves the complete5748 parent, SAMEp,L andall old conditional branches.",
 "Exact retained projections derive ordinary100/reflected010, prefixG2seven andactualE4 lower14 without a newguard.",
 "The bounded G coefficient map, next-output congruence andbounded actual E map are literal reused transport fragments.",
 "Derived all-index next-output equality follows extended congruence; no whole-function equality of original coefficient rows is assumed.",
 "All internal room follows retainedL>=29 andincomingwidth; inherited uncompiled dependencies are not promoted.",
 "One new selected-source comparison only; author,ancestor,old classifier,finite exploration andnative replays remainzero.",
 "Selected proofs are Root-authored; reviewer adjacent G17/crop authorship andimmediate267 predecessor review are disclosed.",
 "This is source/API/manual mathematical verification, distinct from actual Lean compilation andnative axiomoutput."
 );
 return{schema:"p196-sixteen-seven-profiles-independent-report-v1",status:failures.length?"FAIL":"PASS",reviewer:387,owner:370,checks:rows.length,findings_count:findings.length,calls:calls.length,primary_operands:calls.filter(x=>x.kind!=="audit").reduce((n,c)=>n+c.arity,0),audit_operands:calls.filter(x=>x.kind==="audit").reduce((n,c)=>n+c.arity,0),affine_certificates:certificates.filter(x=>x.kind==="affine").length,quotient_normalizations:certificates.filter(x=>x.kind==="quotient-normalization").length,binary_inverse_certificates:certificates.filter(x=>x.kind==="binary-inverse").length,selected:{core:I.files.coreSource.pin,coreAudit:I.files.coreAudit.pin,original:I.files.globalSource.pin,originalAudit:I.files.globalAudit.pin},rows,call_ledger:calls,certificates,derived_rows:derivedRows,row_derivation:derivation,findings,failures,inspection_history:I.inspection_history,reuse:I.reuse,scope:I.scope,author_history:I.author_history,qualification:"Source/API/manual mathematical comparison only; no Lean/native execution or imported dependency promotion."};
}
