
function inspectEvenExitReturn(I){
  const {H,U}=new Function(I.hashAndParser+";return {H,U};")();
  const rows=[], calls=[], findings=[], failures=[];
  const add=(ok,group,label,data={})=>{const r={group,label,pass:!!ok,...data};rows.push(r);if(!ok)failures.push(r);return ok;};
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
  

  const sources=Object.fromEntries(Object.entries(I.artifacts).map(([k,v])=>[k,v.raw]));
  const allDecls=s=>[...s.matchAll(/^(?:private )?(theorem|def|abbrev)\s+([A-Za-z0-9_']+)/gm)].map(m=>({kind:m[1],name:m[2]}));
  const conj=a=>a.op==="∧"?[...conj(a.left),...conj(a.right)]:[a];
  const ants=a=>{const out=[];for(let i=0;i<6;i++){if(a.op!=="→")throw Error("six original inlet shape");out.push(a.left);a=a.right;}return out;};
  const core="ten_two_nines_impossible",ret="ten_first_exit_small_return";
  const actual="global_not_nine_fifteen_nine_even_exit_small_return",parent="global_not_nine_fifteen_nine_exit_parity";
  const fs=sources.foundationSource,as=sources.actualSource;
  const cb=bare(fs,core).body,rb=bare(fs,ret).body,ab=bare(as,actual).body;
  const anchors=(where,label,items)=>add(items.every(x=>norm(where).includes(norm(x))),"exact-proof-anchors",label,{items});
  for(const[k,a]of Object.entries(I.artifacts)){
    const actualPin=pin(a.raw);
    add(["git_blob","bytes","sha256"].every(z=>a.pin[z]===undefined||actualPin[z]===a.pin[z]),"identity","exact saved body "+k,{expected:a.pin,actual:actualPin});
  }
  let auditOperands=0;
  for(const t of I.targets){
    const s=sources[t.source],a=sources[t.audit];
    for(const[n,arity]of t.endpoints){
      const q=U.signature(s,n),applied="exact "+t.namespace+"."+n+" "+q.names.join(" ");
      add(q.names.length===arity,"public-types","complete caller "+n,{names:q.names,fullType:q.source_type,arity:q.names.length});
      const at=a.indexOf(applied),start=a.lastIndexOf("\nexample",at);
      if(at<0||start<0)throw Error("full applied audit absent "+n);
      const aq=U.signature(a.slice(start+1),"","example");
      add(norm(q.source_type)===norm(aq.source_type),"audit","source and imported full type "+n,{sourceType:q.source_type,auditType:aq.source_type});
      add(s.includes("#print axioms "+n)&&a.includes("#print axioms "+t.namespace+"."+n),"audit","both axiom queries "+n);
      auditOperands+=q.names.length;
    }
    add(!/\b(sorry|admit|axiom|unsafe)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,"")),"source-hygiene","no proof holes "+t.source);
  }
  add(auditOperands===50,"audit","all50 new imported audit arguments",{auditOperands});
  add(eq(fs.match(/^import .*$/gm),["import P196.Foundations.LychrelDigitSums"]),"imports","new interruption is Foundation-only");
  for(const k of ["foundationSource","foundationAudit","actualSource","actualAudit"]){
    const ns=(sources[k].match(/^open .*$/gm)||[]).join(" ");
    add(["DecimalDigits","FoldedDecimal","DecimalZeroGap","OverflowCarryNormalization"].every(x=>new RegExp("\\b"+x+"\\b").test(ns)),"imports","physical namespaces visible "+k);
  }
  const end="end Direct196Nongrowth.K3NotNineFifteenIncomingLower\n",imp="import P196.Direct196Nongrowth.TenNinePairInterruption\n";
  const parentPrefix=sources.parentSource.slice(0,sources.parentSource.lastIndexOf(end)).trimEnd();
  add(as.startsWith(imp)&&as.slice(imp.length).startsWith(parentPrefix)&&as.endsWith(end),"whole-parent","literal physical parent plus one new import and additive endpoint");
  add(sources.actualAudit.startsWith(sources.parentAudit),"whole-parent","entire prior applied audit retained literally");
  for(const d of allDecls(sources.parentSource))add(bare(sources.parentSource,d.name,d.kind).raw===bare(as,d.name,d.kind).raw,"whole-parent","literal old declaration "+d.name,{replayed:false});
  const p=branch(sources.parentSource,parent),a=branch(as,actual);
  add(eq(p.head,a.head)&&p.witnesses===a.witnesses&&eq(p.history,a.history),"original8","SAME retained head and p,L history");
  add(eq(ants(p.antecedent),ants(a.antecedent)),"original8","six original branch premises unchanged");
  add(U.signature(sources.parentSource,parent).binderText===U.signature(as,actual).binderText,"original8","literal eight public binders unchanged");
  add(a.conclusion.op==="∧"&&eq(a.conclusion.left,p.conclusion),"whole-parent","parsed whole parent is the complete left conjunct");
  const added=a.conclusion.right,oldExist=p.conclusion.right;
  add(added.op==="→"&&oldExist.op==="→"&&eq(added.left,oldExist.left)&&added.right.op==="∃"&&oldExist.right.op==="∃"&&added.right.binder===oldExist.right.binder,"same-exit","same conditional and same a,N,j binders");
  add(added.right.body.op==="∧"&&eq(added.right.body.left,oldExist.right.body),"same-exit","entire original witness/exit/parity bundle retained");
  add(eq(added.right.body.right,prop("6 ≤ j → j % 2 = 0 → P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j")),"same-exit","only late even-exit implication appended");
  const small=prop(bare(fs,"SmallReturn","def").body);
  const expectedSmall=prop("carry u (j + 1) = 1 ∧ backCarry u L (j + 1) = 0 ∧ ((u (j + 1) ≤ 8 ∧ carry u (j + 2) = 0) ∨ (u (j + 1) = 9 ∧ carry u (j + 2) = 1 ∧ backCarry u L (j + 2) = 0 ∧ u (j + 2) ≤ 8 ∧ carry u (j + 3) = 0))");
  add(eq(small,expectedSmall),"two-return-positions","complete SmallReturn definition",{actual:small});
  add(conj(small)[2].op==="∨"&&conj(conj(small)[2].left).length===2&&conj(conj(small)[2].right).length===5,"two-return-positions","first-return and delayed-return branches both retained");
  const cs=U.signature(fs,core),rs=U.signature(fs,ret);
  add(eq(cs.groups.slice(0,-2),rs.groups)&&norm(cs.returnType)==="False"&&norm(rs.returnType)==="SmallReturnuLj","public-types","full20 removes precisely the two temporary nine hypotheses");
  const coreSlots=slots(cs,core),returnSlots=slots(rs,ret);
  const expectedNames=["u","L","j","hu","hRoom","hcU","hcV","hcR","hQGrow","hTen","hULow","hUAfter","hVLow","hRLow","hQLow","hQPrevious","hQPreviousBack","hSeven","hNotThirteen","hNotEighteen","hNextNine","hAfterNine"];
  add(eq(cs.names,expectedNames)&&eq(rs.names,expectedNames.slice(0,20)),"public-types","all22/20 caller positions exact");
  const exactInlets={
    hRoom:"0 < j ∧ j + 2 < L",
    hQPrevious:"Q u L (j - 1) = 2 * backCarry (V u L) L j + backCarry (R u L) L j",
    hQPreviousBack:"backCarry (Q u L) L (j - 1) = 0",
    hSeven:"E u L j = 7 → backCarry (E u L) (L + 1) (j + 1) = 0",
    hNotThirteen:"E u L (j + 1) ≠ 13",hNotEighteen:"E u L (j + 2) ≠ 18"
  };
  for(const[n,t]of Object.entries(exactInlets))add(norm(coreSlots.find(x=>x.name===n).type)===norm(t),"physical-inlets","exact indexed premise "+n,{expected:t});
  const fieldChain=[
    ["clock","previous : OneNineEntryProfiledRun t L k W d e g"],
    ["oneNineEntry","original : StrongEntryProfiledRun t L k W d e g"],
    ["strongEntry","entry : EntryFrontier.EntryProfiledRun t L k W d e g"],
    ["entry","full : FullProfiledRun t L k d e"],
    ["full","profiled : ProfiledRun t L k d e"],
    ["profiled","three : k = 3 → ThreeProfile L e"]
  ];
  for(const[k,t]of fieldChain)add(norm(sources[k]).includes(norm(t)),"provider-fields","exact imported field "+k,{field:t,provider:I.artifacts[k].pin});
  anchors(sources.entry,"actual incoming width and bounded map",["incoming_width : W + 1 = L","incoming_columns : ∀ i, i < L → nextColumns (columnSum g W) W i = columnSum e L i"]);
  const k3=prop(U.replaceNames(bare(sources.originalSpec,"K3NotNine","def").body,{T:"t",D:"d",E:"e",G:"g"}));
  add(eq(proj(k3,[2,2,2,1]),prop("carry (columnSum g W) W = 1"))&&eq(proj(k3,[2,2,2,2,2,1]),prop("OneNineClockProfiledRun t ell 3 W d e g")),"provider-fields","actual growth and complete clock object projections");
  const three=prop(bare(sources.profiled,"ThreeProfile","def").body);
  const threeAt=three.body.right;
  add(eq(proj(threeAt,[2,2,2,2,1]),prop("columnSum e L i ≠ 13")),"profile-projections","exact thirteen exclusion .2.2.2.2.1");
  add(eq(proj(threeAt,[2,2,2,2,2]),prop("columnSum e L i ≠ 18")),"profile-projections","exact eighteen exclusion .2.2.2.2.2");
  add(norm(bare(sources.double,"DoubleLowGuard","def").body).includes(norm("(a % 5 = 2 ∧ s = 0 ∧ t ≤ 1)")),"profile-projections","seven guard uses exact residue-two zero-sum clause");
  const exit=prop(bare(sources.parentSource,"UniformNineIncomingExitAt","def").body);
  add(eq(proj(exit,[2,1]),prop("j + 1 < N")),"parent-projections","strict inherited exit room .2.1");
  add(eq(proj(exit,[2,2,2,2,1]),prop("carry u j = 1")),"parent-projections","current U lower carry .2.2.2.2.1");
  const guard=conj(prop(bare(sources.parentSource,"GuardedNineZeroExit","def").body));
  for(const[i,t]of [[0,"∀ k, 4 ≤ k → k < j → NineZeroStripAt u L k"],[2,"Q u L (j - 1) = 2 * backCarry (T u L) L j + backCarry (R u L) L j"],[4,"carry (Q u L) j = 0"],[6,"backCarry (Q u L) L (j - 1) = 0"]]){
    add(eq(guard[i],prop(t)),"parent-projections","guarded exit field "+(i+1),{expected:t});
  }
  const stripFields=conj(prop(bare(sources.parentSource,"NineZeroStripAt","def").body));
  add(eq(stripFields[8],prop("carry (T u L) (k + 1) = 0"))&&eq(stripFields[9],prop("carry (R u L) (k + 1) = 0")),"parent-projections","previous strip supplies current T/R lower carries");
  const parity=prop(bare(sources.parentSource,"UniformNineIncomingParity","def").body),even=conj(parity.right.left),odd=conj(parity.right.right);
  add(eq(even[0],prop("j % 2 = 0"))&&eq(even[2],prop("u j = 10"))&&eq(even[8],prop("backCarry u (N + 1) (j + 1) = 0"))&&eq(odd[0],prop("j % 2 = 1")),"parent-projections","even result supplies output10 and reflected-after-zero; odd remains inherited");
  anchors(ab,"SAME witness extraction and complete retained return",["obtain ⟨a, N, j, hBefore, hParity⟩ := hOld.2 hNine","refine ⟨a, N, j, ⟨hBefore, hParity⟩, ?_⟩","intro hSix hEven"]);
  anchors(ab,"bounded Q-to-actual G map and width",["have hQMap : ∀ i, i < L → Q u L i = columnSum g W i","have hWL : W = L","simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]","rcases hHistory with ⟨hp, hL, hPairWidth, hPairMap, _, _, _, _⟩"]);
  anchors(ab,"bounded growing E map and two extended positions",["have hEMap : ∀ i, i < L + 1","extended_congr_upto (Q u L) (columnSum g W) L hQMap i","extended_congr_upto (Q u L) (columnSum g W) L hQMap (L + 1 - 1 - i)","hfull.previous.original.entry.incoming_columns i (by omega)"]);
  anchors(ab,"actual seven guard and reflected index transport",["hfull.previous.original.entry.full.profiled.three (by rfl) j (by omega)","unfold DoubleLowGuard at hGuard","rw [hActual] at hGuard","have hRefZero : carry (columnSum e ell) (ell - 1 - j) = 0","have hIndex : L + 1 - (j + 1) = ell - 1 - j","exact hCarry.trans (by simpa only [hIndex] using hRefZero)"]);
  anchors(ab,"separate next and second-next exclusions",["hfull.previous.original.entry.full.profiled.three (by rfl) (j + 1) (by omega)","hProfile.2.2.2.2.1 ((hEMap (j + 1) (by omega)).symm.trans hValue)","hfull.previous.original.entry.full.profiled.three (by rfl) (j + 2) (by omega)","hProfile.2.2.2.2.2 ((hEMap (j + 2) (by omega)).symm.trans hValue)"]);
  add(!ab.includes("funext")&&!ab.includes("Classical.choose")&&!ab.includes("Nat.find"),"scope","no total-array equality, new witness choice, or unsupported least-index API");
  anchors(cb,"all admissibility widths",["Admissible L v","Admissible L r","Admissible L q","Admissible (L + 1) e","hQGrow, Nat.one_ne_zero, if_false"]);
  anchors(cb,"reflected helpers and exact indices",["backCarry x L (k + 1) = backCarry x L k","x k ≤ 8) : backCarry x L k = 0","10 ≤ x k) : backCarry x L k = 1","L - 1 - k = L - (k + 1)","L - k + 1 = L - (k - 1)"]);
  anchors(cb,"three exhaustive contradiction branches",["by_cases hVBZero : backCarry v L (j + 1) = 0","by_cases hRBZero : backCarry r L (j + 1) = 0","exact hNotThirteen hE13","exact hNotEighteen hE18","have hEBack := hSeven hESeven","16 ≤ e (j + 1)"]);
  anchors(rb,"exhaustive return without a new hypothesis",["by_cases hSmall : u (j + 1) ≤ 8","exact Or.inl ⟨hSmall, hLow2⟩","have hNotNine : u (j + 2) ≠ 9","exact Or.inr ⟨hNine, hLow2, hBack2, hSmall2, hLow3⟩"]);

  for(const[newName,oldName]of [["V","T"],["R","R"],["Q","Q"]]){
    const oldBody=U.replaceNames(bare(sources.outer,oldName,"def").body,{U:"u",T:"V"});
    add(norm(bare(fs,newName,"abbrev").body)===norm(oldBody),"same-rows","definitional actual row and generic row "+oldName+"→"+newName,{provider:I.artifacts.outer.pin});
  }
  const signatures={};
  for(const[name,n]of [["admissible_next",3],["carry_bounded",5],["back_column_equation",5],["output_bounded",2],["folded_emission_no_overflow",6],["next_column_overflow_interior",7],["canonical_admissible",4],["carry_congr_upto",6],["extended_congr_upto",5]]){
    const sig=U.signature(sources.foundation,name);
    signatures[name]={sig,arity:n,provider:I.artifacts.foundation.pin};
    add(slots(sig,name).length===n,"provider-types","exact Foundation arity "+name,{names:slots(sig,name),fullType:sig.source_type});
  }
  const expectedFoundationTypes={
    admissible_next:"Admissible (nextWidth q L) (nextColumns q L)",
    carry_bounded:"∀ i, i ≤ L → carry q i ≤ 1",
    back_column_equation:"backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)",
    output_bounded:"output q i ≤ 9",
    folded_emission_no_overflow:"nextColumns q L i = (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10",
    next_column_overflow_interior:"nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) = q i + q (i - 1) + carry q i + carry q (L - i)",
    canonical_admissible:"Admissible L (columnSum d L)",
    carry_congr_upto:"∀ i, i ≤ L → carry q i = carry r i",
    extended_congr_upto:"∀ i, extended q L i = extended r L i"
  };
  for(const[n,t]of Object.entries(expectedFoundationTypes))add(norm(signatures[n].sig.returnType)===norm(t),"provider-types","exact Foundation result "+n,{expected:t});
  function localSignature(name){
    const re=new RegExp("\\n  have "+esc(name)+"\\b"),m=re.exec(fs);
    if(!m)throw Error("local helper header absent "+name);
    return U.signature(fs.slice(m.index+1).replace(/^  have /,"theorem "),name);
  }
  const localContracts={
    hBit:[3,"backCarry x L k ≤ 1"],
    hNineBack:[5,"backCarry x L (k + 1) = backCarry x L k"],
    hSmallBack:[5,"backCarry x L k = 0"],
    hLargeBack:[5,"backCarry x L k = 1"],
    hEmit:[5,"nextColumns x L k = (x k + carry x k) % 10 + (x k + backCarry x L (k + 1)) % 10"],
    hGrowing:[3,"e k + 10 * (carry q (k + 1) + backCarry q L (k - 1)) = q k + q (k - 1) + carry q k + backCarry q L k"]
  };
  for(const[n,[arity,result]]of Object.entries(localContracts)){
    const sig=localSignature(n);signatures[n]={sig,arity,provider:I.artifacts.foundationSource.pin,local:true};
    add(slots(sig,n).length===arity&&norm(sig.returnType)===norm(result),"local-types","exact local contract "+n,{names:sig.names,fullType:sig.source_type});
  }
  signatures[core]={sig:cs,arity:22,provider:I.artifacts.foundationSource.pin};
  signatures[ret]={sig:rs,arity:20,provider:I.artifacts.foundationSource.pin};
  signatures[parent]={sig:U.signature(sources.parentSource,parent),arity:8,provider:I.artifacts.parentSource.pin};
  const scopes=[
    {name:core,body:cb,callees:["admissible_next","carry_bounded","back_column_equation","output_bounded","folded_emission_no_overflow","next_column_overflow_interior","hBit","hNineBack","hSmallBack","hLargeBack","hEmit","hGrowing"]},
    {name:ret,body:rb,callees:["back_column_equation","output_bounded",core]},
    {name:actual,body:ab,callees:[parent,"canonical_admissible","carry_congr_upto","extended_congr_upto",ret]}
  ];
  for(const scope of scopes)for(const name of scope.callees){
    const entry=signatures[name],ss=slots(entry.sig,name);
    const re=new RegExp("(?<![A-Za-z0-9_'])"+esc(name)+"\\b","g");let m;
    while((m=re.exec(scope.body))){
      if(/\bhave\s+$/.test(scope.body.slice(Math.max(0,m.index-12),m.index)))continue;
      const args=[];let pos=m.index+name.length;
      for(let i=0;i<ss.length;i++){const t=tok(scope.body,pos);args.push(t.value);pos=t.end;}
      const subst={},applied=[];
      for(let i=0;i<ss.length;i++){
        applied.push({position:i+1,parameter:ss[i].name,argument:args[i],requiredType:U.replaceNames(ss[i].type,subst)});
        subst[ss[i].name]="("+args[i]+")";
      }
      const c={caller:scope.name,callee:name,provider:entry.provider,fullType:entry.sig.source_type,arguments:applied,args,exactSite:scope.body.slice(m.index,pos)};
      calls.push(c);
      add(args.length===entry.arity,"typed-applications",scope.name+" → "+name,{arity:entry.arity,arguments:applied});
    }
  }
  const expectedCore={
    admissible_next:[["u","L","hu"],["v","L","hv"],["r","L","hr"],["q","L","hq"]],
    carry_bounded:[["x","L","hx.2.2.1","(L - k)","(Nat.sub_le _ _)"]],
    back_column_equation:[["x","L","k","hx.2.2.2.1","hk"],["x","L","k","hx.2.2.2.1","hk"],["x","L","k","hx.2.2.2.1","hk"],["e","(L + 1)","(j + 1)","he.2.2.2.1","(by omega)"]],
    output_bounded:[["x","(L - 1 - k)"],["x","(L - 1 - k)"],["e","(L + 1 - 1 - (j + 1))"]],
    folded_emission_no_overflow:[["x","L","k","hk","hx.2.2.2.1","hc"]],
    next_column_overflow_interior:[["q","L","k","hk0","hk","hq.2.2.2.1","hQGrow"]],
    hBit:[["x","hx","(k + 1)"],["x","hx","(k + 1)"],["x","hx","k"],["v","hv","(j + 1)"],["r","hr","(j + 1)"]],
    hNineBack:[["u","hu","(j + 1)","(by omega)","hNextNine"],["u","hu","(j + 2)","(by omega)","hAfterNine"],["v","hv","(j + 1)","(by omega)","hV1"],["v","hv","(j + 2)","(by omega)","hV2"],["r","hr","(j + 1)","(by omega)","hR9a"],["r","hr","(j + 2)","(by omega)","hR9b"]],
    hSmallBack:[["v","hv","j","(by omega)","(by omega)"],["r","hr","j","(by omega)","(by omega)"],["q","hq","j","(by omega)","(by omega)"]],
    hLargeBack:[["r","hr","(j + 1)","(by omega)","(by omega)"],["r","hr","(j + 2)","(by omega)","(by omega)"],["q","hq","(j + 1)","(by omega)","(by omega)"],["q","hq","(j + 1)","(by omega)","(by omega)"],["q","hq","(j + 2)","(by omega)","(by omega)"]],
    hEmit:[["u","hu","hcU","j","(by omega)"],["u","hu","hcU","(j + 1)","(by omega)"],["u","hu","hcU","(j + 2)","(by omega)"],["v","hv","hcV","j","(by omega)"],["v","hv","hcV","(j + 1)","(by omega)"],["v","hv","hcV","(j + 2)","(by omega)"],["r","hr","hcR","j","(by omega)"],["r","hr","hcR","(j + 1)","(by omega)"],["r","hr","hcR","(j + 1)","(by omega)"],["r","hr","hcR","(j + 2)","(by omega)"],["r","hr","hcR","(j + 1)","(by omega)"]],
    hGrowing:[["j","hRoom.1","(by omega)"],["(j + 1)","(by omega)","(by omega)"],["(j + 2)","(by omega)","(by omega)"],["(j + 1)","(by omega)","(by omega)"]]
  };
  const expectedReturn={
    back_column_equation:[["u","L","(j + 1)","hu.2.2.2.1","(by omega)"],["u","L","(j + 2)","hu.2.2.2.1","(by omega)"]],
    output_bounded:[["u","(L - 1 - (j + 1))"],["u","(L - 1 - (j + 2))"]],
    [core]:[expectedNames.slice(0,20).concat(["hNine","hAfterNine"])]
  };
  const expectedActual={
    [parent]:[["t","ell","W","d","e","g","hCommon","hK3"]],
    canonical_admissible:[["(orbit 196 (t - 6))","p","L","hp"]],
    carry_congr_upto:[["(Q u L)","(columnSum g W)","L","hQMap","L","(Nat.le_refl L)"],["(nextColumns (Q u L) L)","(columnSum e ell)","(L + 1)","hEMap","(L + 1 - (j + 1))","(Nat.sub_le _ _)"]],
    extended_congr_upto:[["(Q u L)","(columnSum g W)","L","hQMap","i"],["(Q u L)","(columnSum g W)","L","hQMap","(L + 1 - 1 - i)"]],
    [ret]:[["u","L","j","hu","⟨by omega, by omega⟩","hcU","hcT","hcR","hQGrow","hTenPorts.1","hULow","hTenPorts.2","hTLow","hRLow","hQLow","hQPrevious","hQPreviousBack","hSeven","hNotThirteen","hNotEighteen"]]
  };
  for(const[caller,expected]of [[core,expectedCore],[ret,expectedReturn],[actual,expectedActual]]){
    for(const[callee,wanted]of Object.entries(expected)){
      const got=calls.filter(c=>c.caller===caller&&c.callee===callee).map(c=>c.args.map(norm));
      add(eq(got,wanted.map(a=>a.map(norm))),"exact-operands",caller+" / "+callee,{expected:wanted,actual:got});
    }
  }
  const typedOperands=calls.reduce((n,c)=>n+c.args.length,0);
  add(calls.length===60&&typedOperands===298,"application-coverage","all selected new Foundation/local-helper/public source calls",{calls:calls.length,typedOperands,expectedCalls:60,expectedOperands:298});
  const profileCalls=[
    ["j","(by omega)"],["(j + 1)","(by omega)"],["(j + 2)","(by omega)"]
  ];
  for(const[index,room]of profileCalls)add(norm(ab).includes(norm("hfull.previous.original.entry.full.profiled.three (by rfl) "+index+" "+room)),"typed-callbacks","profile callback at "+index,{arguments:[{value:"by rfl",type:"3 = 3"},{value:index,type:"Nat"},{value:room,type:index+" < ell"}]});
  anchors(ab,"profile widths retain strict physical scope",["have hExitRoom := hExit.2.1","have hIncomingWidth := hfull.previous.original.entry.incoming_width","hGuarded hSix","hAll (j - 1) (by omega) (by omega)","have hPreviousIndex : j - 1 + 1 = j"]);

  const arithmetic=[];
  const tidy=p=>Object.fromEntries(Object.entries(p).filter(([,v])=>BigInt(v)!==0n).sort(([a],[b])=>a.localeCompare(b)).map(([k,v])=>[k,String(v)]));
  function affine(label,terms,target,binding){
    const out={};for(const t of terms)for(const[k,v]of Object.entries(t.poly))out[k]=(out[k]||0n)+BigInt(t.weight)*BigInt(v);
    const signs=terms.every(t=>t.kind==="eq"||(t.kind==="ge"&&t.weight>=0));
    const bound=binding.every(x=>norm(cb+"\n"+rb+"\n"+ab).includes(norm(x)));
    const r={kind:"exact-affine",label,terms,target,computed:tidy(out),sourceAnchors:binding};
    arithmetic.push(r);add(signs&&eq(tidy(out),tidy(target))&&bound,"new-affine",label,{certificate:r});
  }
  const term=(kind,weight,poly)=>({kind,weight,poly});
  affine("small reflected column gives10b≤9",
    [term("ge",1,{"1":8,x:-1}),term("ge",1,{"1":1,n:-1}),term("ge",1,{o:1}),term("eq",-1,{o:1,b:10,x:-1,n:-1})],
    {"1":9,b:-10},["have hSmallBack","x k ≤ 8","have hNextBit := hBit x hx (k + 1)"]);
  affine("large reflected column gives10b≥1",
    [term("eq",1,{o:1,b:10,x:-1,n:-1}),term("ge",1,{x:1,"1":-10}),term("ge",1,{n:1}),term("ge",1,{"1":9,o:-1})],
    {b:10,"1":-1},["have hLargeBack","10 ≤ x k","have hCurrentBit := hBit x hx k"]);
  affine("nine next-bit-zero gives10b≤9",
    [term("ge",1,{o:1}),term("eq",-1,{o:1,b:10,"1":-9})],
    {"1":9,b:-10},["have hNineBack","rw [hValue] at hEq"]);
  affine("nine next-bit-one gives10b≥1",
    [term("eq",1,{o:1,b:10,"1":-10}),term("ge",1,{"1":9,o:-1})],
    {b:10,"1":-1},["have hNineBack","change backOutput x L k ≤ 9 at hOutput"]);
  affine("nine next-bit-one gives10b≤10",
    [term("ge",1,{o:1}),term("eq",-1,{o:1,b:10,"1":-10})],
    {"1":10,b:-10},["have hNineBack","have hNextBit := hBit x hx (k + 1)"]);
  affine("zero current reflected carry bounds next coefficient by9",
    [term("ge",1,{"1":9,o:-1}),term("ge",1,{n:1}),term("eq",1,{o:1,x:-1,n:-1})],
    {"1":9,x:-1},["have hUpper1 : u (j + 1) ≤ 9","have hUpper2 : u (j + 2) ≤ 9"]);
  affine("nine with zero current reflected carry forces next reflected zero",
    [term("ge",1,{"1":9,o:-1}),term("eq",1,{o:1,"1":-9,n:-1})],
    {n:-1},["have hBack2 : backCarry u L (j + 2) = 0"]);
  affine("last branch large E contradicts zero E reflected carry",
    [term("eq",1,{o:1,e:-1,n:-1}),term("ge",1,{"1":9,o:-1}),term("ge",1,{n:1}),term("ge",1,{e:1,"1":-16})],
    {"1":-7},["have hELarge : 16 ≤ e (j + 1)","have hEBack := hSeven hESeven","have hEReflect := back_column_equation e (L + 1) (j + 1)"]);
  affine("actual seven guard zero-sum implies reflected summand zero",
    [term("ge",1,{low:1}),term("eq",-1,{low:1,back:1})],
    {back:-1},["unfold DoubleLowGuard at hGuard","have hRefZero : carry (columnSum e ell) (ell - 1 - j) = 0"]);
  affine("strict inherited exit room implies j+2<L",
    [term("ge",1,{N:1,j:-1,"1":-2}),term("eq",1,{L:1,N:-1,"1":-1})],
    {L:1,j:-1,"1":-3},["have hExitRoom := hExit.2.1","⟨by omega, by omega⟩"]);
  affine("actual incoming width is L+1",
    [term("eq",1,{W:1,"1":1,ell:-1}),term("eq",-1,{W:1,L:-1})],
    {L:1,"1":1,ell:-1},["have hWL : W = L","have hIncomingWidth := hfull.previous.original.entry.incoming_width"]);
  function rounding(label,numerator,denominator,mode,expected,binding){
    const n=BigInt(numerator),d=BigInt(denominator);
    const actualRound=mode==="floor"?n/d:(n+d-1n)/d;
    const r={kind:"natural-rounding",label,numerator,denominator,mode,expected,sourceAnchors:binding};
    arithmetic.push(r);
    add(d>0n&&n>=0n&&actualRound===BigInt(expected)&&binding.every(x=>norm(cb+"\n"+rb).includes(norm(x))),"new-natural-rounding",label,{certificate:r});
  }
  rounding("10b≤9 gives b≤0",9,10,"floor",0,["have hSmallBack"]);
  rounding("10b≥1 gives b≥1",1,10,"ceil",1,["have hLargeBack"]);
  rounding("10b≤10 gives b≤1",10,10,"floor",1,["have hNineBack"]);
  function qcert(label,range,quotient,sourceAnchor){
    const [lo,hi]=range,valid=lo>=10*quotient&&hi<10*(quotient+1);
    const r={kind:"universal-interval-quotient",label,range,divisor:10,quotient,sourceAnchor};
    arithmetic.push(r);
    add(valid&&norm(cb+"\n"+rb).includes(norm(sourceAnchor)),"new-quotients",label,{certificate:r});
  }
  qcert("exit10 plus lower1 emits next lower1",[11,11],1,"have hULow1");
  qcert("following9 plus lower1 keeps lower1",[10,10],1,"have hULow2");
  qcert("Vcurrent1 plus lower0 keeps lower0",[1,1],0,"have hVLow1");
  qcert("Vnext9 plus lower0 keeps lower0",[9,9],0,"have hVLow2");
  qcert("Rcurrent2/3 plus lower0 keeps lower0",[2,3],0,"have hRLow1");
  qcert("Qcurrent4..7 plus lower0 keeps lower0",[4,7],0,"have hQLow1");
  qcert("Qnext17/18 plus lower0 gives lower1",[17,18],1,"have hQLow2");
  qcert("Qsecond18 plus lower1 gives lower1",[19,19],1,"have hQLow3");
  qcert("Qnext9 plus lower0 gives lower0",[9,9],0,"have hQ9");
  qcert("first small return0..8 plus lower1 resets lower0",[1,9],0,"exact Or.inl ⟨hSmall, hLow2⟩");
  qcert("delayed small return0..8 plus lower1 resets lower0",[1,9],0,"exact Or.inr ⟨hNine, hLow2, hBack2, hSmall2, hLow3⟩");
  const modelRows=[];
  function localRow(values,incomingLow,lastBack){
    const low=[incomingLow],back=new Array(values.length+1);back[values.length]=lastBack;
    for(let i=0;i<values.length;i++)low.push(Math.floor((values[i]+low[i])/10));
    for(let i=values.length-1;i>=0;i--)back[i]=Math.floor((values[i]+back[i+1])/10);
    const emit=values.map((x,i)=>(x+low[i])%10+(x+back[i+1])%10);
    const output=values.map((x,i)=>(x+low[i])%10),backOutput=values.map((x,i)=>(x+back[i+1])%10);
    return{values,low,back,emit,output,backOutput};
  }
  for(let beta=0;beta<=1;beta++)for(let rhoAfter=0;rhoAfter<=1;rhoAfter++)for(let qAfter=0;qAfter<=1;qAfter++){
    const u=localRow([10,9,9],1,0),v=localRow(u.emit,0,beta),r=localRow(v.emit,0,rhoAfter),q=localRow(r.emit,0,qAfter);
    const e=q.values.map((x,i)=>x+(i?q.values[i-1]:0)+q.low[i]+q.back[i]-10*(q.low[i+1]+(i?q.back[i-1]:0)));
    const transcript={freeBits:{vAfter3:beta,rAfter3:rhoAfter,qAfter3:qAfter},u,v,r,q,e};
    let valid=[u,v,r,q].every(z=>z.values.every(x=>0<=x&&x<=18)&&z.low.every(x=>x===0||x===1)&&z.back.every(x=>x===0||x===1));
    valid=valid&&eq(u.low,[1,1,1,1])&&eq(u.back,[1,0,0,0])&&eq(u.emit,[1,9,9]);
    valid=valid&&eq(v.low,[0,0,0,0])&&eq(v.back,[0,beta,beta,beta])&&eq(v.emit,[2+beta,18-9*beta,18-9*beta]);
    valid=valid&&r.back[0]===0&&q.values[0]===4+2*beta+r.back[1]&&q.back[0]===0&&q.low[1]===0&&e[0]===q.values[0];
    let obstruction;
    if(beta===0){obstruction={kind:"next-thirteen",at:"j+1",value:e[1]};valid=valid&&r.back[1]===1&&r.back[2]===1&&q.values[0]===5&&q.values[1]===17&&e[1]===13;}
    else if(r.back[1]===0){obstruction={kind:"second-next-eighteen",at:"j+2",value:e[2]};valid=valid&&eq(r.values,[3,9,9])&&q.values[1]===18&&q.values[2]===18&&e[2]===18;}
    else{obstruction={kind:"seven-with-next-at-least-sixteen",at:"j",nextAt:"j+1",value:e[0],nextValue:e[1],remainingEAfter:"arbitrary nonnegative; zero current back and output<=9 already contradict next>=16"};valid=valid&&q.values[0]===7&&q.values[1]===9&&e[0]===7&&e[1]>=16;}
    transcript.obstruction=obstruction;modelRows.push(transcript);
    add(valid,"new-complete-reflected-split","new two-nine local branch "+beta+"/"+rhoAfter+"/"+qAfter,{certificate:transcript});
  }
  add(modelRows.length===8&&new Set(modelRows.map(x=>Object.values(x.freeBits).join("/"))).size===8,"new-complete-reflected-split","all three initially free binary boundary ports retained and covered",{coverage:"2^3 new fixed-three-column local choices, not any previous classifier or actual-array existence test"});
  const guardSevenResidues=[7%5===0,7%5===1,7%5===2,7%5===4];
  add(eq(guardSevenResidues,[false,false,true,false]),"guard-seven","only residue-two branch survives at7",{residues:guardSevenResidues,sumConclusion:"lowE + reflectedE = 0; both Nat; reflectedE = 0",auxiliarySum:"remains arbitrary subject to inherited guard"});
  const boundsCertificate={premises:["j>=6","j+1<N","L=N+1","W=L","ell=W+1"],derived:["0<j","4<=j-1","j-1<j","j+2<L","j+3<=L","j<ell","j+1<ell","j+2<ell","L+1-(j+1)=ell-1-j"],method:"integer strict bounds plus natural subtraction below the established widths"};
  add(norm(ab).includes(norm("have hPreviousIndex : j - 1 + 1 = j"))&&norm(cb).includes(norm("L - k + 1 = L - (k - 1)")),"index-scope","positive indices and same reflected shifts explicitly proved",{certificate:boundsCertificate});
  add(coreSlots.every(x=>!["hBeta","hRho","hQAfter","hEAfter"].includes(x.name))&&!norm(rs.returnType).includes("backCarry(V")&&!norm(rs.returnType).includes("backCarry(Q"),"free-phases","no phase selection added to full22/20 premises or SmallReturn");
  add(!ab.includes("columnSum p L 4 = 9 →")&&!ab.includes("u (j + 1) = 9 := by decide"),"arbitrary-exit","new body never fixes j=4/5 or chooses the return branch");
  findings.push(
    {id:1,title:"Exact selected objects",detail:"Selected7ca0/380d and840f/a53d are immutable whole-held bodies; only new22/20/8 is reviewed."},
    {id:2,title:"Foundation-only interruption",detail:"The22/20 module imports only Foundation, with exact physical namespaces and no holes."},
    {id:3,title:"Whole original parent retained",detail:"All prior declarations and applied audits remain literal; parsed parent conclusion is the whole left conjunct."},
    {id:4,title:"Original8 and SAME witnesses",detail:"No new caller; same p,L,a,N,j and all original branch premises/history/parity remain."},
    {id:5,title:"Strict room",detail:"Generic0<j and j+2<L follow from actual6<=j,j+1<N,L=N+1; all reflected indices use the same width."},
    {id:6,title:"New full22 premise contract",detail:"ThreeNG,Qgrowth,low1000,current10 and reflected-afterU0 plus exact predecessor Q ports and three conditional/exclusion guards."},
    {id:7,title:"Three reflected primitives",detail:"Small<=8 implies current back0, large>=10 implies current back1, and9 transports the following back. Exact nonnegative/rounding certificates checked."},
    {id:8,title:"Both reflected phases preserved",detail:"Three initially free boundary bits are covered by eight new local choices; no phase is inserted into a public premise."},
    {id:9,title:"First contradiction branch",detail:"Vback0 forces Rnext18,Qcurrent5,Qnext17,E next13, contradicting only the next13 guard."},
    {id:10,title:"Second contradiction branch",detail:"Vback1/Rback0 forces Q next/second18 and E second18, contradicting only the second-next18 guard."},
    {id:11,title:"Third contradiction branch",detail:"Vback1/Rback1 forces Ecurrent7 and E next>=16; current seven guard gives reflected E next0, contradicting its column equation and output<=9."},
    {id:12,title:"Two return positions",detail:"Full20 removes exactly the two temporary nines. It returns a small coefficient atj+1 or atj+2 after a9, with the corresponding lower reset atj+2/j+3."},
    {id:13,title:"Actual even-exit selection",detail:"Only6<=j and even parity trigger SmallReturn. The old odd branch and all earlier exits remain in the retained parent."},
    {id:14,title:"Actual bounded maps",detail:"Q/G carry transport and E bounded column transport use exact carry_congr_upto/extended_congr_upto providers; no infinite-array equality."},
    {id:15,title:"Actual guard meaning",detail:"Atj,7 mod5=2 forces the exact E lower-plus-reflected sum to zero. Atj+1/j+2, literal ThreeProfile projections exclude13/18."},
    {id:16,title:"Exact new application coverage",detail:"All60 selected Foundation/local-helper/public calls and298 operands plus50 audit operands are checked; three actual profile callbacks are checked separately."},
    {id:17,title:"History and reuse",detail:"Author reader failures and field-path correction remain in immutable author packages. Closed625/18 and270/18 are reused externally, without executing old suites."},
    {id:18,title:"Verification limit",detail:"Source/API and new elementary arithmetic review only. No Lean elaboration, native execution, dependency admission, or actual196 existence claim."}
  );
  return{
    schema:"p196-reviewer387-even-exit-small-return-report-v1",
    status:failures.length?"FAIL_SOURCE_REVIEW":"PASS_SOURCE_REVIEW",
    reviewer:387,sourceAuthor:386,checks:rows.length,failedChecks:failures.length,findingsCount:findings.length,
    endpoints:I.targets.map(t=>({source:I.artifacts[t.source].pin,audit:I.artifacts[t.audit].pin,endpoints:t.endpoints,status:failures.length?"REVIEW_REQUIRES_RESOLUTION":"PASS_SOURCE_REVIEW"})),
    sourceCalls:calls.length,typedOperands,auditOperands,profileCallbacks:3,
    newAffineCertificates:arithmetic.filter(x=>x.kind==="exact-affine").length,
    newRoundingCertificates:arithmetic.filter(x=>x.kind==="natural-rounding").length,
    newIntervalQuotients:arithmetic.filter(x=>x.kind==="universal-interval-quotient").length,
    newLocalBoundaryChoices:modelRows.length,
    rows,typedApplications:calls,newArithmetic:arithmetic,newLocalModels:modelRows,findings,failures,
    reused:I.references,qualifications:I.qualifications,
    verificationLimit:"Independent bounded source/API/call-operand and new local arithmetic review, not a Lean elaboration or kernel/native check.",
    selectedSourceEdits:0,nativeInvocations:0,oldAuthorComparisonsReplayed:0,oldPeerComparisonsReplayed:0,oldClassifiersReplayed:0
  };
}
