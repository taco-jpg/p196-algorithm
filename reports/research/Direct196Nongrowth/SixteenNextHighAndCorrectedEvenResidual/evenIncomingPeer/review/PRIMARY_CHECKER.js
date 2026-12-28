
function inspectEvenExitPredecessor(I){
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
  const ants=a=>{const out=[];for(let i=0;i<6;i++){if(a.op!=="→")throw Error("original conditional shape");out.push(a.left);a=a.right;}return out;};
  const phys="even_exit_incoming_small_return",actual="global_not_nine_fifteen_nine_even_exit_incoming_small_return",parent="global_not_nine_fifteen_nine_even_exit_small_return",mixed="growing_nine_mixed_small_profile";
  const ps=sources.physicalSource,as=sources.actualSource,pb=bare(ps,phys).body,ab=bare(as,actual).body;
  const anchor=(s,label,items)=>add(items.every(x=>norm(s).includes(norm(x))),"exact-proof-anchors",label,{items});
  for(const[k,a]of Object.entries(I.artifacts)){
    const actualPin=pin(a.raw);
    add(["bytes","sha256","git_blob"].every(z=>a.pin[z]===actualPin[z]),"identity","whole exact held body "+k,{expected:a.pin,actual:actualPin});
  }
  let auditOperands=0;
  for(const t of I.targets){
    const q=U.signature(sources[t.source],t.name),aud=sources[t.audit],application="exact "+t.namespace+"."+t.name+" "+q.names.join(" ");
    add(q.names.length===t.arity,"full-public-types",t.name,{arity:q.names.length,names:q.names,fullType:q.source_type});
    const at=aud.indexOf(application),start=aud.lastIndexOf("\nexample",at);
    if(at<0||start<0)throw Error("Full imported audit absent "+t.name);
    const aq=U.signature(aud.slice(start+1),"","example");
    add(norm(q.source_type)===norm(aq.source_type),"full-audit","literal applied type "+t.name,{sourceType:q.source_type,auditType:aq.source_type});
    add(sources[t.source].includes("#print axioms "+t.name)&&aud.includes("#print axioms "+t.namespace+"."+t.name),"full-audit","source and imported axiom query "+t.name);
    add(!/\b(sorry|admit|axiom|unsafe)\b/.test(sources[t.source].replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,"")),"source-hygiene","no holes "+t.source);
    auditOperands+=q.names.length;
  }
  add(auditOperands===21,"full-audit","complete13+8 applied audit arguments",{auditOperands});
  add(eq(ps.match(/^import .*$/gm),["import P196.Direct196Nongrowth.ThreeFiveSixFourteenFifteenOlder","import P196.Direct196Nongrowth.TenNinePairInterruption"]),"imports","exact two reviewed supplier imports");
  for(const k of ["physicalSource","physicalAudit","actualSource","actualAudit"]){
    const opens=(sources[k].match(/^open .*$/gm)||[]).join(" ");
    add(["DecimalDigits","FoldedDecimal","DecimalZeroGap","OverflowCarryNormalization"].every(n=>new RegExp("\\b"+n+"\\b").test(opens)),"imports","physical namespace visibility "+k);
  }
  const end="end Direct196Nongrowth.K3NotNineFifteenIncomingLower\n",extra="import P196.Direct196Nongrowth.EvenExitIncomingSmallReturn\n",pfx=sources.parentSource.slice(0,sources.parentSource.lastIndexOf(end)).trimEnd();
  add(as.startsWith(extra)&&as.slice(extra.length).startsWith(pfx)&&as.endsWith(end),"whole-parent","one extra import plus literal entire parent prefix");
  add(sources.actualAudit.startsWith(sources.parentAudit),"whole-parent","literal whole prior applied audit");
  for(const d of allDecls(sources.parentSource))add(bare(as,d.name,d.kind).raw===bare(sources.parentSource,d.name,d.kind).raw,"whole-parent","unchanged prior declaration "+d.name,{oldProofReplayed:false});
  const p=branch(sources.parentSource,parent),a=branch(as,actual);
  add(eq(p.head,a.head)&&p.witnesses===a.witnesses&&eq(p.history,a.history),"same-original8","whole head and SAME p,L history retained");
  add(U.signature(as,actual).binderText===U.signature(sources.parentSource,parent).binderText,"same-original8","literal eight caller binders retained");
  add(eq(ants(p.antecedent),ants(a.antecedent)),"same-original8","six original conditional inlets retained");
  add(a.conclusion.op==="∧"&&eq(a.conclusion.left,p.conclusion),"whole-parent","parsed complete parent as the entire left conjunct");
  const newArm=a.conclusion.right,oldArm=p.conclusion.right;
  add(newArm.op==="→"&&oldArm.op==="→"&&eq(newArm.left,oldArm.left)&&newArm.right.op==="∃"&&oldArm.right.op==="∃"&&newArm.right.binder===oldArm.right.binder,"same-exit","same existing incoming-nine inlet and a,N,j witnesses");
  add(newArm.right.body.op==="∧"&&eq(newArm.right.body.left,oldArm.right.body),"same-exit","whole parent witness/parity/return bundle retained");
  add(eq(newArm.right.body.right,prop("6 ≤ j → j % 2 = 0 → j + 2 < N ∧ P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn (columnSum a N) (columnSum p L) N j")),"same-exit","only internally derived room and SAME predecessor return appended");
  const expectIncoming=prop("(u (j + 1) ≤ 8 ∧ p (j + 1) = u (j + 1) + 10 ∧ carry p (j + 2) = 1) ∨ (u (j + 1) = 9 ∧ p (j + 1) = 9 ∧ carry p (j + 2) = 0 ∧ backCarry p N (j + 2) = 1 ∧ u (j + 2) ≤ 8 ∧ p (j + 2) = u (j + 2) + 10 ∧ carry p (j + 3) = 1)");
  const incoming=prop(bare(ps,"IncomingSmallReturn","def").body);
  add(eq(incoming,expectIncoming),"return-ports","exact complete two-position IncomingSmallReturn",{definition:incoming});
  add(incoming.op==="∨"&&conj(incoming.left).length===3&&conj(incoming.right).length===7,"return-ports","three direct and seven delayed correlated fields");
  const returnAst=prop(bare(sources.returnSource,"SmallReturn","def").body),returnChoices=conj(returnAst)[2];
  add(returnChoices.op==="∨"&&eq(conj(returnChoices.left)[0],prop("u (j + 1) ≤ 8"))&&eq(conj(returnChoices.right)[0],prop("u (j + 1) = 9"))&&eq(conj(returnChoices.right)[3],prop("u (j + 2) ≤ 8")),"parent-projections","exact original SmallReturn case projections");
  const phySig=U.signature(ps,phys),phyNames=["p","u","N","j","hp","hGrow","hMap","hRoom","hPrevious","hLower","hBack","hNextBack","hReturn"];
  add(eq(phySig.names,phyNames),"physical-api","all thirteen exact physical parameters");
  const phySlots=slots(phySig,phys),inlets={
    hMap:"∀ i, i < N + 1 → nextColumns p N i = u i",
    hRoom:"0 < j ∧ j + 2 < N",hPrevious:"p j = 9",hLower:"carry p (j + 1) = 0",
    hBack:"backCarry p N j = 1",hNextBack:"backCarry p N (j + 1) = 1",
    hReturn:"P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn u (N + 1) j"
  };
  for(const[n,t]of Object.entries(inlets))add(norm(phySlots.find(x=>x.name===n).type)===norm(t),"physical-api","exact indexed inlet "+n,{expected:t});
  const mixedSig=U.signature(sources.mixedSource,mixed),mixedSlots=slots(mixedSig,mixed);
  add(mixedSig.names.length===13&&norm(mixedSig.returnType)===norm("m i=k i+10 ∧ carry m (i+1)=1"),"reused-api","exact existing mixed-small full13 conclusion",{provider:I.artifacts.mixedSource.pin,fullType:mixedSig.source_type});
  const mixedInlets={
    hRoom:"0<i ∧ i<N",hMK:"nextColumns m N i=k i",hPrevious:"m (i-1)=9",hLower:"carry m i=0",
    hPreviousBack:"backCarry m N (i-1)=1",hBack:"backCarry m N i=1",hSmall:"k i≤8"
  };
  for(const[n,t]of Object.entries(mixedInlets))add(norm(mixedSlots.find(x=>x.name===n).type)===norm(t),"reused-api","mixed-small exact inlet "+n,{expected:t,reproved:false});
  const mp=JSON.parse(sources.mixedPeer);
  add(mp.checks===549&&mp.findings===16&&mp.source.git_blob===I.artifacts.mixedSource.pin.git_blob&&mp.audit.git_blob===I.artifacts.mixedAudit.pin.git_blob,"reused-authority","existing549/16 binds the exact mixed-small supplier",{receipt:I.artifacts.mixedPeer.pin,replayed:false});
  const parentBinding=JSON.parse(sources.parentBinding);
  add(parentBinding.checks===272&&parentBinding.findings===18&&parentBinding.endpointStatus.some(x=>x.source.git_blob===I.artifacts.parentSource.pin.git_blob&&x.audit.git_blob===I.artifacts.parentAudit.pin.git_blob),"reused-authority","closed272 binds exact immediate parent",{binding:I.artifacts.parentBinding.pin,replayed:false});
  const exit=prop(bare(sources.parentSource,"UniformNineIncomingExitAt","def").body),parity=prop(bare(sources.parentSource,"UniformNineIncomingParity","def").body),even=conj(parity.right.left);
  add(eq(proj(exit,[2,1]),prop("j + 1 < N")),"parent-projections","exact inherited exit room");
  for(const[i,t]of [[2,"u j = 10"],[4,"p j = 9"],[5,"carry p (j + 1) = 0"],[6,"backCarry p N j = 1"],[7,"backCarry p N (j + 1) = 1"]])add(eq(even[i],prop(t)),"parent-projections","exact even phase field "+(i+1),{expected:t});
  add(eq(conj(parity.right.right)[0],prop("j % 2 = 1")),"parent-projections","old odd phase remains contradictory only under new hEven");
  const adm=prop(bare(sources.foundation,"Admissible","def").body);
  add(eq(proj(adm,[2,2,1]),prop("∀ i, i < L → q i ≤ 18")),"foundation-projections","actual admissible coefficient bound");
  add(eq(proj(adm,[2,2,2,1]),prop("∀ i, i < L → q i = q (L - 1 - i)")),"foundation-projections","actual admissible symmetry at same width");

  anchor(pb,"direct return uses existing profile atj+1",["rcases hReturn with ⟨_, _, hSmall | hDelayed⟩","p u N (j + 1) hp ⟨by omega, by omega⟩ hGrow (hMap (j + 1) (by omega))","hPrevious hLower hBack hNextBack hSmall.1","exact Or.inl ⟨hSmall.1, hProfile.1, hProfile.2⟩"]);
  anchor(pb,"delayed nine uses exact growing/reflected equations",["next_column_overflow_interior p N (j + 1)","N - (j + 1) + 1 = N - j","10 * (carry p (j + 2) + backCarry p N j)","rw [hMap (j + 1) (by omega), hNine, hPrevious, hLower, hBack, hNextBack]","have hNinePorts : p (j + 1) = 9 ∧ carry p (j + 2) = 0"]);
  anchor(pb,"delayed reflected port is derived, not assumed",["back_column_equation p N (j + 1) hp.2.2.2.1 (by omega)","carry_bounded p N hp.2.2.1","change backCarry p N (j + 2) ≤ 1 at hAfterBound","rw [hNinePorts.1, hNextBack] at hReflect"]);
  anchor(pb,"second return uses identical profile atj+2",["p u N (j + 2) hp ⟨by omega, hRoom.2⟩ hGrow (hMap (j + 2) (by omega))","hNinePorts.1 hNinePorts.2 hNextBack hAfterBack hSmall","exact Or.inr ⟨hNine, hNinePorts.1, hNinePorts.2, hAfterBack, hSmall, hProfile.1, hProfile.2⟩"]);
  anchor(ab,"same witnesses extracted and retained",["obtain ⟨a, N, j, hBefore, hReturn⟩ := hOld.2 hNine","refine ⟨a, N, j, ⟨hBefore, hReturn⟩, ?_⟩","rcases hBefore with ⟨hFirst, hParity⟩","rcases hFirst with ⟨ha, hGrow, hWidth, hMap, hIncoming, hExit, hGuarded⟩"]);
  anchor(ab,"same current row symmetry derives stronger room",["let u := columnSum p L","have hu : Admissible L u","have hU15 : u 2 = 15 := hFifteen","have hU10 : u j = 10 := hTen","by_cases hLt : j + 2 < N","have hN : N = j + 2 := by omega","have hSym := hu.2.2.2.1 j (by omega)","have hIndex : L - 1 - j = 2 := by omega","rw [hIndex] at hSym"]);
  anchor(ab,"bounded map and width transport without a new caller",["have hMapA : ∀ i, i < N + 1","exact hMap i (by omega)","simpa only [hWidth] using hRet","refine ⟨hStrict, ?_⟩"]);
  add(!/funext|Classical\.choose|Nat\.find/.test(pb+"\n"+ab),"source-scope","no total-row equality or new witness/least-index selection");
  const inDef=bare(ps,"IncomingSmallReturn","def").body;
  add(!inDef.includes("backCarry p N (j + 3)")&&!incoming.left.text&&conj(incoming.left).every(x=>!JSON.stringify(x).includes("backCarry")),"free-phases","direct following back and delayed final following back are not selected");

  const signatures={};
  for(const[name,arity]of [["next_column_overflow_interior",7],["back_column_equation",5],["carry_bounded",5],["canonical_admissible",4]]){
    const sig=U.signature(sources.foundation,name);
    signatures[name]={sig,arity,provider:I.artifacts.foundation.pin};
    add(slots(sig,name).length===arity,"provider-api","exact Foundation caller "+name,{fullType:sig.source_type,arity});
  }
  signatures[mixed]={sig:mixedSig,arity:13,provider:I.artifacts.mixedSource.pin};
  signatures[phys]={sig:phySig,arity:13,provider:I.artifacts.physicalSource.pin};
  signatures[parent]={sig:U.signature(sources.parentSource,parent),arity:8,provider:I.artifacts.parentSource.pin};
  const scopes=[
    {name:phys,body:pb,callees:[mixed,"next_column_overflow_interior","back_column_equation","carry_bounded"]},
    {name:actual,body:ab,callees:[parent,"canonical_admissible",phys]}
  ];
  for(const scope of scopes)for(const name of scope.callees){
    const entry=signatures[name],ss=slots(entry.sig,name),re=new RegExp("(?<![A-Za-z0-9_'])"+esc(name)+"\\b","g");let m;
    while((m=re.exec(scope.body))){
      const args=[];let pos=m.index+name.length;
      for(let i=0;i<ss.length;i++){const t=tok(scope.body,pos);args.push(t.value);pos=t.end;}
      const subst={},applied=[];
      for(let i=0;i<ss.length;i++){
        applied.push({position:i+1,parameter:ss[i].name,argument:args[i],requiredType:U.replaceNames(ss[i].type,subst)});
        subst[ss[i].name]="("+args[i]+")";
      }
      const c={caller:scope.name,callee:name,provider:entry.provider,fullType:entry.sig.source_type,args,applied,exactSite:scope.body.slice(m.index,pos)};
      calls.push(c);add(args.length===entry.arity,"typed-applications",scope.name+" → "+name,{arguments:applied,arity:entry.arity});
    }
  }
  const expectedPhysical={
    [mixed]:[
      ["p","u","N","(j + 1)","hp","⟨by omega, by omega⟩","hGrow","(hMap (j + 1) (by omega))","hPrevious","hLower","hBack","hNextBack","hSmall.1"],
      ["p","u","N","(j + 2)","hp","⟨by omega, hRoom.2⟩","hGrow","(hMap (j + 2) (by omega))","hNinePorts.1","hNinePorts.2","hNextBack","hAfterBack","hSmall"]
    ],
    next_column_overflow_interior:[["p","N","(j + 1)","(by omega)","(by omega)","hp.2.2.2.1","hGrow"]],
    back_column_equation:[["p","N","(j + 1)","hp.2.2.2.1","(by omega)"]],
    carry_bounded:[["p","N","hp.2.2.1","(N - (j + 2))","(Nat.sub_le _ _)"]]
  };
  const expectedActual={
    [parent]:[["t","ell","W","d","e","g","hCommon","hK3"]],
    canonical_admissible:[["(orbit 196 (t - 6))","p","L","hHistory.1"],["(orbit 196 (t - 7))","a","N","ha"]],
    [phys]:[["(columnSum a N)","u","N","j","hA","hGrow","hMapA","⟨by omega, hStrict⟩","hPNine","hPLower","hPBack","hPNextBack","hRetN"]]
  };
  for(const[caller,expected]of [[phys,expectedPhysical],[actual,expectedActual]])for(const[callee,wanted]of Object.entries(expected)){
    const got=calls.filter(x=>x.caller===caller&&x.callee===callee).map(x=>x.args.map(norm));
    add(eq(got,wanted.map(x=>x.map(norm))),"exact-operands",caller+" / "+callee,{expected:wanted,actual:got});
  }
  const typedOperands=calls.reduce((n,x)=>n+x.args.length,0);
  add(calls.length===9&&typedOperands===72,"application-coverage","all9 new selected supplier/Foundation calls and72 operands",{calls:calls.length,typedOperands});
  const mapType=phySlots.find(x=>x.name==="hMap").type;
  add(norm(mapType)===norm("∀ i, i < N + 1 → nextColumns p N i = u i"),"typed-callbacks","three physical hMap callbacks share the strict bounded map");
  anchor(pb,"all physical map callback positions",["hMap (j + 1) (by omega)","hMap (j + 2) (by omega)","rw [hMap (j + 1) (by omega)"]);
  anchor(pb,"coefficient bound callback is on SAME incoming row",["have hBound := hp.2.2.1 (j + 1) (by omega)"]);
  anchor(ab,"symmetry callback is on SAME output row",["have hSym := hu.2.2.2.1 j (by omega)"]);
  const typedIndexTranslations=[
    {index:"j + 1",previous:"j",next:"j + 2",room:"j + 1 < N",currentMap:"hMap (j + 1)",currentPrevious:"hPrevious",currentLower:"hLower",previousBack:"hBack",currentBack:"hNextBack",small:"hSmall.1"},
    {index:"j + 2",previous:"j + 1",next:"j + 3",room:"hRoom.2",currentMap:"hMap (j + 2)",currentPrevious:"hNinePorts.1",currentLower:"hNinePorts.2",previousBack:"hNextBack",currentBack:"hAfterBack",small:"hSmall"}
  ];
  add(typedIndexTranslations.length===2&&eq(calls.filter(c=>c.callee===mixed).map(c=>norm(c.args[3])),typedIndexTranslations.map(x=>norm("("+x.index+")"))),"index-substitution","both mixed-small applications use successor/predecessor indices definitionally",{typedIndexTranslations});
  const arithmetic=[];
  const tidy=x=>Object.fromEntries(Object.entries(x).filter(([,v])=>BigInt(v)!==0n).sort(([a],[b])=>a.localeCompare(b)).map(([k,v])=>[k,String(v)]));
  const term=(kind,weight,poly)=>({kind,weight,poly});
  function affine(label,terms,target,sourceAnchors){
    const out={};for(const t of terms)for(const[k,v]of Object.entries(t.poly))out[k]=(out[k]||0n)+BigInt(t.weight)*BigInt(v);
    const r={kind:"affine",label,terms,target,computed:tidy(out),sourceAnchors};arithmetic.push(r);
    add(terms.every(t=>t.kind==="eq"||(t.kind==="ge"&&t.weight>=0))&&eq(tidy(out),tidy(target))&&sourceAnchors.every(x=>norm(pb+"\n"+ab).includes(norm(x))),"new-affine",label,{certificate:r});
  }
  affine("delayed growing equation is x=9+10c",
    [term("eq",-1,{c:10,x:-1,"1":9})],{x:1,c:-10,"1":-9},
    ["rw [hMap (j + 1) (by omega), hNine, hPrevious, hLower, hBack, hNextBack]","have hNinePorts"]);
  affine("coefficient bound18 yields10c≤9",
    [term("ge",1,{"1":18,x:-1}),term("eq",1,{x:1,c:-10,"1":-9})],{"1":9,c:-10},
    ["have hBound := hp.2.2.1 (j + 1) (by omega)","p (j + 1) = 9 ∧ carry p (j + 2) = 0"]);
  affine("lower0 gives the exact intermediate predecessor9",
    [term("eq",1,{x:1,c:-10,"1":-9}),term("eq",10,{c:1})],{x:1,"1":-9},
    ["have hNinePorts : p (j + 1) = 9 ∧ carry p (j + 2) = 0"]);
  affine("reflected equation and natural output force following reflected≥1",
    [term("ge",1,{o:1}),term("eq",-1,{o:1,"1":1,n:-1})],{n:1,"1":-1},
    ["rw [hNinePorts.1, hNextBack] at hReflect","have hAfterBack : backCarry p N (j + 2) = 1"]);
  affine("strict old room and failed stronger room force N=j+2",
    [term("ge",1,{N:1,j:-1,"1":-2}),term("ge",1,{j:1,"1":2,N:-1})],{},
    ["have hExitRoom := hExit.2.1","have hN : N = j + 2 := by omega"]);
  affine("widthN+1=L converts boundary toL=j+3",
    [term("eq",1,{L:1,N:-1,"1":-1}),term("eq",1,{N:1,j:-1,"1":-2})],{L:1,j:-1,"1":-3},
    ["have hIndex : L - 1 - j = 2 := by omega"]);
  affine("SAME symmetry would imply10=15",
    [term("eq",1,{uj:1,u2:-1}),term("eq",-1,{uj:1,"1":-10}),term("eq",1,{u2:1,"1":-15})],{"1":-5},
    ["have hU15 : u 2 = 15 := hFifteen","have hU10 : u j = 10 := hTen","rw [hIndex] at hSym"]);
  const rounding={kind:"natural-rounding",inputUpper:9,divisor:10,outputUpper:0,context:"10*carry<=9 and carry:Nat"};
  arithmetic.push(rounding);add(9n/10n===0n,"new-rounding","delayed incoming lower must be0",{certificate:rounding});
  const nextBit={kind:"antisymmetry",lower:"1<=n",upper:"n<=1",conclusion:"n=1",source:"hAfterBound and hAfterBack"};
  arithmetic.push(nextBit);add(norm(pb).includes(norm("change backCarry p N (j + 2) ≤ 1 at hAfterBound")),"new-logical-certificate","intermediate following reflected bit is derived exactly1",{certificate:nextBit});
  const strictRoom={kind:"natural-integer-bound",premises:["j+1<N","not(j+2<N)"],derived:"N=j+2",contradictionFrom:["L=N+1","u j=10","u 2=15","u j=u(L-1-j)"],conclusion:"j+2<N"};
  arithmetic.push(strictRoom);
  add(norm(ab).includes(norm("by_cases hLt : j + 2 < N"))&&norm(ab).includes(norm("· exact hLt")),"new-logical-certificate","room derivation is exhaustive and has no assumed endpoint margin",{certificate:strictRoom});
  const indexCert={kind:"natural-successor-identities",equalities:["(j+1)-1=j","(j+2)-1=j+1","(j+1)+1=j+2","(j+2)+1=j+3"],under:"j:Nat",strictUses:["j+1<N","j+2<N"],reflected:"N-(j+1)+1=N-j underj+1<N"};
  arithmetic.push(indexCert);
  add(norm(pb).includes(norm("have hIndex : N - (j + 1) + 1 = N - j")),"new-index-certificate","successor indices match old full13 without changing the row",{certificate:indexCert});
  add(!phySig.names.some(n=>/Guard|Beta|Phase|AfterFinal/.test(n))&&!ab.includes("hStrict : j + 2 < N :="),"scope","no guard or stronger-room caller added");
  findings.push(
    {id:1,title:"Exact source pairs",detail:"Immutableeff5/4021 full13 and2bf6/a7a7 original8 are the only new review targets."},
    {id:2,title:"Whole parent retained",detail:"The entire840f parent source, declarations and audit remain literal; parsed parent branch is the complete left conjunct."},
    {id:3,title:"SAME original8 and history",detail:"All8 callers and six branch premises remain; p,L,a,N,j,canonical clocks and complete prior return/parity package are preserved."},
    {id:4,title:"Exact physical13",detail:"Uses one admissible growing predecessor, bounded next map belowN+1, explicit0<j andj+2<N, previous9/current lower0/both incoming reflected1, and the established SmallReturn."},
    {id:5,title:"Mixed-small549 reused",detail:"The already-reviewed full13 supplier is applied exactly atj+1 andj+2; no supplier proof or scalar suite is rerun."},
    {id:6,title:"Immediate return",detail:"If output atj+1<=8, SAME predecessor atj+1 equals output+10 and its next lower carry is1."},
    {id:7,title:"Delayed intermediate nine",detail:"The growing balance gives predecessor=9+10*nextLower; coefficient<=18 forces predecessor9 and nextLower0."},
    {id:8,title:"Delayed reflected carry",detail:"At that intermediate9, current reflected1 and the exact reflected equation force following reflected1; it is derived rather than added as a premise."},
    {id:9,title:"Delayed return",detail:"The old full13 then applies atj+2, giving predecessor=output+10 and lower atj+3 equal1."},
    {id:10,title:"Room is internal in original8",detail:"Oldj+1<N plus failure ofj+2<N givesN=j+2. SAME output symmetry would identifyUj10 withU2fifteen, so the stronger room follows."},
    {id:11,title:"Bounded actual alignment",detail:"Canonical rows remain exactly att-6 andt-7; the original bounded map is reindexed only usingN+1=L."},
    {id:12,title:"Both return positions remain",detail:"Direct three-field and delayed seven-field alternatives are retained; no outgoing reflected bit beyond the derived delayed intermediate is fixed."},
    {id:13,title:"Exact calls and audits",detail:"Nine selected new supplier/Foundation calls carry72 operands, with21 full audit arguments. Map, bound and symmetry callbacks are checked separately."},
    {id:14,title:"New arithmetic only",detail:"Seven affine certificates, one integer quotient rounding and three logical/index certificates cover the new steps. No old classifier or actual-array census is executed."},
    {id:15,title:"Historical qualifications",detail:"Closed272/625/270 and549/16 are externally bound; immutable author pending labels and inherited R64/import/native qualifications stay unchanged."},
    {id:16,title:"Review limit",detail:"Independent source/API/new arithmetic review only; no Lean elaboration, native execution, new objects/admission or actual196 existence claim."}
  );
  return{
    schema:"p196-reviewer387-even-exit-predecessor-report-v1",status:failures.length?"FAIL_SOURCE_REVIEW":"PASS_SOURCE_REVIEW",
    reviewer:387,sourceAuthor:386,checks:rows.length,failedChecks:failures.length,findingsCount:findings.length,
    endpoints:I.targets.map(t=>({name:t.name,arity:t.arity,source:I.artifacts[t.source].pin,audit:I.artifacts[t.audit].pin,status:failures.length?"REVIEW_REQUIRES_RESOLUTION":"PASS_SOURCE_REVIEW"})),
    sourceCalls:calls.length,typedOperands,auditOperands,newArithmeticCertificates:arithmetic.length,
    rows,typedApplications:calls,newArithmetic:arithmetic,findings,failures,reused:I.references,qualifications:I.qualifications,
    sourceCorrectionsByReviewer:0,nativeInvocations:0,oldAuthorComparisonsReplayed:0,oldPeerComparisonsReplayed:0,oldClassifiersReplayed:0,
    verificationLimit:"Source/API and exact elementary implication inspection; no Lean kernel/elaboration or native verification."
  };
}
