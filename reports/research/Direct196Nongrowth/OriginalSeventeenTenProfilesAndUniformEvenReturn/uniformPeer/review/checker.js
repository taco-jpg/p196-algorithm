
function inspectGuardUpperParity(I){
  const {H,U}=new Function(I.hashAndParser+";return {H,U};")();
  const rows=[], calls=[], findings=[], failures=[];
  const add=(ok,group,label,data={})=>{const r={group,label,pass:!!ok,...data};rows.push(r);if(!ok)failures.push(r);return ok;};
  const norm=s=>s.replace(/\s+/g,"").replace(/→/g,"→");
  const pin=x=>H.textPin(x);
  const esc=s=>s.replace(/[.*+?^{}()|[\]\\]/g,"\\$&");
  function bare(s,name,kind="theorem"){
    const q=U.signature(s,name,kind),rest=s.slice(q.end+2),m=/\n(?:(?:private )?(?:theorem|def|structure)\b|#print\b|end\b|\/--|\/-!)/.exec(rest);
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
  const allDecls=s=>[...s.matchAll(/^(?:private )?(theorem|def)\s+([A-Za-z0-9_']+)/gm)].map(m=>({kind:m[1],name:m[2]}));
  const conj=a=>a.op==="∧"?[...conj(a.left),...conj(a.right)]:[a];
  const ants=a=>{const out=[];for(let i=0;i<6;i++){if(a.op!=="→")throw Error("six-inlet shape");out.push(a.left);a=a.right;}return out;};
  for(const[k,a]of Object.entries(I.artifacts)){
    const actual=pin(a.raw);
    add(["git_blob","bytes","sha256"].every(z=>a.pin[z]===undefined||actual[z]===a.pin[z]),"identity","whole saved bytes "+k,{expected:a.pin,actual});
  }
  let auditOperands=0;
  for(const target of I.targets){
    const s=sources[target.source],a=sources[target.audit];
    for(const[name,arity]of target.endpoints){
      const q=U.signature(s,name);
      add(q.names.length===arity,"public","complete caller "+name,{arity:q.names.length,names:q.names,fullType:q.source_type});
      const applied="exact "+target.namespace+"."+name+" "+q.names.join(" ");
      const at=a.indexOf(applied),start=a.lastIndexOf("\nexample",at);
      if(at<0||start<0)throw Error("missing full audit "+name);
      const aq=U.signature(a.slice(start+1),"","example");
      add(norm(q.source_type)===norm(aq.source_type),"audit","full type equality "+name,{sourceType:q.source_type,auditType:aq.source_type});
      add(a.includes("#print axioms "+target.namespace+"."+name)&&s.includes("#print axioms "+name),"audit","source and imported axiom queries "+name);
      auditOperands+=q.names.length;
    }
    add(!/\b(sorry|admit|axiom|unsafe)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,"")),"public","no proof hole "+target.id);
  }
  add(auditOperands===I.expectedAuditOperands,"audit","all new imported audit arguments",{actual:auditOperands,expected:I.expectedAuditOperands});
  for(const[oldKey,newKey,auditKey]of I.repair.pairs){
    const old=sources[oldKey],sel=sources[newKey],a=sources[auditKey];
    add(old.split(I.repair.oldPath).length===2&&sel.split(I.repair.newPath).length===2,"source-repair","one exact path span "+newKey);
    add(old.replace(I.repair.oldPath,I.repair.newPath)===sel&&sel.replace(I.repair.newPath,I.repair.oldPath)===old,"source-repair","whole forward and inverse "+newKey,{old:I.artifacts[oldKey].pin,selected:I.artifacts[newKey].pin,audit:I.artifacts[auditKey].pin});
    for(const d of allDecls(old))add(U.signature(old,d.name,d.kind).source_type===U.signature(sel,d.name,d.kind).source_type,"source-repair","literal type "+newKey+"."+d.name);
    add(!sel.includes(I.repair.oldPath),"source-repair","unsupported direct projection removed "+newKey);
  }
  const end="end Direct196Nongrowth.K3NotNineFifteenIncomingLower\n";
  const stages=[
    ["parentSource","guardedSelected","parentAudit","guardedAudit",""],
    ["guardedSelected","upperActualSelected","guardedAudit","upperActualAudit","import P196.Direct196Nongrowth.TwoNongrowingHighExitBound\n"],
    ["upperActualSelected","paritySelected","upperActualAudit","parityAudit",""]
  ];
  for(const[oldKey,newKey,oldAudit,newAudit,extra]of stages){
    const old=sources[oldKey],sel=sources[newKey],oldPrefix=old.slice(0,old.lastIndexOf(end)).trimEnd();
    const comparable=extra?sel.slice(extra.length):sel;
    add((!extra||sel.startsWith(extra))&&old.endsWith(end)&&sel.endsWith(end)&&comparable.startsWith(oldPrefix),"retention","complete physical parent prefix "+newKey,{parent:I.artifacts[oldKey].pin});
    add(sources[newAudit].startsWith(sources[oldAudit]),"retention","literal entire old applied audit "+newKey);
    for(const d of allDecls(old))add(bare(old,d.name,d.kind).raw===bare(sel,d.name,d.kind).raw,"retention","literal old declaration "+newKey+"."+d.name,{reproved:false});
  }
  const imports=sources.upperLocalSource.match(/^import .*$/gm)||[];
  add(eq(imports,["import P196.Foundations.LychrelDigitSums"]),"imports","upper local exact Foundation-only import");
  for(const k of ["guardedSelected","upperLocalSource","upperActualSelected","paritySelected"]){
    add(/open DecimalDigits FoldedDecimal DecimalZeroGap/.test(sources[k]),"imports","physical helper namespace visibility "+k);
  }
  const names=["global_not_nine_fifteen_nine_uniform_exit","global_not_nine_fifteen_nine_guarded_exit","global_not_nine_fifteen_nine_guarded_exit_upper","global_not_nine_fifteen_nine_exit_parity"];
  const keys=["parentSource","guardedSelected","upperActualSelected","paritySelected"];
  const bs=keys.map((k,i)=>branch(sources[k],names[i]));
  for(let i=1;i<bs.length;i++){
    add(eq(bs[i].head,bs[i-1].head)&&bs[i].witnesses===bs[i-1].witnesses&&eq(bs[i].history,bs[i-1].history),"same-history","original head and SAME p/L "+names[i]);
    add(eq(ants(bs[i].antecedent),ants(bs[i-1].antecedent)),"same-history","six original conditional inlets "+names[i]);
    add(bs[i].conclusion.op==="∧"&&eq(bs[i].conclusion.left,bs[i-1].conclusion),"parent-grouping","entire parent left conjunct "+names[i]);
    add(U.signature(sources[keys[i]],names[i]).binderText===U.signature(sources[keys[i-1]],names[i-1]).binderText,"same-history","literal original8 caller domain "+names[i]);
  }
  const e=prop(bare(sources.parentSource,"UniformNineIncomingExit","def").body);
  const at=prop(bare(sources.guardedSelected,"UniformNineIncomingExitAt","def").body);
  add(e.op==="∃"&&eq(e.body,at),"definitions","exit-at definition is exact retained existential body");
  const exitFields=conj(at);
  add(exitFields.length===10,"definitions","all ten exit fields retained",{fields:exitFields});
  add(eq(exitFields[0],prop("4 ≤ j"))&&eq(exitFields[1],prop("j + 1 < N")),"definitions","strict room and initial exit range");
  add(eq(exitFields[4],prop("carry u j = 1"))&&eq(exitFields[5],prop("backCarry u (N + 1) j = 1")),"projections","existing current low/reflected ports");
  const stripAst=prop(bare(sources.guardedSelected,"NineZeroStripAt","def").body),stripFields=conj(stripAst);
  const guarded=prop(bare(sources.guardedSelected,"GuardedNineZeroExit","def").body),guardFields=conj(guarded);
  add(stripFields.length===12&&guardFields.length===12,"definitions","complete strip and guarded result sizes",{stripFields,guardFields});
  const expectedStrip=[
    "T u L k = 0","carry (T u L) k = 0","carry (R u L) k = 0",
    "R u L k = backCarry (T u L) L (k + 1)",
    "backCarry (T u L) L k = 0","backCarry (R u L) L k = 0",
    "Q u L k = 2 * backCarry (T u L) L (k + 1) + backCarry (R u L) L (k + 1)",
    "Q u L k ≤ 3","carry (T u L) (k + 1) = 0","carry (R u L) (k + 1) = 0",
    "carry (Q u L) (k + 1) = 0","backCarry (Q u L) L k = 0"
  ];
  expectedStrip.forEach((s,i)=>add(eq(stripFields[i],prop(s)),"correlated-ports","strip field "+(i+1),{expected:s,actual:stripFields[i]}));
  const expectedGuard=[
    "∀ k, 4 ≤ k → k < j → NineZeroStripAt u L k","Q u L (j - 2) = 0",
    "Q u L (j - 1) = 2 * backCarry (T u L) L j + backCarry (R u L) L j",
    "carry (Q u L) (j - 1) = 0","carry (Q u L) j = 0",
    "backCarry (Q u L) L (j - 2) = 0","backCarry (Q u L) L (j - 1) = 0",
    "nextColumns (Q u L) L (j - 1) = 2 * backCarry (T u L) L j + backCarry (R u L) L j",
    "backCarry (T u L) L j + backCarry (R u L) L j ≤ 1",
    "nextColumns (Q u L) L (j - 1) ≤ 2","carry (nextColumns (Q u L) L) j = 0",
    "backCarry (nextColumns (Q u L) L) (L + 1) (j - 1) = 0"
  ];
  expectedGuard.forEach((s,i)=>add(eq(guardFields[i],prop(s)),"correlated-ports","guard field "+(i+1),{expected:s,actual:guardFields[i]}));
  add(eq(proj(bs[0].conclusion,[1,1,1,1,1,1,1]),prop("FifteenContinuation (columnSum p L) L")),"projections","guarded old continuation exact projection");
  add(eq(proj(at,[2,2,2,2,1]),prop("carry u j = 1")),"projections","upper actual lower port exact projection");
  add(eq(proj(guarded,[2,2,2,2,2,2,2,1]),prop(expectedGuard[7])),"projections","guarded E formula exact eighth-field projection");
  const nine=prop(bare(sources.parentSource,"NineIncoming","def").body);
  add(eq(proj(nine,[2,1,1]),prop("p 3 = 9 * backCarry p N 3")),"projections","parity initial equation exact incoming projection");
  const parity=prop(bare(sources.paritySelected,"UniformNineIncomingParity","def").body);
  add(parity.op==="∧"&&parity.left.op==="∀"&&parity.right.op==="∨","parity","whole parity invariant and exhaustive alternatives");
  add(eq(parity.left,prop("∀ k, 4 ≤ k → k ≤ j → p (k - 1) = 9 * (k % 2) + 9 * backCarry p N (k - 1)")),"parity","all4≤k≤j invariant exact");
  const even=conj(parity.right.left),odd=conj(parity.right.right);
  add(even.length===9&&odd.length===3,"parity","all even/odd correlated result fields",{even,odd});
  add(eq(even[0],prop("j % 2 = 0"))&&eq(odd[0],prop("j % 2 = 1")),"parity","two complementary remainder classes");
  add(eq(parity.right.left.right,exitFields[8].right)&&eq(parity.right.right.right,exitFields[9].right),"parity","literal entire old zero-base and nine-base conclusions");
  const upperNew=bs[2].conclusion.right,parityNew=bs[3].conclusion.right;
  add(upperNew.op==="→"&&upperNew.right.op==="∃"&&parityNew.op==="→"&&parityNew.right.op==="∃"&&eq(parityNew.right.body.left,upperNew.right.body),"same-exit","parity carries whole upper witness package");

  const fieldChain=[
    ["clock","previous : OneNineEntryProfiledRun t L k W d e g"],
    ["oneNineEntry","original : StrongEntryProfiledRun t L k W d e g"],
    ["strongEntry","entry : EntryFrontier.EntryProfiledRun t L k W d e g"],
    ["entry","full : FullProfiledRun t L k d e"],
    ["full","profiled : ProfiledRun t L k d e"],
    ["profiled","three : k = 3 → ThreeProfile L e"]
  ];
  for(const[k,field]of fieldChain)add(norm(sources[k]).includes(norm(field)),"provider","exact structure field "+k,{field,source:I.artifacts[k].pin});
  add(norm(sources.entry).includes(norm("incoming_width : W + 1 = L"))&&norm(sources.entry).includes(norm("incoming_columns : ∀ i, i < L → nextColumns (columnSum g W) W i = columnSum e L i")),"provider","canonical incoming width and bounded columns fields");
  const k3=prop(U.replaceNames(bare(sources.originalSpec,"K3NotNine","def").body,{T:"t",D:"d",E:"e",G:"g"}));
  add(eq(proj(k3,[2,2,2,2,2,1]),prop("OneNineClockProfiledRun t ell 3 W d e g")),"provider","actual hfull has clock structure type");
  const three=prop(bare(sources.profiled,"ThreeProfile","def").body);
  add(three.op==="∀"&&three.body.op==="→"&&eq(proj(three.body.right,[2,2,1]),prop("columnSum e L i ≠ 3")),"provider","exact ThreeProfile exclusion projection .2.2.1");
  const contextual=[
    ["earlier","(iterPairs u L 3).1 = W","retained iteration width"],
    ["earlier","∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i","retained bounded actual map"],
    ["fourth","carry (R u L) 4 = 0","initial R lower zero"],
    ["fourth","FourthCases (u 3) (T u L 3) (R u L 3) (Q u L 3)","same fourth-column alternatives"]
  ];
  for(const[k,s,label]of contextual)add(norm(sources[k]).includes(norm(s)),"context",label,{source:I.artifacts[k].pin,exact:s});
  for(const item of I.snippets){
    const b=bare(sources[item.source],item.declaration,item.kind||"theorem");
    add(norm(b.body).includes(norm(item.text)),"proof-scope",item.label,{declaration:item.declaration,exactRequired:item.text,reason:item.reason});
  }
  for(const[name,entry]of Object.entries(I.signatures)){
    const actual=U.signature(sources[entry.artifact],name);
    add(actual.source_type===entry.signature.source_type&&slots(actual,name).length===entry.arity,"supplier-types","exact provider full type "+name,{provider:I.artifacts[entry.artifact].pin,fullType:actual.source_type,arity:entry.arity});
  }
  for(const[key,caller]of I.bodySpecs){
    const body=bare(sources[key],caller).body;
    for(const[callee,entry]of Object.entries(I.signatures)){
      const re=new RegExp("(?<![A-Za-z0-9_'])"+esc(callee)+"\\b","g");let m;
      while((m=re.exec(body))){
        const ss=slots(entry.signature,callee),args=[];let pos=m.index+callee.length;
        for(let i=0;i<ss.length;i++){const t=tok(body,pos);args.push(t.value);pos=t.end;}
        const subst={},applied=[];
        for(let i=0;i<ss.length;i++){
          const slot=ss[i];
          applied.push({position:i+1,parameter:slot.name,argument:args[i],instantiatedType:U.replaceNames(slot.type,subst)});
          subst[slot.name]="("+args[i]+")";
        }
        const c={caller,callee,provider:I.artifacts[entry.artifact].pin,fullType:entry.signature.source_type,args,applied,exactSite:body.slice(m.index,pos)};
        calls.push(c);add(args.length===entry.arity,"applications",caller+" → "+callee,{arity:entry.arity,arguments:applied});
      }
    }
  }
  for(const expected of I.callExpectations){
    const actual=calls.filter(c=>c.caller===expected.caller&&c.callee===expected.callee);
    add(actual.some(c=>eq(c.args.map(norm),expected.args.map(norm))),"exact-operands",expected.caller+" / "+expected.callee,{expected:expected.args,actual:actual.map(c=>c.args)});
  }
  const groupCounts={};
  for(const c of I.callExpectations){const k=c.caller+" / "+c.callee;groupCounts[k]=(groupCounts[k]||0)+1;}
  for(const[k,n]of Object.entries(groupCounts))add(calls.filter(c=>c.caller+" / "+c.callee===k).length===n,"application-coverage",k,{expected:n,actual:calls.filter(c=>c.caller+" / "+c.callee===k).length});
  const typedOperands=calls.reduce((n,c)=>n+c.args.length,0);
  add(calls.length===I.expectedCalls&&typedOperands===I.expectedTypedOperands,"application-coverage","complete new supplier/Foundation call ledger",{calls:calls.length,typedOperands,expectedCalls:I.expectedCalls,expectedTypedOperands:I.expectedTypedOperands});
  const cleanPoly=p=>Object.fromEntries(Object.entries(p).filter(([,v])=>BigInt(v)!==0n).sort(([a],[b])=>a.localeCompare(b)).map(([k,v])=>[k,String(v)]));
  const polyEqual=(a,b)=>eq(cleanPoly(a),cleanPoly(b));
  const interval=(expr,bounds)=>{
    let lo=0n,hi=0n;
    for(const[k,c0]of Object.entries(expr)){
      const c=BigInt(c0);
      if(k==="1"){lo+=c;hi+=c;continue;}
      if(!bounds[k])throw Error("interval variable missing "+k);
      const [a,b]=bounds[k].map(BigInt);
      if(c>=0n){lo+=c*a;hi+=c*b;}else{lo+=c*b;hi+=c*a;}
    }return[lo,hi];
  };
  for(const c of I.arithmetic){
    const declaration=bare(sources[c.source],c.declaration).raw;
    add(c.anchors.every(x=>norm(declaration).includes(norm(x))),"new-arithmetic-binding",c.label,{anchors:c.anchors,declaration:c.declaration});
    if(c.kind==="affine"){
      const actual={};
      for(const t of c.terms)for(const[k,v]of Object.entries(t.poly))actual[k]=(actual[k]||0n)+BigInt(t.weight)*BigInt(v);
      const signs=c.terms.every(t=>t.kind==="eq"||(t.kind==="ge"&&t.weight>=0));
      add(signs&&polyEqual(actual,c.target),"new-affine",c.label,{certificate:c,computed:cleanPoly(actual)});
    }else if(c.kind==="interval-quotient"){
      const[lo,hi]=interval(c.expression,c.bounds),div=BigInt(c.divisor),q=BigInt(c.quotient),rem={...c.expression};
      rem["1"]=BigInt(rem["1"]||0)-div*q;
      const[rlo,rhi]=interval(rem,c.bounds);
      const valid=div>0n&&lo>=0n&&lo>=div*q&&hi<div*(q+1n)&&polyEqual(rem,c.remainder)&&rlo===BigInt(c.range[0])&&rhi===BigInt(c.range[1]);
      add(valid,"new-quotient",c.label,{certificate:c,expressionRange:[String(lo),String(hi)],remainderRange:[String(rlo),String(rhi)]});
    }else if(c.kind==="natural-rounding"){
      const a=BigInt(c.coefficient),b=BigInt(c.bound),q=c.direction==="upper"?b/a:(b+a-1n)/a;
      add(a>0n&&b>=0n&&q===BigInt(c.rounded),"new-integer-cut",c.label,{certificate:c,exactBound:String(q),rule:c.direction==="upper"?"a*x≤b and x∈Nat imply x≤floor(b/a)":"a*x≥b and x∈Nat imply x≥ceil(b/a)"});
    }else if(c.kind==="successor-parity"){
      const residues=Array.from({length:c.modulus},(_,i)=>i);
      add(c.modulus===2&&eq(c.remainders,residues)&&residues.every(r=>((r+1)%2)+r===1),"new-parity-identity",c.label,{certificate:c,method:"Division algorithm: k−1=2q+r, 0≤r<2; the two complete remainder classes imply k%2+r=1. No bound on q or old column census."});
    }else throw Error("unknown arithmetic certificate "+c.kind);
  }
  for(const c of I.logicalCertificates){
    const bound=c.anchors.every(([source,name,text])=>norm(bare(sources[source],name).raw).includes(norm(text)));
    add(bound,"new-induction-and-logic",c.label,{scope:c.scope,premises:c.premises,conclusion:c.conclusion,sourceAnchors:c.anchors});
  }
  for(const[source,name]of I.bodySpecs)add(!/\bNat\.find(?:_spec|_min')?\b/.test(bare(sources[source],name).body),"std-api","no missing least-index API "+name);
  add(bare(sources.parentSource,"nine_incoming_uniform_first_exit").body.includes("Nat.strongRecOn")&&bare(sources.guardedSelected,"nine_zero_strip_before_exit").body.includes("Nat.strongRecOn")&&bare(sources.paritySelected,"uniform_nine_incoming_exit_parity").body.includes("Nat.strongRecOn"),"std-api","existing exact strongRecOn pattern reused");
  const originalFailure=JSON.parse(sources.apiDiagnosis);
  add(originalFailure.nativeInvocations===0||originalFailure.native_invocations===0||JSON.stringify(originalFailure).includes("STATIC_SOURCE_API_BLOCKER"),"history","static source issue preserved without native attribution",{diagnosis:I.artifacts.apiDiagnosis.pin});
  const repair=JSON.parse(sources.pathRepairLedger);
  add(repair.oldPath===I.repair.oldPath&&repair.newPath===I.repair.newPath&&repair.nativeInvocations===0&&repair.oldMathComparisonsReplayed===0,"history","author exact path repair ledger retained");
  findings.push(...I.findings);
  return{schema:"reviewer387-uniform-guard-upper-parity-report-v1",status:failures.length?"FAIL_SOURCE_REVIEW":"PASS_SOURCE_REVIEW",
    reviewer:387,sourceAuthor:386,checks:rows.length,failedChecks:failures.length,findingsCount:findings.length,
    endpointStatus:I.targets.map(t=>({id:t.id,status:failures.length?"REVIEW_REQUIRES_RESOLUTION":"PASS_SOURCE_REVIEW",source:I.artifacts[t.source].pin,audit:I.artifacts[t.audit].pin,publics:t.endpoints})),
    publicEndpoints:7,privateNewDeclarations:1,sourceCalls:calls.length,typedOperands,auditOperands,
    newArithmeticCertificates:I.arithmetic.length,logicalCertificates:I.logicalCertificates.length,
    rows,typedApplications:calls,findings,failures,qualifications:I.reuse,
    verificationLimit:"Independent source/API/typed-operand and exact elementary arithmetic review; no Lean elaboration, kernel check, native execution, dependency admission or actual reachability claim.",
    sourceCorrectionsByReviewer:0,nativeInvocations:0,ancestorProofReplays:0,oldAuthorComparisonsReplayed:0};
}
