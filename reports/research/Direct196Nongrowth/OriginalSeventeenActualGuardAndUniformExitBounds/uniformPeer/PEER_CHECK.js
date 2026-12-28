
function inspectIncomingNine(I){
  const {H,U}=new Function(I.hashAndParser+";return {H,U};")();
  const rows=[], calls=[], findings=[], failures=[];
  const add=(ok,group,label,data={})=>{const r={group,label,pass:!!ok,...data};rows.push(r);if(!ok)failures.push(r);return ok;};
  const norm=s=>s.replace(/\s+/g,"").replace(/→/g,"→");
  const pin=x=>H.textPin(x);
  const esc=s=>s.replace(/[.*+?^{}()|[\]\\]/g,"\\$&");
  function bare(s,name,kind="theorem"){
    const q=U.signature(s,name,kind),rest=s.slice(q.end+2),m=/\n(?:(?:private )?(?:theorem|def)\b|#print\b|end\b|\/--|\/-!)/.exec(rest);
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
    return a;
  }
  const sources=Object.fromEntries(Object.entries(I.artifacts).map(([k,v])=>[k,v.raw]));
  for(const [k,a]of Object.entries(I.artifacts)){
    const got=pin(a.raw);
    add(["git_blob","bytes","sha256"].every(z=>a.pin[z]===undefined||a.pin[z]===got[z]),"identity","whole bytes "+k,{expected:a.pin,actual:got});
  }
  for(const target of I.targets){
    const s=sources[target.source],a=sources[target.audit];
    for(const [name,arity] of target.endpoints){
      const sig=U.signature(s,name);
      add(sig.names.length===arity,"public","full arity "+name,{arity:sig.names.length,names:sig.names,fullType:sig.source_type});
      const call="exact Direct196Nongrowth.K3NotNineFifteenIncomingLower."+name+" "+sig.names.join(" ");
      const ci=a.indexOf(call),ei=a.lastIndexOf("\nexample",ci),slice=a.slice(ei+1),as=U.signature(slice,"","example");
      add(ci>=0&&norm(sig.source_type)===norm(as.source_type),"audit","complete applied type "+name,{sourceType:sig.source_type,auditType:as.source_type});
      add(a.includes("#print axioms Direct196Nongrowth.K3NotNineFifteenIncomingLower."+name),"audit","axiom query "+name);
      add(s.includes("#print axioms "+name),"public","source axiom query "+name);
    }
    add(!/\b(sorry|admit|axiom|unsafe)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,"")),"public","no proof hole "+target.id);
  }
  const p=sources.parentSource,a=sources.ancestorSource,s=sources.source;
  const end="end Direct196Nongrowth.K3NotNineFifteenIncomingLower\n";
  const pStart=p.indexOf("\n/-! Additive SAME incoming predecessor restrictions");
  const uStart=s.indexOf("\n/-! Uniform finite first-exit reduction");
  const scalarImport="import P196.Direct196Nongrowth.GrowingMatchedOneElevenScalar\n";
  add(pStart>0&&p.slice(scalarImport.length,pStart)+end===a,"retention","2291 whole predecessor inverse",{retainedPin:pin(a)});
  add(uStart>0&&s.slice(0,uStart)+end===p,"retention","33d3 whole2291 inverse",{retainedPin:pin(p)});
  add(sources.parentAudit.startsWith(sources.ancestorAudit),"retention","2291 complete old audit prefix");
  add(sources.audit.startsWith(sources.parentAudit),"retention","uniform complete old audit prefix");
  for(const n of ["incoming_offset_nine","incoming_offset_zero","canonical_outer_one_predecessor","physical_one_seven_fifteen_small_fourth_ports","global_not_nine_fifteen_nine_following"]){
    add(bare(p,n).raw===bare(a,n).raw,"reuse","literal retained declaration "+n,{reproved:false});
  }
  const bs=[
    branch(a,"global_not_nine_fifteen_nine_following"),
    branch(p,"global_not_nine_fifteen_nine_incoming"),
    branch(s,"global_not_nine_fifteen_nine_uniform_exit")
  ];
  for(let i=1;i<bs.length;i++){
    add(eq(bs[i-1].head,bs[i].head)&&bs[i-1].witnesses===bs[i].witnesses&&eq(bs[i-1].history,bs[i].history),"retention","SAME head/witness/history "+i);
    add(bs[i].conclusion.op==="∧"&&eq(bs[i].conclusion.left,bs[i-1].conclusion),"retention","whole conditional parent grouping "+i,{newBody:bs[i].conclusion});
  }
  const nine=prop(bare(p,"NineIncoming","def").body);
  const at=prop(bare(s,"ZeroNineIncomingAt","def").body);
  const exit=prop(bare(s,"UniformNineIncomingExit","def").body);
  add(nine.op==="∧"&&at.op==="∧"&&exit.op==="∃","definitions","three complete proposition definitions");
  add(eq(proj(nine,[2,1]),prop("p 3 = 9 * backCarry p N 3 ∧ carry p 4 = backCarry p N 3")),"projections","incoming matched pair .2.1");
  add(proj(nine,[2,2,2,2,2]).op==="→","projections","incoming ten-port implication .2.2.2.2.2");
  const continuation=proj(bs[1].conclusion,[1,1,1,1,1,1]);
  add(eq(continuation,prop("FifteenContinuation (columnSum p L) L")),"projections","uniform global full parent continuation path");
  const following=prop(bare(p,"NineFollowing","def").body);
  add(eq(proj(following,[2,2,2,2,2,2,2,2,2,1]),prop("u 4 = 9 → carry u (L - 5) = 1 ∧ T u L 4 = 0")),"projections","existing ninth-output reflected-five port");
  add(s.includes("obtain ⟨a, N, ha, hGrow, hWidth, hMap, hIncoming, _, _⟩ := hOld.2 hNine")&&s.includes("exact ⟨a, N, ha, hGrow, hWidth, hMap, hIncoming, hUniform⟩"),"witness","same incoming a/N returned");
  for(const item of I.snippets){
    const body=bare(sources[item.source],item.declaration,item.kind||"theorem").body;
    add(norm(body).includes(norm(item.text)),"proof-scope",item.label,{declaration:item.declaration,exactRequired:item.text,reason:item.reason});
  }
  const bodySpecs=[
    ["parentSource","physical_one_seven_fifteen_nine_incoming"],
    ["parentSource","canonical_one_seven_fifteen_nine_incoming"],
    ["parentSource","global_not_nine_fifteen_nine_incoming"],
    ["source","nine_zero_nine_incoming_step"],
    ["source","nine_incoming_uniform_first_exit"],
    ["source","global_not_nine_fifteen_nine_uniform_exit"]
  ];
  for(const [key,caller]of bodySpecs){
    const body=bare(sources[key],caller).body;
    for(const [callee,entry]of Object.entries(I.signatures)){
      const re=new RegExp("(?<![A-Za-z0-9_'])"+esc(callee)+"\\b","g");let m;
      while((m=re.exec(body))){
        const ss=slots(entry.signature,callee),args=[];let pos=m.index+callee.length;
        for(let i=0;i<ss.length;i++){const t=tok(body,pos);args.push(t.value);pos=t.end;}
        const subst={},applied=[];
        for(let z=0;z<ss.length;z++){const x=ss[z];applied.push({position:z+1,parameter:x.name,argument:args[z],instantiatedType:U.replaceNames(x.type,subst)});subst[x.name]="("+args[z]+")";}
        const c={caller,callee,source:entry.artifact,signature:entry.signature.source_type,args,applied,site:body.slice(m.index,pos)};
        calls.push(c);
        add(args.length===ss.length,"applications",caller+" → "+callee,{arity:ss.length,arguments:applied});
      }
    }
  }
  for(const ex of I.callExpectations){
    const cc=calls.filter(c=>c.caller===ex.caller&&c.callee===ex.callee);
    add(cc.some(c=>eq(c.args.map(norm),ex.args.map(norm))),"exact-operands",ex.caller+" exact "+ex.callee,{expected:ex.args,actual:cc.map(c=>c.args)});
  }
  for(const [callee,expected]of Object.entries(I.callCounts)){
    add(calls.filter(c=>c.callee===callee).length===expected,"coverage","complete new applications "+callee,{expected,actual:calls.filter(c=>c.callee===callee).length});
  }
  for(const c of I.affineCertificates){
    add(c.terms.every(t=>t.kind!=="ge"||t.weight>=0),"new-affine","nonnegative inequality weights "+c.label);
    const all=new Set(c.target.map(x=>x[0]));
    for(const v of c.terms)for(const [n]of v.polynomial)all.add(n);
    const actual={};for(const n of all)actual[n]=0n;
    for(const t of c.terms)for(const[n,z]of t.polynomial)actual[n]+=BigInt(t.weight)*BigInt(z);
    const target=Object.fromEntries(c.target.map(([n,z])=>[n,BigInt(z)]));
    add([...all].every(n=>actual[n]===(target[n]||0n)),"new-affine",c.label,{certificate:c,actual:Object.fromEntries(Object.entries(actual).map(([k,v])=>[k,String(v)]))});
  }
  for(const a of I.logicalCertificates){
    add(a.sourceAnchor.every(x=>s.includes(x)||p.includes(x)),"new-logical",a.label,{premises:a.premises,derivation:a.derivation,scope:a.scope});
  }

  const delta=JSON.parse(sources.repairDelta),prior=sources.uniformPrior;
  add(prior.split(delta.before).length===2&&s.split(delta.after).length===2,"repair","least-index unique forward and inverse spans");
  add(prior.replace(delta.before,delta.after)===s&&s.replace(delta.after,delta.before)===prior,"repair","least-index whole-source exact forward/inverse");
  for(const n of ["nine_incoming_uniform_first_exit","global_not_nine_fifteen_nine_uniform_exit"]){
    add(U.signature(s,n).source_type===U.signature(prior,n).source_type,"repair","public full type literal "+n);
  }
  add(bare(s,"global_not_nine_fifteen_nine_uniform_exit").body===bare(prior,"global_not_nine_fifteen_nine_uniform_exit").body,"repair","global8 proof literal");
  add(bare(s,"nine_zero_nine_incoming_step").raw===bare(prior,"nine_zero_nine_incoming_step").raw,"repair","matched step literal");
  add(pin(sources.audit).git_blob===delta.unchangedAudit.git_blob,"repair","whole audit unchanged");
  add(!/\bNat\.find(?:_spec|_min')?\b/.test(bare(s,"nine_incoming_uniform_first_exit").body),"repair","Nat.find family removed");
  add(delta.after.includes("induction b using Nat.strongRecOn with")&&delta.after.includes("exact ih k hkb hk")&&delta.after.includes("exact hEarlier ⟨k, hkb, hk⟩"),"repair","least-index proof has strict smaller-witness and minimal branches");
  const terms=JSON.parse(sources.argumentHistory);
  add(sources.uniformR0.replace(terms.old,terms.new)===prior&&prior.replace(terms.new,terms.old)===sources.uniformR0,"history","prior direct-term correction exact whole inverse");
  const gap=JSON.parse(sources.apiGap);
  add(gap.comparisonsExecuted===0&&gap.nativeInvocations===0&&gap.sourceMutations===0,"history","static API observation preserved before comparison");
  const banned=/\bNat\.find(?:_spec|_min')?\b/;
  const unresolved=banned.test(bare(s,"nine_incoming_uniform_first_exit").body);
  findings.push(...I.findings);
  if(unresolved)findings.push({id:"api-provider-gap",status:"BLOCKED_SOURCE_API",description:"Nat.find family provider not established in the held Std/P196 import cone. Exact original source and API gap receipt retained."});
  const byTarget={
    incoming2291:{status:failures.length?"REVIEW_FAILURE":"PASS_SOURCE_REVIEW",source:I.artifacts.parentSource.pin,audit:I.artifacts.parentAudit.pin},
    uniform:{status:unresolved?"BLOCKED_SOURCE_API":failures.length?"REVIEW_FAILURE":"PASS_SOURCE_REVIEW",source:I.artifacts.source.pin,audit:I.artifacts.audit.pin}
  };
  return {schema:"review387-incoming-nine-uniform-report-v1",status:failures.length?"FAIL":unresolved?"PARTIAL_API_BLOCKED":"PASS",
    reviewer:387,checks:rows.length,failedChecks:failures.length,findingsCount:findings.length,
    endpointStatus:byTarget,calls:calls.length,typedOperands:calls.reduce((n,c)=>n+c.args.length,0),
    auditArguments:41,rows,typedApplications:calls,findings,failures,
    qualification:I.reuse,mathematicalMeaning:"Necessary finite first-exit reduction only; no global branch contradiction or reachability converse.",
    nativeInvocations:0,sourceMutations:0,ancestorProofReplays:0};
}
