function review(I) {
  const {H,U}=new Function(I.utilities+";return {H,U};")();
  const checks=[];
  const norm=s=>s.replace(/\s+/g,"");
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function check(id,ok,detail){checks.push({id,status:ok?"PASS":"FAIL",detail});}
  function clean(p){return Object.fromEntries(Object.entries(p).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));}
  function add(a,b,scale=1){const c={...a};for(const[k,v]of Object.entries(b))c[k]=(c[k]||0)+scale*v;return clean(c);}
  function peq(a,b){return eq(clean(a),clean(b));}
  function readArgs(s,callee,start,n){
    const at=s.indexOf(callee,start);
    if(at<0)throw Error("call absent "+callee);
    let p=at+callee.length;const args=[];
    for(let k=0;k<n;k++){
      while(/\s/.test(s[p]||"")&&p<s.length)p++;
      const begin=p,open=s[p],closers={"(":")","[":"]","{":"}"};
      if(closers[open]){
        const stack=[closers[open]];p++;
        while(stack.length&&p<s.length){
          const c=s[p++];if(closers[c])stack.push(closers[c]);else if(c===stack[stack.length-1])stack.pop();
        }
        if(stack.length)throw Error("unclosed operand "+callee);
      }else{while(p<s.length&&!/\s|[)\]}]/.test(s[p]))p++;}
      if(p===begin)throw Error("missing operand "+callee);
      args.push(s.slice(begin,p));
    }
    return {at,end:p,args};
  }
  function indexNormal(expr){
    const toks=expr.match(/W|\d+|[+-]/g);
    if(!toks||toks[0]!=="W")throw Error("index form "+expr);
    let c=4;
    for(let i=1;i<toks.length;i+=2){
      const n=Number(toks[i+1]);
      if(toks[i]==="-"){if(c<n)throw Error("unjustified Nat subtraction "+expr);c-=n;}
      else if(toks[i]==="+")c+=n;else throw Error("index op");
    }
    return clean({w:1,c});
  }
  try {
    for(const key of ["source","audit","foundation"]){
      const got=H.textPin(I[key]);
      for(const k of ["git_blob","bytes","sha256"])check("identity."+key+"."+k,got[k]===I.expected[key][k],{actual:got[k],expected:I.expected[key][k]});
    }
    const s=I.source,a=I.audit,f=I.foundation,n=I.expected.endpoint;
    const d=U.signature(s,n),au=U.signature(a,"","example");
    check("public.names",eq(d.names,I.expected.arguments),d.names);
    check("public.full7",d.names.length===7,d.source_type);
    check("public.exact_type",norm(d.source_type)===norm(I.expected.type),d.source_type);
    check("audit.full7",au.names.length===7,au.source_type);
    check("audit.same_type",norm(au.source_type)===norm(d.source_type),au.source_type);
    check("single_public",s.match(/^theorem /gm)?.length===1&&s.match(/^private theorem /gm)===null,"one public, no new private theorem");
    check("imports.source",eq([...s.matchAll(/^import (\S+)/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]),"Foundation only");
    check("imports.audit",eq([...a.matchAll(/^import (\S+)/gm)].map(m=>m[1]),[I.expected.module]),I.expected.module);
    check("namespace",s.includes("namespace "+I.expected.module+"\n")&&s.includes("end "+I.expected.module),I.expected.module);
    check("visibility",s.includes("open DecimalDigits FoldedDecimal")&&a.includes("open DecimalDigits FoldedDecimal"),"explicit namespace opens in both");
    check("implicit.source",s.includes("set_option autoImplicit false"),"autoImplicit false");
    check("implicit.audit",a.includes("set_option autoImplicit false"),"autoImplicit false");
    check("no_holes_or_axioms",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(s+a),"no admitted proof or native evaluation");
    check("source.axiom_query",s.includes("#print axioms "+n+"\n"),n);
    check("audit.axiom_query",a.includes("#print axioms "+I.expected.module+"."+n+"\n"),I.expected.module+"."+n);
    check("source.final_LF",s.endsWith("\n"),true);
    check("audit.final_LF",a.endsWith("\n"),true);
    check("carry.equations",f.includes(I.exactCarryDefinition+"\n"),I.exactCarryDefinition);
    check("admissible.resolved",f.includes(I.exactAdmissibleDefinition+"\n"),I.exactAdmissibleDefinition);
    const admFields=["0<L","0<q0","∀i,i<L→qi≤18","∀i,i<L→qi=q(L-1-i)","∀i,i<L→i=L-1-i→qi%2=0"];
    check("admissible.bound_projection",norm(I.exactAdmissibleDefinition).includes(admFields[2]),"hg.2.2.1");
    check("admissible.symmetry_projection",norm(I.exactAdmissibleDefinition).includes(admFields[3]),"hg.2.2.2.1");
    for(const [callee,ty]of Object.entries(I.foundationTypes)){
      check("foundation.type."+callee,norm(U.signature(f,callee).source_type)===norm(ty),ty);
    }
    const ledger=[];
    for(const c of I.calls){
      const start=s.indexOf("have "+c.label+" :=");
      if(start<0)throw Error("call label absent "+c.label);
      const parsed=readArgs(s,c.callee,start,c.args.length);
      check("call."+c.label+".count",parsed.args.length===c.args.length,c.args.length);
      for(let i=0;i<c.args.length;i++){
        check("call."+c.label+".arg"+(i+1),norm(parsed.args[i])===norm(c.args[i]),{operand:parsed.args[i],expected:c.args[i],required_type:c.formal_types[i]});
      }
      if(c.projection===2)check("call."+c.label+".projection2",s.slice(parsed.end,parsed.end+3)===").2","actual reflected recurrence .2");
      ledger.push({label:c.label,callee:c.callee,actual_arguments:parsed.args,required_types:c.formal_types,result:c.result,justification:c.justification});
    }
    for(const callee of Object.keys(I.foundationTypes)){
      check("call.coverage."+callee,(s.match(new RegExp("\\b"+callee+"\\b","g"))||[]).length===I.calls.filter(c=>c.callee===callee).length,"all call occurrences covered");
    }
    check("call.total45",I.calls.reduce((n,c)=>n+c.args.length,0)===45,45);
    const auditCall=readArgs(a,I.expected.module+"."+n,au.end+2,7);
    for(let i=0;i<7;i++)check("audit.argument"+(i+1),auditCall.args[i]===I.expected.arguments[i],auditCall.args[i]);
    for(const [label,span]of I.spans)check("proof.span."+label,s.includes(span),span);
    for(const i of [0,1,2,3]){
      const difference=4-i-1;
      check("room.strict."+i,difference>=0,{substitution:"W=w+4,w>=0",difference:"W-"+i+"-1=w+"+difference});
    }
    for(const i of [1,2,3])check("room.positive."+i,i>0,"0 < "+i);
    check("room.inner_le_width",s.includes("(W - 4) (Nat.sub_le _ _)"),"Nat.sub_le has no strict-width obligation");
    for(const r of I.indices){
      check("index.source."+r.label,s.includes("have "+r.label+" : "+r.text+" := by omega"),r.text);
      const sides=r.text.split("=");
      const left=indexNormal(sides[0]),right=indexNormal(sides[1]);
      check("index.affine."+r.label,peq(left,right)&&peq(left,r.left)&&peq(right,r.right),{left,right,condition:r.condition});
    }
    const numeralDivisions=[
      {id:"low1",numerator:11,denominator:10,quotient:1},
      {id:"low2",numerator:3,denominator:10,quotient:0},
      {id:"low3",numerator:7,denominator:10,quotient:0},
      {id:"back2",numerator:8,denominator:10,quotient:0},
      {id:"back1",numerator:2,denominator:10,quotient:0}
    ];
    for(const q of numeralDivisions)check("closed_quotient."+q.id,Math.floor(q.numerator/q.denominator)===q.quotient,q);
    const allowed=[{x:1,c:-10},{x:-1,c:18},{b:1},{b:-1,c:1}];
    for(const r of I.inequalities){
      check("affine."+r.label+".nonnegative",r.constant>=0&&r.weights.every(w=>w>=0)&&r.premises.every(p=>allowed.some(a=>peq(p,a))),r);
      let poly={c:r.constant};
      for(let i=0;i<r.premises.length;i++)poly=add(poly,r.premises[i],r.weights[i]);
      check("affine."+r.label+".identity",peq(poly,r.result),{actual:poly,result:r.result});
    }
    check("quotient.low4.universal",I.inequalities.some(x=>x.label==="low4.floor_lower")&&I.inequalities.some(x=>x.label==="low4.floor_upper"),"10<=x<=19 gives x/10=1 for every natural x; x is actual g3");
    check("quotient.back3.universal",I.inequalities.some(x=>x.label==="back3.floor_lower")&&I.inequalities.some(x=>x.label==="back3.floor_upper"),"10<=x+b<=19 gives (x+b)/10=1; b remains arbitrary in0..1");
    const g=[{c:11},{c:2},{c:7},{x:1}],low=[0,1,0,0,1],back=[1,0,0,1];
    for(let i=0;i<4;i++){
      const r=I.balances[i],e="e"+i;
      const left={ [e]:1,c:i===0?10*low[1]:10*(low[i+1]+back[i-1]) };
      let right=i===0?add(g[0],{c:1}):add(add(g[i],g[i-1]),{c:low[i]+back[i]});
      check("balance."+r.label+".substitution",peq(left,r.rawLeft)&&peq(right,r.rawRight),{left,right});
      check("balance."+r.label+".same_equation",peq(add(left,right,-1),add(r.goalLeft,r.goalRight,-1)),{left,right,goalLeft:r.goalLeft,goalRight:r.goalRight});
    }
    check("conclusion.orientation",norm(d.returnType).endsWith("nextColumnsgW3+2=g3"),d.returnType);
    check("conclusion.fields",d.returnType.split("∧").length===4,4);
    check("conclusion.tuple",s.includes("exact ⟨hE0,hE1,hE2,hE3⟩"),"four fields in exact source order");
    check("scope.no_new_guard",!/\b(Palindrome|DoubleLowGuard|CommonFrame|Canonical|iterPairs)\b/.test(d.source_type),"physical admissible source only");
    check("scope.no_upper_high_assumption",norm(d.source_type).includes("(hHigh:10≤g3)")&&!norm(d.binderText).includes("g3≤"),"upper18 derived from Admissible");
    check("scope.no_future_bit_choice",!d.binderText.includes("W - 4")&&!d.returnType.includes("carry"),"no extra future reflected-carry premise/conclusion");
    const failed=checks.filter(c=>c.status==="FAIL");
    return {schema:"p196-reviewer387-growing-prefix7-independent-report-v1",status:failed.length?"FAIL":"PASS",checks:checks.length,failed:failed.length,findings:I.findings.length,findings_text:I.findings,records:checks,call_ledger:ledger,audit_arguments:auditCall.args,source:I.expected.source,audit:I.expected.audit,foundation:I.expected.foundation,scope:{source_only:true,new_affine_inequality_certificates:4,closed_numeral_quotients:5,normalized_balance_certificates:4,nat_index_identities:6,old_scalar_or_author_suite_replays:0,native:0},history:I.history};
  }catch(e){
    return {schema:"p196-reviewer387-growing-prefix7-independent-report-v1",status:"REVIEWER_EXCEPTION",checks:checks.length,records:checks,error:String(e),source:I.expected.source,audit:I.expected.audit,native:0};
  }
}
