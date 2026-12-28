function verifyGrowingTwo21(input) {
  const {H,U,bareDecl}=new Function(input.utilities+"return{H,U,bareDecl};")();
  const checks=[],certificates=[];
  function check(label,value,detail){checks.push({label,pass:!!value,...(detail===undefined?{}:{detail})});if(!value)throw Error(label);}
  const ws=s=>s.replace(/\s+/g,"");
  const pins={source:"411ecf1d0a0c04ec029fe985c0998e7b1d712aaf",audit:"7819a99a5c71e3f8a8b8a506c5dc8217bc3bac4c",supplier233:"ea571c6b5974f00d620153a11fca907e62efaf7d",supplier219:"5aba30f5cfb6f2203ce0943b2153fba67d1a6a50",donor:"4d074a92bc0ef718e8a1d958c028fbea37d5e43c",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2"};
  for(const [k,sha]of Object.entries(pins))check("immutable "+k,H.textPin(input[k]).git_blob===sha,H.textPin(input[k]));
  const name="growing_two_with_zero_future_backs_impossible";
  const sig=U.signature(input.source,name),aud=U.signature(input.audit,"audit_"+name);
  const names=["q","s","v","w","N","i","hq","hs","hv","hw","hRoom","hQGrow","hSNG","hVNG","hQS","hSV","hVW","hQPrevious","hLow","hBack","hGuard"];
  check("complete original21 arguments",JSON.stringify(sig.names)===JSON.stringify(names),sig.names);
  check("full type frozen metadata",ws(sig.source_type)===ws(input.metadata.complete_type));
  check("complete imported audit type",ws(sig.source_type)===ws(aud.source_type));
  check("False consequent",sig.returnType==="False");
  check("literal sole private helper",bareDecl(input.source,"growing_balance")===bareDecl(input.donor,"growing_balance"));
  check("two existing imports only",(input.source.match(/^import /gm)||[]).length===2&&input.source.startsWith("import P196.Direct196Nongrowth.GrowingEighteenTwelveAdjacentGuards\nimport P196.Direct196Nongrowth.NongrowingFourTenSmallFuture\n"));
  check("no placeholder or new axiom",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(input.source+"\n"+input.audit));
  check("source axiom query",input.source.includes("#print axioms P196.Direct196Nongrowth.GrowingTwoZeroFutureBacks."+name));
  check("imported axiom query",input.audit.includes("#print axioms P196.Direct196Nongrowth.GrowingTwoZeroFutureBacks."+name));
  const s233=U.signature(input.supplier233,"nongrowing_lower_one_zero_backs_guarded_small");
  const s219=U.signature(input.supplier219,"nongrowing_two_zero_backs_small");
  const scol=U.signature(input.foundation,"column_equation");
  const sgb=U.signature(input.source,"growing_balance");
  check("supplier arities12/12/2/7",JSON.stringify([s233.names.length,s219.names.length,scol.names.length,sgb.names.length])==="[12,12,2,7]");
  check("233 exact returned equality",ws(s233.returnType)===ws("s i≤4 ∧ carry s (i+1)=0 ∧ carry v (i+1)=0 ∧ v i≤9 ∧ v i=2*s i+1+backCarry s N (i+1)"));
  check("219 exact returned bound",ws(s219.returnType)===ws("s i≤4 ∧ carry s (i+1)=0 ∧ v i≤9 ∧ v i=2*s i+backCarry s N (i+1)"));
  check("Foundation exact column equation",ws(scol.returnType)===ws("output q i+10*carry q(i+1)=q i+carry q i"));
  check("growing balance exact equation",ws(sgb.returnType)===ws("nextColumns q L i+10*(carry q(i+1)+backCarry q L(i-1))=q i+q(i-1)+carry q i+backCarry q L i"));
  const guard=sig.groups.find(x=>x.startsWith("(hGuard"));
  const guard233=s233.groups.find(x=>x.startsWith("(hGuard")).replace(/\bN\b/g,"(N+1)");
  check("same current-column S guard",ws(guard)===ws(guard233));
  const calls=[
    {name:"guarded233",arity:12,source:"GrowingEighteenTwelveAdjacentGuards.nongrowing_lower_one_zero_backs_guarded_small\n      s v (N+1) i hs hv (by omega) hSNG hSV\n      ⟨hLow.2.1,hLow.2.2⟩ ⟨hBack.2.1,hBack.2.2.1⟩ hGuard",
      operands:["s","v","N+1","i","hs","hv","i<N+1 from hRoom.2","hSNG","hSV","S_low=1 and V_low=0 from hLow","S_back=0 and V_back=0 from hBack","hGuard"]},
    {name:"small219",arity:12,source:"NongrowingFourTenSmallFuture.nongrowing_two_zero_backs_small\n      v w (N+1) i hv hw (by omega) hVNG hVW\n      hLow.2.2 hBack.2.2.1 hBack.2.2.2",
      operands:["v","w","N+1","i","hv","hw","i<N+1 from hRoom.2","hVNG","hVW","V_low=0","V_back=0","W_back=0"]},
    {name:"column_equation",arity:2,source:"column_equation q i",operands:["q","i"]},
    {name:"growing_balance",arity:7,source:"growing_balance q N i hq hRoom.1 hRoom.2 hQGrow",operands:["q","N","i","hq","0<i","i<N","hQGrow"]}
  ];
  for(const c of calls){check("exact application "+c.name,ws(input.source).includes(ws(c.source)));check("operand coverage "+c.name,c.operands.length===c.arity,c.operands);}
  check("all33 supplier operands",calls.reduce((a,c)=>a+c.arity,0)===33);
  check("audit exact21 application",ws(input.audit).includes(ws("exact P196.Direct196Nongrowth.GrowingTwoZeroFutureBacks."+name+" "+names.join(" "))));
  check("rewrites use previous Q and existing ports",ws(input.source).includes(ws("rw [hQS,hQPrevious,hLow.1,hBack.1] at hQBalance\n  rw [hLow.1] at hQColumn")));
  check("no current Q reflected premise",!sig.groups.some(g=>/^\(h/.test(g)&&/backCarry q N i\s*=/.test(g)));
  check("only requested hGuard",sig.groups.filter(g=>g.startsWith("(hGuard")).length===1);
  function cert(label,rows) {
    const total={};
    for(const r of rows){
      check(label+" legal multiplier "+r.name,Number.isInteger(r.multiplier)&&(r.kind==="eq"||r.multiplier>=0));
      for(const[k,v]of Object.entries(r.vector))total[k]=(total[k]||0)+r.multiplier*v;
    }
    for(const k of Object.keys(total))if(total[k]===0)delete total[k];
    check(label+" exact negative constant",Object.keys(total).length===1&&total.one<0,total);
    certificates.push({label,rows,total,meaning:"Nonnegative inequality combination plus signed equalities has a strictly negative constant. Variables range over all Nat; no bounded enumeration."});
  }
  cert("S upper1",[
    {name:"219 V<=4",kind:"ge",multiplier:1,vector:{one:4,V:-1}},
    {name:"233 V=2S+1+backS",kind:"eq",multiplier:1,vector:{V:1,S:-2,one:-1,backS:-1}},
    {name:"integer negation S>=2",kind:"ge",multiplier:2,vector:{S:1,one:-2}},
    {name:"Nat backS",kind:"ge",multiplier:1,vector:{backS:1}}
  ]);
  cert("S lower2",[
    {name:"rewritten Q growing balance",kind:"eq",multiplier:1,vector:{S:1,qcarry:10,Q:-1,one:-2,backQ:-1}},
    {name:"rewritten Q column equation",kind:"eq",multiplier:-1,vector:{outQ:1,qcarry:10,Q:-1}},
    {name:"integer negation S<=1",kind:"ge",multiplier:1,vector:{one:1,S:-1}},
    {name:"Nat outputQ",kind:"ge",multiplier:1,vector:{outQ:1}},
    {name:"Nat current Q back",kind:"ge",multiplier:1,vector:{backQ:1}}
  ]);
  cert("contradiction",[
    {name:"S<=1",kind:"ge",multiplier:1,vector:{one:1,S:-1}},
    {name:"2<=S",kind:"ge",multiplier:1,vector:{S:1,one:-2}}
  ]);
  cert("both room operands",[
    {name:"hRoom i<N",kind:"ge",multiplier:1,vector:{N:1,i:-1,one:-1}},
    {name:"negation i<N+1",kind:"ge",multiplier:1,vector:{i:1,N:-1,one:-1}}
  ]);
  return {schema:"p196-growing-two21-author-composition-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks,check_count:checks.length,full_arity:21,supplier_operands:33,audit_operands:21,source:H.textPin(input.source),audit:H.textPin(input.audit),complete_type:sig.source_type,calls,certificates,source_corrections:0,audit_corrections:0,native:0,old_supplier_program_replays:0,dependency233:"ADMITTED_EXACT984d2a9e06216d678c4a538be0def6387c0d3280",dependency219:"SOURCE_ONLY_OR_NATIVE_RECEIPT_UNBOUND",findings:["Both existing full12 suppliers reused as exact statements; no scalar proof replay.","Only four-row same-column composition and original21 domain reviewed.","Nat output and reflected carry nonnegativity suffice; current Q reflected carry remains free.","Whole-word W admissibility and W back0 must come from the actual caller; no global entry is inferred."]};
}