function reviewFirst8(I, R, H) {
  const checks=[], dataChecks=[], notes=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function check(name,condition,detail=null,category="interface"){
    const row={name,pass:!!condition,category};if(detail!==null)row.detail=detail;
    (category==="fixed_witness"?dataChecks:checks).push(row);
    if(!condition)throw Object.assign(Error("FAILED "+name),{reviewChecks:checks,reviewDataChecks:dataChecks});
  }
  const source=I.source.body,audit=I.audit.body,parent=I.parent_source.body;
  function headerOnly(body,name){
    const c=R.strip(body),m=new RegExp("^(?:private )?(?:theorem|def)\\s+"+name+"\\b","m").exec(c);
    if(!m)throw Error("missing header "+name);let p=m.index+m[0].length;
    const ws=()=>{while(/\s/.test(c[p]||""))p++;};ws();
    while(c[p]==="("){let d=0;do{if(c[p]==="(")d++;if(c[p]===")")d--;p++;}while(d&&p<c.length);ws();}
    if(c[p]!==":")throw Error("header colon");return c.slice(m.index,p+1)+" True := by trivial";
  }
  function rawDeclaration(body,name){
    const m=new RegExp("^(?:private )?(?:theorem|def)\\s+"+name+"\\b","m").exec(body);
    if(!m)throw Error("missing declaration "+name);
    const rest=body.slice(m.index+m[0].length);
    const next=/\n(?=(?:private )?(?:theorem|def)\s|#check |#print |end )/m.exec(rest);
    return body.slice(m.index,m.index+m[0].length+(next?next.index:rest.length)).trim();
  }
  const inferred=[];
  function naturalBound(body,name){
    if(!Array.isArray(body))return false;
    if(body[0]==="bind"&&body[2]===name)return false;
    const natural=x=>x[0]==="num"||(x[0]==="id"&&["V","W","L","N"].includes(x[1]))||
      (x[0]==="op"&&["+","-","*","/","%"].includes(x[1])&&natural(x[2])&&natural(x[3]));
    if(body[0]==="op"&&["<","≤","="].includes(body[1])&&
      body[2][0]==="id"&&body[2][1]===name&&natural(body[3]))return true;
    return body.some(x=>Array.isArray(x)&&naturalBound(x,name));
  }
  function annotate(a){
    if(!Array.isArray(a))return a;
    if(a[0]==="bind"){
      let ty=a[3];
      if(ty===null){
        if(!naturalBound(a[4],a[2]))throw Error("unjustified inferred type "+a[2]);
        ty=["id","Nat"];inferred.push(a[2]);
      }
      return["bind",a[1],a[2],annotate(ty),annotate(a[4])];
    }
    return a.map(x=>Array.isArray(x)?annotate(x):x);
  }
  function allType(d){
    let a=d.resultAst;
    for(let j=d.groups.length-1;j>=0;j--)a=["bind","∀",d.groups[j].name,d.groups[j].ast,a];
    return a;
  }
  const head=R.declaration(headerOnly(I.headten_source.body,"same_complete_phase_b_transient_reflected_carries"),"same_complete_phase_b_transient_reflected_carries");
  const oldLiteral=R.declaration(headerOnly(I.headten_full_audit.body,"literal_same_complete_phase_b_transient_reflected_carries"),"literal_same_complete_phase_b_transient_reflected_carries");
  const defs={};
  for(const n of ["Admissible","Canonical"])defs[n]=R.defFrom(I.foundation.body,n);
  const palindromeRaw=/^def Palindrome \(n : Nat\) : Prop := reverse10 n = n$/m.exec(I.foundation.body);
  check("actual Foundation Palindrome defining line",!!palindromeRaw);
  defs.Palindrome={params:["n"],ast:R.parse("reverse10 n = n")};
  const ph=oldLiteral.groups.find(g=>g.name==="hPhase").ast;
  check("accepted phase expansion existential matched branch",ph[0]==="op"&&ph[1]==="∨"&&ph[2][0]==="bind"&&ph[2][1]==="∃"&&ph[2][2]==="base"&&ph[2][4][1]==="∧");
  defs.Matched={params:["A","V","i","base"],ast:ph[2][4][3]};
  for(const n of ["LowerMismatch","UpperMismatch","AncestorPhase"])defs[n]=R.defFrom(I.phase_source.body,n);
  defs.NineBoundary={params:["P","U","W","L","i"],ast:oldLiteral.groups.find(g=>g.name==="hBoundary").ast};
  const qexpr=R.parse("nextColumns (nextColumns (nextColumns U L) L) L");
  const futureOriginal=oldLiteral.groups.find(g=>g.name==="hFuture").ast;let replaced=0;
  function replace(a,from,to){if(eq(a,from)){replaced++;return to;}return a.map(x=>Array.isArray(x)?replace(x,from,to):x);}
  const future=replace(futureOriginal,qexpr,["id","Q"]);
  check("accepted complete FutureBoundary specialization occurrences",replaced===4,{occurrences:replaced});
  defs.FutureBoundary={params:["Q","L","i"],ast:future};
  const futureRound=R.normalizer(defs)(R.parse("FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L i"));
  check("FutureBoundary complete specialization round trip",eq(futureRound,R.normalizer({})(futureOriginal)));
  defs.Original31Data=R.defFrom(source,"Original31Data");
  defs.RealizedOriginal31=R.defFrom(source,"RealizedOriginal31");
  function normal(a){const nd={};for(const [n,d]of Object.entries(defs))nd[n]={params:d.params,ast:annotate(d.ast)};return R.normalizer(nd)(annotate(a));}
  for(const [h,n,app]of [
    ["hPhase","AncestorPhase","AncestorPhase A V i"],
    ["hBoundary","NineBoundary","NineBoundary P U W L i"],
    ["hFuture","FutureBoundary","FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L i"]]){
    check("accepted complete "+n+" type binding",eq(normal(R.parse(app)),normal(oldLiteral.groups.find(g=>g.name===h).ast)));
  }
  check("actual global telescope has 31 binders",head.groups.length===31&&oldLiteral.groups.length===31);
  const original=R.declaration(source,"Original31Data");
  const parts=[];let tail=defs.Original31Data.ast;while(tail[0]==="op"&&tail[1]==="∧"){parts.push(tail[2]);tail=tail[3];}parts.push(tail);
  check("Original31Data has all 24 hypotheses",parts.length===24);
  for(let j=0;j<7;j++)check("Original31 data binder "+j,eq(normal(original.groups[j].ast),normal(head.groups[j].ast))&&original.groups[j].name===head.groups[j].name);
  for(let j=0;j<24;j++)check("Original31 complete hypothesis "+head.groups[j+7].name,eq(normal(parts[j]),normal(head.groups[j+7].ast)));
  for(const n of ["Original31Data","RealizedOriginal31","admissible_of_fin","next_columns_congr_bounded","transport_table_step"])
    check("exact reused whole declaration "+n,rawDeclaration(source,n)===rawDeclaration(parent,n),null,"zero_credit_copy");
  const names=[
    "concrete_complete31_growing_image_first_palindrome",
    "complete31_growing_image_can_first_reach_palindrome_at_eight",
    "concrete_image_outside_actual196_orbit",
    "concrete_first_high_rows_before_first_palindrome"];
  const expectedArities=[0,1,2,0],types=[];
  for(let j=0;j<names.length;j++){
    const n=names[j],s=R.declaration(source,n),a=R.declaration(audit,n+"_literal");
    check("public complete arity "+n,s.groups.length===expectedArities[j]&&a.groups.length===expectedArities[j]);
    for(let k=0;k<s.groups.length;k++)check("public full input "+n+" "+k,eq(normal(s.groups[k].ast),normal(a.groups[k].ast)));
    const sn=normal(allType(s)),an=normal(allType(a));
    check("complete lexical-alpha full type "+n,eq(sn,an));
    check("literal exact theorem application "+n,a.body==="by\n  exact "+n+(s.groups.length?" "+s.groups.map(g=>g.name).join(" "):""));
    types.push({name:n,arity:s.groups.length,source_type:H.fingerprint(JSON.stringify(sn)),audit_type:H.fingerprint(JSON.stringify(an))});
  }
  const ti=JSON.parse(I.type_inputs.body),td=ti.templates;
  const params={Admissible:["N","q"],Canonical:["n","d","L"],Matched:["A","V","i","base"],AncestorPhase:["A","V","i"],NineBoundary:["P","U","W","L","i"],FutureBoundary:["Q","L","i"],Original31Data:["A","P","U","V","W","L","i"],RealizedOriginal31:["n"]};
  for(const [n,ps]of Object.entries(params)){
    let app=["id",n];for(const p of ps)app=["app",app,["id",p]];
    check("supplied complete template "+n+" from independent origins",eq(normal(app),normal(R.parse(td[n]))));
  }
  check("supplied specialized Palindrome template",eq(normal(R.parse("Palindrome (orbit n k)")),normal(R.parse(td.Palindrome))));
  const ns="P196.Research.OneEightLow111Complete31FirstEightImageGap";
  function queries(s){return R.strip(s).split("\n").filter(x=>/^#/.test(x.trim())).map(x=>x.trim());}
  const expected=names.flatMap(n=>["#check "+ns+"."+n,"#print axioms "+ns+"."+n]);
  check("source ordered eight query outputs",eq(queries(source),expected));
  check("audit ordered eight query outputs",eq(queries(audit),names.flatMap(n=>["#check "+ns+"LiteralAudit."+n+"_literal","#print axioms "+ns+"LiteralAudit."+n+"_literal"])));
  check("exact sole admitted source import",eq(source.match(/^import .+$/gm),["import HeadTenTransientReflectedCarries"]));
  check("audit exact source import",eq(audit.match(/^import .+$/gm),["import OneEightLow111Complete31FirstEightImageGapCore"]));
  check("four public theorem inventory",eq([...R.strip(source).matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),names));
  check("no new axiom or proof bypass",!/\b(sorry|admit|native_decide|implemented_by|unsafe)\b/.test(R.strip(source))&&!/^axiom\s/m.test(R.strip(source)));
  check("strict options retained",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 2048","set_option maxHeartbeats 8000000"].every(x=>source.includes(x)&&audit.includes(x)));
  const admission=JSON.parse(I.headten_admission.body);
  check("actual sole donor admission source binding",admission.status==="THREE_PASS_COMPONENT"&&admission.module==="HeadTenTransientReflectedCarries"&&eq(admission.source_binding,I.headten_source.pin));
  check("actual donor complete literal binding",eq(admission.current_full_audit_binding,I.headten_full_audit.pin));
  for(const [k,v]of Object.entries(I)){
    if(!v||typeof v.body!=="string"||!v.pin)continue;
    check("whole input fingerprint "+k,eq(H.fingerprint(v.body),v.pin),null,"custody");
  }
  const apiHeaders={};
  function headerText(body,n){
    const c=R.strip(body),m=new RegExp("^theorem\\s+"+n+"\\b","m").exec(c);
    if(!m)throw Error("API "+n);const k=c.indexOf(":=",m.index);if(k<0)throw Error("API end");
    return c.slice(m.index,k).trim();
  }
  for(const n of ["carry_congr_upto","output_congr_upto","extended_congr_upto","admissible_congr","numeric196_width_bounds","decimalLength_of_canonical","orbit_add","no_palindrome_through_100"])
    apiHeaders[n]=headerText(I.foundation.body,n);
  const compact=s=>s.replace(/\s+/g,"");
  check("actual numeric196 width bound complete conclusion",compact(apiHeaders.numeric196_width_bounds).includes("∃eW,Canonical(Lychrel196.orbit196K)eW∧K+11≤4*W∧2*W≤K+7"));
  check("actual finite100 exclusion exact scope",compact(apiHeaders.no_palindrome_through_100).includes("∀k:Nat,k≤100→¬Palindrome(orbit196k)"));
  check("actual orbit_add SAME state equation",compact(apiHeaders.orbit_add).endsWith("orbitn(a+b)=orbit(orbitna)b"));
  check("actual canonical decimalLength width equality",compact(apiHeaders.decimalLength_of_canonical).endsWith("decimalLengthn=L"));
  const nonmember=R.declaration(source,names[2]).body;
  check("nonmembership width and finite API applications",nonmember.includes("numeric196_width_bounds t")&&nonmember.includes("have width : W=21")&&nonmember.includes("have bounded : t+11≤84")&&nonmember.includes("have timeSmall : t+8≤100")&&nonmember.includes("orbit_add 196 t 8")&&nonmember.includes("no_palindrome_through_100 (t+8) timeSmall"));
  check("nonmembership does not enumerate actual196 orbit",!/decide|native_decide/.test(nonmember));
  check("universal guard refutation uses SAME closed image",R.declaration(source,names[1]).body==="by\n  exact hNoFirstEight 105999022244223199949 image_realizes31 image_first_hit.1 image_first_hit.2");
  function reverse(n){let r=0n;while(n>0n){r=10n*r+n%10n;n/=10n;}return r;}
  function digits(n){const d=[];do{d.push(Number(n%10n));n/=10n;}while(n>0n);return d;}
  function paired(d){return d.map((x,j)=>x+d[d.length-1-j]);}
  function carries(q){const c=[0];for(const v of q)c.push(Math.floor((v+c[c.length-1])/10));return c;}
  function next(q){const c=carries(q),o=q.map((v,j)=>(v+c[j])%10);if(c[q.length]!==0)o.push(c[q.length]);return paired(o);}
  function admissible(q){return q.length>0&&q[0]>0&&q.every((v,j)=>v<=18&&v===q[q.length-1-j]&&(j!==q.length-1-j||v%2===0));}
  function sourceArray(n){
    const m=new RegExp("^def "+n+" \\(i : Nat\\) : Nat :=\\s*\\(\\[([^\\]]+)\\] : List Nat\\)\\.getD i 0","m").exec(source);
    if(!m)throw Error("source finite array "+n);return m[1].split(",").map(Number);
  }
  const pred=19999922240000199958n,im=105999022244223199949n;
  const states=[pred];for(let j=0;j<9;j++)states.push(states[j]+reverse(states[j]));
  const labels=["A","P","U","T","R","Q","B","C","D"];
  const rows=states.slice(0,9).map(n=>paired(digits(n)));
  const cs=rows.map(carries),wit=JSON.parse(I.witness.body);
  const datum=(n,v,d=null)=>check(n,v,d,"fixed_witness");
  datum("actual predecessor adds to stated image",states[1]===im);
  for(let j=0;j<9;j++){
    datum("independent whole physical paired row "+labels[j],eq(rows[j],sourceArray("Witness"+labels[j])));
    datum("published witness whole row "+labels[j],eq(rows[j],wit[labels[j]]));
    if(j<8)datum("complete nextColumns map "+labels[j]+" to "+labels[j+1],eq(next(rows[j]),rows[j+1]));
  }
  datum("canonical predecessor exact digit function",eq(digits(pred),sourceArray("PredecessorDigits"))&&digits(pred).length===20);
  datum("canonical image exact digit function",eq(digits(im),sourceArray("ImageDigits"))&&digits(im).length===21);
  datum("complete stated image orbit eight transitions",eq(states.slice(1).map(String),wit.orbit));
  datum("complete stated incoming carry arrays",eq(cs.slice(0,8),wit.carries));
  const [A,P,U,T,RR,Q,B,C,D]=rows,[ca,cp,cu,ct,cr,cq,cb,cc]=cs;
  const i=15,V=20,W=21,L=22;
  const guardChecks=[
    ...rows.slice(0,7).map((r,j)=>["h"+labels[j],admissible(r)]),
    ["hWV",W===V+1],["hLW",L===W+1],["hGrowA",ca[V]===1],["hGrowP",cp[W]===1],
    ["hAP",eq(next(A),P)],["hPU",eq(next(P),U)],["hP0",P[0]===10],
    ["hcU",cu[L]===0],["hcT",ct[L]===0],["hcR",cr[L]===0],["hcQ",cq[L]===1],
    ["hcB",cb[L+1]===0],["hcC",cc[L+1]===0],["hsmall",D.every(v=>v<=9)],
    ["hPhase",A[i]===9+9*ca[V-i]&&ca[i+1]===ca[V-i]],
    ["hBoundary",i+1<W&&[1,10,8,17].includes(P[i])&&cp[i+1]===Math.floor(P[i]/10)&&cp[W-i]===Math.floor(P[i]/10)&&cu[i+1]===0&&ct[i+1]===1&&cr[i+1]===1&&cu[L-(i+1)]===1&&ct[L-(i+1)]===0&&cr[L-(i+1)]===0],
    ["hFuture",Q[i]===9&&cq[i]===1&&cb[i+1]===0&&cc[i+1]===0]
  ];
  if(guardChecks.length!==24)throw Error("guard inventory");
  for(const[n,ok]of guardChecks)datum("independent complete original31 guard "+n,ok);
  datum("first B high SAME index10 value12",B[10]===12&&B.slice(0,10).every(x=>x<=9));
  datum("first C high SAME index1 value14",C[1]===14&&C[0]<=9);
  datum("both high rows precede whole small D",B.some(x=>x>9)&&C.some(x=>x>9)&&D.every(x=>x<=9));
  datum("no palindrome at all eight earlier image positions",states.slice(1,9).every(n=>reverse(n)!==n));
  datum("first palindrome exact position8 and exact value",states[9]===59565550429092405556595n&&reverse(states[9])===states[9]);
  datum("source terminal P prefix fields",P[1]===4&&P[2]===14);
  datum("both specified initial growth widths",rows[1].length===21&&rows[2].length===22);
  check("supplied author report exact current source and audit",eq(JSON.parse(I.author_report.body).source,I.source.pin)&&eq(JSON.parse(I.author_report.body).full_literal_audit,I.audit.pin),null,"custody");
  return {schema:"p196-independent-first8-current-checks-v1",checks,data_checks:dataChecks,comparison_count:checks.length,independent_fixed_witness_count:dataChecks.length,types,api_headers:apiHeaders,nat_inference:{rule:"Only a bound index explicitly compared to a Nat numeral or V/W/L/N arithmetic receives the omitted Nat annotation; lexical binding is preserved.",occurrences:inferred.length,names:[...new Set(inferred)]},computed:{states:states.map(String),rows:Object.fromEntries(labels.map((n,j)=>[n,rows[j]])),original31_guards:guardChecks.map(([name,pass])=>({name,pass})),b:10,c:1,first_palindrome:8},notes:["This checker uses a fresh BigInt replay of the one supplied finite witness, not an actual196 orbit screen.","No author checker, audit builder, old proof suite, provider replay, or native Lean process is invoked."]};
}
