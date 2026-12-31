function reviewCurrentLowBeforeHigh(I) {
  const H = I.hash, R = I.reader, T = I.types, S = I.source, A = I.audit;
  const rows = [];
  const add = (name, pass, detail) => rows.push({name, pass: !!pass, ...(detail===undefined?{}:{detail})});
  const eq = (name,x,y) => add(name,JSON.stringify(x)===JSON.stringify(y));
  const pinOK = (text,pin) => {const p=H.fingerprint(text);return p.bytes===pin.bytes&&p.sha256===pin.sha256&&p.git_blob_sha1===pin.git_blob_sha1;};
  const fix = a => {if(!Array.isArray(a))return a;if(a[0]==="id"&&a[1]==="Decimal196Conjecture")return ["app",["id","IsLychrel"],["num","196"]];return a.map(x=>Array.isArray(x)?fix(x):x);};
  const norm = a => R.normalizer(T.definitions)(fix(a));
  const bind = (gs,a) => gs.reduceRight((b,g)=>["bind","∀",g.name,g.ast,b],a);
  const allType = d => bind(d.groups,d.resultAst);
  const alpha = (a,params=[]) => R.normalizer({})(params.reduceRight((b,n)=>["bind","∀",n,null,b],a));
  const defEq = (name,x,y) => eq(name,alpha(x.ast,x.params),alpha(y.ast,y.params));
  const rawDecl = (text,name) => {
    const m=new RegExp("^(?:private )?(?:theorem|def)\\s+"+name+"\\b","m").exec(text);
    if(!m)throw Error("missing declaration "+name);
    const rest=text.slice(m.index), next=/\n(?=(?:private )?(?:theorem|def)\s|#check |#print |end )/m.exec(rest);
    return rest.slice(0,next?next.index:rest.length).trim();
  };
  for(const [path,r] of Object.entries(I.carrier.files))add("whole current carrier member: "+path,pinOK(r.text,r.pin));
  for(const [name,r] of Object.entries(I.sidecars))add("whole handoff sidecar: "+name,pinOK(r.body,r.pin));
  for(const [role,r] of Object.entries(I.origins))add("whole direct origin: "+role,pinOK(r.body,r.pin));
  eq("current source standalone/carrier",I.origins.current_source.body,S);
  eq("current audit standalone/carrier",I.origins.current_full_audit.body,A);
  eq("descriptor source pin",I.descriptor.source,I.sourcePin);
  eq("descriptor full audit pin",I.descriptor.full_audit,I.auditPin);
  eq("descriptor main member pin",I.descriptor.main,I.carrier.files["CURRENT_AUTHOR_REPORT.json"].pin);
  eq("index current member paths",I.index.current_files.map(x=>x.path).sort(),Object.keys(I.carrier.files).sort());
  add("all author current readbacks retained",I.readback.all_pass===true&&I.readback.current_files.length===10&&I.readback.current_files.every(x=>x.whole_git_readback&&x.carrier_exact));
  eq("complete inherited definition count",Object.keys(I.inherited.definitions).length,22);
  eq("complete current definition count",Object.keys(T.definitions).length,26);
  for(const [name,d] of Object.entries(T.definitions)) {
    if(d.raw_definition) {
      const raw=name==="IsLychrel"?d.raw_definition.replace("¬ Palindrome (orbit n k)","(Palindrome (orbit n k) → False)"):d.raw_definition;
      defEq("raw template AST: "+name,R.defFrom(raw,name),d);
    }
    if(I.inherited.definitions[name])defEq("unchanged inherited template: "+name,d,I.inherited.definitions[name]);
  }
  for(const n of ["Matched","NineBoundary"])defEq("accepted literal template authority: "+n,T.definitions[n],I.supplement.templates[n]);
  const originDefinitions=[
    ["SmallCCarryStep",S],["LowBeforeHighSwitchFrame",S],["LowBeforeHighSwitch",S],["FullLowBeforeHighJoin",S],
    ["NineCarryStep",I.origins["direct B14 parent source"].body],["HighCExitSupport",I.origins["direct B14 parent source"].body],
    ["FourteenNineCorridor",I.origins["direct B14 parent source"].body],["FullFourteenNineJoin",I.origins["direct B14 parent source"].body],
    ["LeadingHighBoundary",I.origins["original leading-boundary API"].body],["FirstHigh",I.origins["original297 exact unchanged helper"].body]
  ];
  for(const [n,b] of originDefinitions)defEq("defining source/template join: "+n,R.defFrom(b,n),T.definitions[n]);
  const publics=["same_low_before_high_switch","original_first_hit_complete31_low_before_high_switch_join"];
  const reached=new Set();
  function visit(a,active=new Set()) {
    if(!Array.isArray(a))return;
    if(a[0]==="id"&&T.definitions[a[1]]) {
      const n=a[1];reached.add(n);
      if(!active.has(n)){const b=new Set(active);b.add(n);visit(T.definitions[n].ast,b);}
    }
    for(const x of a)if(Array.isArray(x))visit(x,active);
  }
  for(let i=0;i<publics.length;i++) {
    const n=publics[i],s=R.declaration(S,n),a=R.declaration(A,n+"_literal");
    eq("source caller arity: "+n,s.groups.length,[10,1][i]);
    eq("literal caller arity: "+n,a.groups.length,[10,1][i]);
    for(let k=0;k<s.groups.length;k++)eq("full caller type "+n+"/"+k,norm(bind(s.groups.slice(0,k),s.groups[k].ast)),norm(bind(a.groups.slice(0,k),a.groups[k].ast)));
    eq("entire expanded result: "+n,norm(allType(s)),norm(allType(a)));
    eq("literal exact supplied endpoint: "+n,a.body.replace(/\s+/g," ").trim(),"by exact P196.Research.OneEightLow111FirstHitLowBeforeHighSwitch."+n+" "+s.groups.map(g=>g.name).join(" "));
    visit(fix(allType(s)));
  }
  eq("all reached templates",Array.from(reached).sort(),T.reached.slice().sort());
  eq("source public declaration inventory",Array.from(R.strip(S).matchAll(/^theorem\s+(\w+)/gm),x=>x[1]),publics);
  eq("audit public declaration inventory",Array.from(R.strip(A).matchAll(/^theorem\s+(\w+)/gm),x=>x[1]),publics.map(n=>n+"_literal"));
  const queries=text=>R.strip(text).split("\n").filter(x=>/^#(?:check|print)\b/.test(x)).map(x=>x.trim());
  eq("source four query commands",queries(S),publics.flatMap(n=>["#check "+n,"#print axioms "+n]));
  eq("audit four query commands",queries(A),publics.flatMap(n=>["#check "+n+"_literal","#print axioms "+n+"_literal"]));
  eq("sole source import",R.strip(S).match(/^import .+$/gm),["import OneEightLow111FirstHitFourteenNineCorridorCore"]);
  eq("sole audit import",R.strip(A).match(/^import .+$/gm),["import OneEightLow111FirstHitLowBeforeHighSwitchCore"]);
  add("source and audit contain no new proof escape",![S,A].some(x=>/\b(sorry|admit|native_decide|unsafe)\b/.test(R.strip(x))));
  add("no unsupported by_contra or reserved local binder",!/\bby_contra\b|(?:have|let|rcases)\s+(?:match|matches|repeat|prefix)\b/.test(R.strip(S)));
  add("NormalizationBridge explicitly opened",/^open .*NormalizationBridge/m.test(S));
  const parent=I.origins["direct B14 parent source"].body;
  const old=R.declaration(parent,"original_first_hit_complete31_fourteen_nine_join");
  const cur=R.declaration(S,publics[1]);
  function mapName(a,from,to){if(!Array.isArray(a))return a;if(a[0]==="id"&&a[1]===from)return["id",to];return a.map(x=>Array.isArray(x)?mapName(x,from,to):x);}
  eq("whole original first-hit telescope/result preserved",norm(mapName(allType(cur),"FullLowBeforeHighJoin","FullFourteenNineJoin")),norm(allType(old)));
  let join=T.definitions.FullLowBeforeHighJoin.ast,lets=[];
  while(join[0]==="let"){lets.push([join[1],join[2]]);join=join[3];}
  add("whole parent is first conjunct",join[0]==="op"&&join[1]==="∧");
  let left=join[2];for(let k=lets.length-1;k>=0;k--)left=["let",lets[k][0],lets[k][1],left];
  eq("expanded whole B14 parent first conjunct",norm(left),norm(R.parse("FullFourteenNineJoin N d U L")));
  eq("same generic existing boundary telescope",norm(bind(R.declaration(S,publics[0]).groups,["id","True"])),norm(bind(R.declaration(I.origins["original leading-boundary API"].body,"same_leading_high_boundary").groups,["id","True"])));
  const bySha={};for(const r of Object.values(I.origins))bySha[r.pin.git_blob_sha1]=r.body;
  for(const c of T.zero_credit_private_copies){
    const own=rawDecl(S,c.name),oldText=rawDecl(bySha[c.origin.git_blob_sha1],c.name);
    eq("exact zero-credit helper: "+c.name,own,oldText);
    add("zero-credit helper retained pin: "+c.name,pinOK(own,c.text_pin)&&c.new_credit===0);
  }
  const old297=I.origins["original297 exact unchanged helper"].body,current297=I.origins["current297 repair source"].body;
  for(const n of Array.from(R.strip(old297).matchAll(/^theorem\s+(\w+)/gm),m=>m[1]))eq("current297 public type unchanged: "+n,norm(allType(R.declaration(old297,n))),norm(allType(R.declaration(current297,n))));
  eq("copied bit helper matches repaired297",rawDecl(S,"bounded_bit"),rawDecl(current297,"bounded_bit"));
  const admission=JSON.parse(I.origins["actual295 admission"].body);
  eq("actual295 admitted status",admission.status,"ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
  eq("actual295 defining source",admission.source.git_blob_sha1,"5471ad2fd45fda44fdfe7eed29ac4416e59b58cb");
  eq("parent source-only qualification retained",T.parent_native_status,"PENDING_NOT_ASSERTED");
  const body=R.declaration(S,"physical_low_before_high_switch").body;
  const count=(s,re)=>(s.match(re)||[]).length;
  eq("same leading boundary called once",count(body,/\bsame_leading_high_boundary\b/g),1);
  eq("first switch selected once internally",count(body,/\bfirst_zero_one_switch\b/g),1);
  add("switch uses actual reflected C",body.includes("first_zero_one_switch (fun k => carry C (N-k)) b c"));
  add("switch guards derived from actual endpoint rows",body.includes("startZero finishOne")&&body.includes("change carry C (N-(p+1))=1 at turnOne"));
  add("room internally derived from first-C symmetry",body.includes("first_high_le_reflection C N c")&&body.includes("have room : c+1<N := by omega"));
  add("low-C strip includes the selected switch p",body.includes("have strip : ∀ k,b≤k → k≤p"));
  add("earlier strip uses strict k<p",body.includes("have earlier : ∀ k,b≤k → k<p"));
  add("nine-tail interval permits an empty tail",body.includes("have tailRows : ∀ k,p<k → k<c"));
  add("reflected induction reaches same c",body.includes("have byDistance : ∀ d,p+1+d≤c")&&body.includes("have reflectedStates : ∀ k,p<k → k≤c"));
  add("paired transitions use actual next carry correlation",body.includes("rw [index] at following")&&body.includes("nine_carry_step_pair (B k) (carry B k) (carry B (N-k))"));
  add("endpoint derives outgoing C and exact D",body.includes("have lastNext : carry C (c+1)=1")&&body.includes("have lastD : nextColumns C N c=2*(C c-10)+carry C (N-1-c)"));
  const attach=cur.body;
  eq("whole parent called exactly once",count(attach,/\boriginal_first_hit_complete31_fourteen_nine_join\b/g),1);
  add("same t N d retained",attach.includes("refine ⟨t,N,d,ht,hcan,hfirst,hpal,?_⟩"));
  add("same original31 and actual origin passed intact",attach.includes("attach origin A P U V W L i dP sameTime data canonical row"));
  add("whole parent result retained before appended claim",attach.includes("refine ⟨joined,?_⟩"));
  add("new result consumes existing admissibility and flat/small guards",attach.includes("(L+1) b c hB hcB hcC smallD firstB firstC"));
  const reduced=JSON.parse(I.carrier.files["CURRENT_NEW_SCALAR_DATA.json"].text);
  return {schema:"p196-independent-current-source-comparisons-v1",reviewer:"logical952",module:T.module,source:I.sourcePin,full_audit:I.auditPin,comparisons:rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),all_pass:rows.every(x=>x.pass),reached_templates:Array.from(reached).sort(),retained_only:{author_comparisons:142,author_scalar_cells:88,author_applicable_cells:29,parent_peer:"137/20",reduced_control_is_not_original31_or_actual196:true},executions:{author_checker:0,author_scalar_suite:0,old_suite:0,native:0,provider:0,workflow:0,ref:0}};
}