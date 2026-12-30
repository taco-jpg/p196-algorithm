function genuineB14Review(I){
 const obs=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass,detail=null)=>obs.push({name,pass:!!pass,detail});
 const R=(0,eval)(I.reader+"\nmakeTypeReader()");
 const H=(0,eval)(I.hash+"\n({fingerprint})");
 const inline=a=>Array.isArray(a)?(a[0]==="id"&&a[1]==="Decimal196Conjecture"?["app",["id","IsLychrel"],["num","196"]]:a.map(x=>Array.isArray(x)?inline(x):x)):a;
 const norm=a=>R.normalizer(I.types.definitions)(inline(a));
 const raw=(text,name)=>{const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(text);if(!m)throw Error("raw "+name);const tail=text.slice(m.index),n=/\n(?=(?:private )?(?:theorem|def)\s|#check |#print |end )/m.exec(tail.slice(m[0].length));return tail.slice(0,n?m[0].length+n.index:tail.length).trim();};
 const ids=new Set(),visit=a=>{if(!Array.isArray(a))return;if(a[0]==="id"&&I.types.definitions[a[1]]&&!ids.has(a[1])){ids.add(a[1]);visit(I.types.definitions[a[1]].ast);}for(const x of a)if(Array.isArray(x))visit(x);};
 const queries=s=>s.match(/^#(?:check|print axioms) .+$/gm)||[];
 try {
  const names=["same_leading_fourteen_nine_corridor","original_first_hit_complete31_fourteen_nine_join"];
  check("sole parent import",I.source.body.startsWith("import OneEightLow111FirstHitLeadingHighBoundaryCore\n")&&(I.source.body.match(/^import /gm)||[]).length===1);
  check("only two public theorems",same((R.strip(I.source.body).match(/^theorem \w+/gm)||[]).map(x=>x.slice(8)),names));
  check("no proof bypass/new axiom",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(R.strip(I.source.body)));
  check("NormalizationBridge namespace explicit",I.source.body.includes("open DecimalDigits FoldedDecimal Lychrel196 NormalizationBridge"));
  check("supported core induction spelling",I.source.body.includes("induction k using Nat.strongRecOn with")&&!I.source.body.includes("strong_induction_on"));
  for(let k=0;k<names.length;k++){
   const s=R.declaration(I.source.body,names[k]),a=R.declaration(I.audit.body,names[k]+"_literal");
   check(names[k]+" full arity",s.groups.length===[10,1][k]&&a.groups.length===[10,1][k]);
   for(let j=0;j<s.groups.length;j++){check(names[k]+" complete input "+j,s.groups[j].name===a.groups[j].name&&same(norm(s.groups[j].ast),norm(a.groups[j].ast)));visit(inline(s.groups[j].ast));}
   check(names[k]+" complete result",same(norm(s.resultAst),norm(a.resultAst)));visit(inline(s.resultAst));
   check(names[k]+" exact literal application",a.body.replace(/\s+/g," ").trim()==="by exact P196.Research.OneEightLow111FirstHitFourteenNineCorridor."+names[k]+" "+s.groups.map(g=>g.name).join(" "));
  }
  check("source query order",same(queries(I.source.body),names.flatMap(n=>["#check "+n,"#print axioms "+n])));
  check("audit query order",same(queries(I.audit.body),names.flatMap(n=>["#check "+n+"_literal","#print axioms "+n+"_literal"])));
  check("complete22 reached templates",same([...ids].sort(),Object.keys(I.types.definitions).sort())&&ids.size===22);
  for(const [name,d]of Object.entries(I.parentTypes.definitions))check("inherited whole template "+name,same(d.params,I.types.definitions[name].params)&&same(d.ast,I.types.definitions[name].ast));
  for(const name of ["NineCarryStep","HighCExitSupport","FourteenNineCorridor","FullFourteenNineJoin"]){const d=R.defFrom(I.source.body,name),t=I.types.definitions[name];check("new exact raw definition "+name,same(d.params,t.params)&&same(d.ast,t.ast));}
  const g=R.declaration(I.source.body,names[0]),pg=R.declaration(I.parent.body,"same_leading_high_boundary");
  for(let j=0;j<10;j++)check("generic original input "+j,g.groups[j].name===pg.groups[j].name&&same(norm(g.groups[j].ast),norm(pg.groups[j].ast)));
  const actual=R.declaration(I.source.body,names[1]),pa=R.declaration(I.parent.body,"original_first_hit_complete31_high_order_join");
  check("actual hnot input unchanged",same(norm(actual.groups[0].ast),norm(pa.groups[0].ast)));
  const replace=a=>Array.isArray(a)?(a[0]==="id"&&a[1]==="FullFourteenNineJoin"?["id","FullHighOrderJoin"]:a.map(x=>Array.isArray(x)?replace(x):x)):a;
  check("whole actual parent result at same witnesses",same(norm(replace(actual.resultAst)),norm(pa.resultAst)));
  const jdef=R.defFrom(I.source.body,"FullFourteenNineJoin");let jb=jdef.ast;while(jb[0]==="let")jb=jb[3];
  check("parent result retained as first conjunct",jb[0]==="op"&&jb[1]==="∧"&&same(norm(jb[2]),norm(R.parse("FullHighOrderJoin N d U L"))));
  const cd=R.defFrom(I.source.body,"FourteenNineCorridor");let cb=cd.ast;while(cb[0]==="let")cb=cb[3];
  check("b<c conclusion guard",cb[0]==="op"&&cb[1]==="→"&&same(norm(cb[2]),norm(R.parse("b<c"))));
  check("Bb14 conclusion guard",cb[3][0]==="op"&&cb[3][1]==="→"&&same(norm(cb[3][2]),norm(R.parse("B b=14"))));
  for(const copy of I.types.utility_copies){const origin=I.copyOrigins.find(x=>x.pin.git_blob_sha1===copy.origin.git_blob_sha1);check("exact zero-credit helper "+copy.name,!!origin&&raw(I.source.body,copy.name)===raw(origin.body,copy.name)&&raw(I.source.body,copy.name)===copy.text&&copy.credit===0);}
  const physical=raw(I.source.body,"physical_fourteen_nine_corridor");
  const snippets=[
   ["entry supplier once","have boundary := same_leading_high_boundary B N b c"],
   ["entry reflected bits from actual rows","fourteen_entry_bits (carry B (N-1-b)) (carry C (N-1-b))"],
   ["internal exit room","have room : c+1<N := by omega"],
   ["minimal C reflection bound","first_high_le_reflection C N c admissibleC.2.2.2.1 firstC"],
   ["closed reflected interval","have reflected : ∀ k,b≤k → k≤c → carry C (N-k)=1"],
   ["strict induction predecessor","have pLess : p<k := by dsimp only [p]; omega"],
   ["same reflected subtraction index","have index : N-1-p=N-k := by dsimp only [p]; omega"],
   ["C minimality applied at predecessor","have pLow := firstC.2.2 p pc"],
   ["same low C prefix","have lowC := carry_zero_of_low_prefix C c firstC.2.2"],
   ["both nine values retain actual row","have dNine : D k=9"],
   ["physical B row classified","have expression : (B k+carry B k)%10+(B k+carry B (N-1-k))%10=9"],
   ["physical quotient carries restored","rw [←highRow,←lowRow] at state"],
   ["adjacent actual reflected alignment","have index : N-1-k=N-(k+1) := by omega"],
   ["paired successor remains before c","interval (k+1) (by omega) nextBefore"],
   ["C high exit incoming zero","have cLowAt : carry C c=0 := lowC c (Nat.le_refl c)"],
   ["C exit reflected outside one","have cHighAt : carry C (N-c)=1 := reflected c (Nat.le_of_lt before) (Nat.le_refl c)"],
   ["actual D small row reused","exact smallD c cN"],
   ["exit B carry orientation restored","rw [←lowRow,←highRow] at bRange"],
   ["exit free reflected bit retained","have finalFormula : D c=2*(C c-10)+carry C (N-1-c)"],
   ["all selected endpoint fields returned","cLowAt,cHighAt,firstC.2.1,cBound,cNext,bRange,finalFormula"]
  ];
  for(const [name,text]of snippets)check(name,physical.includes(text));
  check("public generic consumes no added input",g.body.includes("intro before fourteen")&&g.body.includes("admissibleB flatB flatC smallD firstB firstC before fourteen"));
  check("actual original attachment once",(actual.body.match(/original_first_hit_complete31_high_order_join/g)||[]).length===1);
  check("same origin and31 data forwarded",actual.body.includes("attach origin A P U V W L i dP sameTime data canonical row"));
  check("whole joined actual result retained",actual.body.includes("refine ⟨joined,?_⟩"));
  check("B/C high choices separately quantified",actual.body.includes("intro b c firstB firstC"));
  check("original31 high-small fields selected",actual.body.includes("hcB,hcC,smallD,_hPhase,_hBoundary,_hFuture"));
  check("C/D final row has actual free bit",I.source.body.includes("D c=2*(C c-10)+carry C (N-1-c)"));
  check("cycles not converted to a contradiction",I.source.body.includes("exact B carry transitions permit cycles")&&I.source.body.includes("no distance bound or global"));
  for(const member of I.members){const fp=H.fingerprint(member.body);check("whole current member "+member.path,fp.bytes===member.pin.bytes&&fp.sha256===member.pin.sha256&&fp.git_blob_sha1===member.pin.git_blob_sha1);const row=I.carrier.files[member.path];check("carrier member "+member.path,!!row&&row.text===member.body&&same(row.pin,member.pin));}
  for(const [key,record]of Object.entries(I.sidecars)){const fp=H.fingerprint(record.body);check("whole sidecar "+key,same(fp,record.pin));}
  for(const field of ["source","full_audit","main","carrier","index","readback"]){const got=I.descriptor[field],wanted=I.bindings[field];check("descriptor exact "+field,same(got,wanted));}
  check("descriptor source-only authority",I.descriptor.status==="SOURCE_ONLY_GENUINE_REVIEW_AND_NATIVE_PENDING"&&I.descriptor.native===0&&I.descriptor.authority.native_admission===null);
  check("correct genuine parent join",I.descriptor.parent_genuine_peer===I.parentPeer.pin.git_blob_sha1&&I.descriptor.parent_native_status==="PENDING_NOT_ASSERTED");
  check("author evidence kept distinct",I.descriptor.current_author_comparisons===110&&I.descriptor.closed_necessary_scalar_cells===268);
  for(const origin of I.origins){const fp=H.fingerprint(origin.body);check("whole dependency "+origin.name,fp.bytes===origin.pin.bytes&&fp.sha256===origin.pin.sha256&&fp.git_blob_sha1===origin.pin.git_blob_sha1);}
  return {schema:"p196-genuine-current-source-comparisons-v1",status:obs.every(x=>x.pass)?"PASS":"FAIL",checks:obs.length,observations:obs,author_suite_executed:false,scalar_suite_executed:false,native:false};
 }catch(e){return {schema:"p196-genuine-current-source-comparisons-v1",status:"OBSERVER_ERROR",error:String(e),checks:obs.length,observations:obs,author_suite_executed:false,native:false};}
}