(function check(I,H,U){
  const checks=[];
  const norm=s=>s.replace(/\s+/g,"");
  function ck(id,pass,evidence){checks.push({id,pass:!!pass,evidence});}
  function same(a,b){return norm(a)===norm(b);}
  function bare(raw,name){return U.decl(raw,name).trimEnd();}
  function args(s){
    const out=[];let cur="",stack=[];const close={")":"(","]":"[","}":"{"};
    for(const c of s.trim()){
      if(/\s/.test(c)&&!stack.length){if(cur){out.push(cur);cur="";}continue;}
      cur+=c;
      if("([{".includes(c))stack.push(c);
      else if(")]}".includes(c)){if(stack.pop()!==close[c])throw Error("argument brackets");}
    }
    if(cur)out.push(cur);if(stack.length)throw Error("argument stack");return out;
  }
  const S=I.source.raw,A=I.audit.raw,P="numeric_after_two_ne_two_five_seventeen_fourteen_fifteen";
  for(const [name,f] of Object.entries({...I.files,selectedSource:I.source,selectedAudit:I.audit})){
    const p=H.textPin(f.raw);
    ck("pin:"+name,["bytes","sha256","git_blob"].every(k=>p[k]===f.pin[k]),p);
  }
  ck("schema",I.schema==="p196-earlier-sole-child-rank-author-input-v1",I.schema);
  const imports=[...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  ck("exact import cone",JSON.stringify(imports)===JSON.stringify(["P196.Direct196Nongrowth.FourEarlierFifteenPredecessors","P196.Direct196Nongrowth.EarlierFiveAncestryCuts"]),imports);
  ck("source-only marker",S.includes("SOURCE_ONLY_UNCOMPILED"),"selected source annotation");
  ck("no proof holes",!/(?:\bsorry\b|\badmit\b|\baxiom\s|\bunsafe\b|\bnative_decide\b)/.test(S+"\n"+A),"lexical scan of selected pair");
  ck("one public",JSON.stringify([...S.matchAll(/^theorem (\S+)/gm)].map(m=>m[1]))===JSON.stringify([P]),P);
  ck("three private helpers",JSON.stringify([...S.matchAll(/^private theorem (\S+)/gm)].map(m=>m[1]))===JSON.stringify(["saved_complete_row","saved_rank_zero","current_width"]),"saved row, saved lookup, derived width");
  ck("namespace",S.includes("namespace P196.Direct196Nongrowth.FourEarlierRankZeroExclusion"),"exact module namespace");
  const pub=U.signature(S,P),audit=U.signature(A,"","example");
  ck("public8 arity",pub.names.length===8,pub.names);
  ck("public8 order",pub.names.join(" ")==="n t hn ht d L hd hL",pub.names);
  const expected="(n t : Nat) (hn : 0 < n) (ht : 2 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) : wordPrefix (columnSum d L) 5 ≠ [2,5,17,14,15]";
  ck("public exact type",same(pub.source_type,expected),pub.source_type);
  ck("whole imported audit type",same(pub.source_type,audit.source_type),audit.source_type);
  ck("audit8 order",audit.names.join(" ")===pub.names.join(" "),audit.names);
  ck("audit full application",norm(A).includes(norm("exact P196.Direct196Nongrowth.FourEarlierRankZeroExclusion."+P+" n t hn ht d L hd hL")),"all8 arguments");
  ck("source axiom query",S.includes("#print axioms "+P),"unexecuted axiom audit command");
  ck("imported axiom query",A.includes("#print axioms P196.Direct196Nongrowth.FourEarlierRankZeroExclusion."+P),"unexecuted fully-qualified query");

  const providerExpected={
    canonical_admissible:"(n : Nat) (d : Nat → Nat) (L : Nat) (hc : Canonical n d L) : Admissible L (columnSum d L)",
    canonical_exists:"(n : Nat) (hn : 0 < n) : ∃ d L, Canonical n d L",
    orbit_positive:"(n : Nat) (hn : 0 < n) (k : Nat) : 0 < Lychrel196.orbit n k",
    representation_next:"(n : Nat) (d q : Nat → Nat) (L : Nat) (hcan : Canonical n d L) (hrep : ∀ i, i < L → columnSum d L i = q i) : ∃ e, Canonical (Lychrel196.step n) e (nextWidth q L) ∧ ∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i",
    canonical_columns_agree:"(n : Nat) (d e : Nat → Nat) (L W : Nat) (hd : Canonical n d L) (he : Canonical n e W) : L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i",
    actual_mem_prefixPredecessors:"(q : Nat → Nat) (L k : Nat) (ha : Admissible L q) (hk0 : 0 < k) (hk : k ≤ L) : wordPrefix q k ∈ SevenColumn.prefixPredecessors (wordPrefix (nextColumns q L) k)"
  };
  for(const api of I.api_headers){
    const sig=U.signature(I.files[api.role].raw,api.name);
    ck("provider type:"+api.name,same(sig.source_type,providerExpected[api.name]),sig.source_type);
    ck("provider arity:"+api.name,sig.names.length===api.arity,{expected:api.arity,actual:sig.names.length});
  }
  const width=U.signature(S,"current_width");
  ck("private width full5",width.names.length===5&&same(width.returnType,"7 ≤ L"),width.source_type);
  const time=U.signature(I.files.earlier.raw,"numeric_time_le_rank");
  const expectedTime="(tree : RankTree) (hrows : CheckedRows tree SevenColumn.prefixPredecessors) (hwidths : tree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true)) (n : Nat) (hn : 0 < n) (t : Nat) : ∀ (d : Nat → Nat) (L r : Nat), Canonical (orbit n t) d L → 5 ≤ L → lookup tree (wordPrefix (columnSum d L) 5) = some r → t ≤ r";
  ck("accepted full12 time type",same(time.source_type,expectedTime),time.source_type);
  ck("rank rows unchanged API",same(U.signature(I.files.earlier.raw,"checked_rows").returnType,"CheckedRows rankTree SevenColumn.prefixPredecessors"),"existing source proof reused, not executed");
  ck("rank widths unchanged API",same(U.signature(I.files.earlier.raw,"checked_widths").returnType,"rankTree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true)"),"existing source proof reused, not executed");

  for(const c of I.calls){
    ck("call exists:"+c.name,norm(S).includes(norm(c.call)),{call:c.call,fact:c.fact,origin:c.origin});
    const actual=args(c.call).slice(1);
    ck("call arity:"+c.name,actual.length===c.args.length,{actual:actual.length,expected:c.args.length});
    c.args.forEach((x,i)=>ck("operand:"+c.name+":"+i,same(actual[i]||"",x),{argument:actual[i],expected:x}));
    const arity=c.provider==="earlier"?12:c.provider==="selected"?width.names.length:U.signature(I.files[c.provider].raw,c.theorem).names.length;
    ck("call provider arity:"+c.name,arity===c.args.length,{arity,operands:c.args.length});
  }

  const donor=I.files.transportDonor.raw.slice(I.donor_span.start,I.donor_span.end);
  ck("literal canonical transport",S.includes(donor),{pin:H.textPin(donor),donor:I.files.transportDonor.pin.git_blob});
  ck("transport span identity",["bytes","sha256","git_blob"].every(k=>H.textPin(donor)[k]===I.donor_span.pin[k]),I.donor_span);
  ck("same predecessor witness",S.includes("canonical_exists (orbit n (t-1)) (orbit_positive n hn (t-1))"),"literal t−1 orbit");
  ck("same step shift",S.includes("have hshift : t-1+1 = t := by omega")&&S.includes("change orbit n (t-1+1) = orbit n t"),"guard t≥2 is already a caller");
  ck("same canonical current",S.includes("have hdStep : Canonical (step (orbit n (t-1))) d L := by\n    rw [hstep]\n    exact hd"),"same d,L and current integer");
  ck("canonical equality orientation",S.includes("(hrep i (by omega)).symm.trans (hcols i (by omega))"),"nextColumns = represented columns = original columns");
  ck("no total row equality",!S.includes("funext"),"only bounded columns0..4");
  for(let i=0;i<5;i++)ck("bounded prefix coordinate:"+i,S.includes("hagree "+i+" (by omega)"),{i,bound:"i≤4<7≤L"});
  ck("finite word provider",I.files.actualPrefix.raw.includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k")&&I.files.actualPrefix.raw.includes("| n + 1 => q start :: segment q (start + 1) n"),"getD and five-column equality reduce definitionally");
  ck("symmetry projection",S.includes("ha.2.2.2.1 1 (by omega)")&&I.files.foundation.raw.includes("(∀ i, i < L → q i = q (L - 1 - i))"),"exact admissibility field");
  ck("coefficient5",S.includes("have h1 : q 1 = 5 := congrArg (fun xs : List Nat => xs.getD 1 0) hroot"),"index1");
  ck("coefficient14",S.includes("have h3 : q 3 = 14 := congrArg (fun xs : List Nat => xs.getD 3 0) hroot"),"index3");
  ck("coefficient15",S.includes("have h4 : q 4 = 15 := congrArg (fun xs : List Nat => xs.getD 4 0) hroot"),"index4");
  ck("width5 reflected index",5-1-1===3&&S.includes("q 1 = q 3"),"symmetry at index1");
  ck("width6 reflected index",6-1-1===4&&S.includes("q 1 = q 4"),"symmetry at index1");
  ck("no new width premise",pub.names.length===8&&!pub.binderText.includes("7 ≤")&&!pub.binderText.includes("6 ≤"),"both width bounds derived");
  ck("nextWidth definition",norm(U.decl(I.files.foundation.raw,"nextWidth")).includes(norm("if carry q L = 0 then L else L + 1")),"both branches retained");
  ck("both next widths",S.includes("unfold nextWidth at hw\n    split at hw <;> omega"),"nongrowing and growing predecessor");

  const row=bare(S,"saved_complete_row"),rank=bare(S,"saved_rank_zero");
  ck("saved row full0",U.signature(S,"saved_complete_row").names.length===0,"imported checked_rows specialization");
  ck("saved row exact type",same(U.signature(S,"saved_complete_row").returnType,"SevenColumn.prefixPredecessors [2,5,17,14,15] = [[1,2,18,16,17]]"),"selected singleton row");
  ck("saved row table literal",I.files.tableSource.raw.includes("([2, 5, 17, 14, 15], [[1, 2, 18, 16, 17]])"),"first existing row");
  ck("saved row projection",row.includes("List.all_eq_true.mp")&&row.includes("FourEarlierFifteenPredecessors.checked_rows")&&row.includes("hmember"),"certificate projection, not inverse computation");
  ck("table exact checked API",same(U.signature(I.files.tableSource.raw,"checked_rows").returnType,"fifteenRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true"),"whole15 source certificate reused");
  ck("new decide scope",(S.match(/\bdecide\b/g)||[]).length===2,"only first-row membership and numeric0<5");
  ck("rank-zero full0",U.signature(S,"saved_rank_zero").names.length===0,"no new assumptions");
  ck("rank-zero exact type",same(U.signature(S,"saved_rank_zero").returnType,"lookup EarlierFiveAncestryCuts.rankTree [1,2,18,16,17] = some 0"),"accepted literal node");
  ck("accepted node present",I.files.earlier.raw.includes("(RankTree.node 2626957 [1,2,18,16,17] 0\n  RankTree.empty\n  RankTree.empty)"),"literal old rank0 leaf read, its certificate not executed");
  ck("lookup definitional proof",rank.endsWith(":= rfl"),"no old row theorem proof copied");
  ck("singleton extraction",S.includes("rw [hroot, saved_complete_row] at hmem")&&S.includes("List.mem_singleton.mp hmem"),"existing actual membership selects sole child");
  ck("child rank substitution",S.includes("rw [hchild]\n    exact saved_rank_zero"),"same predecessor q");
  ck("same predecessor rank input",S.includes("EarlierFiveAncestryCuts.checked_widths n hn (t-1) e W 0 he (by omega) hRank"),"all12 age operands fixed");
  ck("time contradiction close",S.includes("hRank\n  omega"),"t−1≤0 and t≥2");

  function affine(name,terms,target,contradiction=false){
    const sum={};
    for(const t of terms){
      if(t.kind==="ge"&&t.weight<0)throw Error("negative inequality weight");
      for(const [k,v] of Object.entries(t.form))sum[k]=(sum[k]||0)+t.weight*v;
    }
    const keys=[...new Set([...Object.keys(sum),...Object.keys(target)])];
    const pass=keys.every(k=>(sum[k]||0)===(target[k]||0));
    ck("affine:"+name,pass&&(!contradiction||(Object.keys(target).every(k=>k==="c"||target[k]===0)&&target.c<0)),{terms,target,contradiction});
  }
  affine("width5 contradiction",[
    {kind:"eq",weight:-1,form:{q1:1,c:-5}},
    {kind:"eq",weight:1,form:{q3:1,c:-14}},
    {kind:"eq",weight:1,form:{q1:1,q3:-1}}],{c:-9},true);
  affine("width6 contradiction",[
    {kind:"eq",weight:-1,form:{q1:1,c:-5}},
    {kind:"eq",weight:1,form:{q4:1,c:-15}},
    {kind:"eq",weight:1,form:{q1:1,q4:-1}}],{c:-10},true);
  affine("nongrowing predecessor width",[
    {kind:"eq",weight:1,form:{W:1,L:-1}},
    {kind:"ge",weight:1,form:{L:1,c:-7}},
    {kind:"ge",weight:1,form:{c:1}}],{W:1,c:-6});
  affine("growing predecessor width",[
    {kind:"eq",weight:1,form:{W:1,L:-1,c:1}},
    {kind:"ge",weight:1,form:{L:1,c:-7}}],{W:1,c:-6});
  affine("strict positive predecessor time",[
    {kind:"eq",weight:1,form:{k:1,t:-1,c:1}},
    {kind:"ge",weight:1,form:{t:1,c:-2}}],{k:1,c:-1});
  affine("rank0 age contradiction",[
    {kind:"ge",weight:1,form:{k:1,c:-1}},
    {kind:"ge",weight:1,form:{k:-1}}],{c:-1},true);
  affine("all five current coordinates",[
    {kind:"ge",weight:1,form:{L:1,c:-7}},
    {kind:"ge",weight:1,form:{i:-1,c:4}},
    {kind:"ge",weight:1,form:{c:2}}],{L:1,i:-1,c:-1});
  affine("predecessor width5 premise",[
    {kind:"ge",weight:1,form:{W:1,c:-6}},
    {kind:"ge",weight:1,form:{c:1}}],{W:1,c:-5});
  ck("Nat width dichotomy",6===5+1&&S.includes("have hwidths : L = 5 ∨ L = 6 := by omega"),"L≥5 and not L≥7 give the adjacent integer interval[5,6]");
  ck("Nat subtraction guard",pub.binderText.includes("(ht : 2 ≤ t)")&&S.includes("t-1+1 = t"),"2≤t implies1≤t, so truncated subtraction is exact");
  ck("build one unchanged",I.build.construction.builds===1&&I.build.construction.source_edits===0,I.build.construction);
  ck("no executions of old mathematics",I.qualification.inverse_replays===0&&I.qualification.rank_certificate_replays===0&&I.qualification.old_donor_comparisons===0,I.qualification);
  const failed=checks.filter(c=>!c.pass);
  return {schema:"p196-earlier-sole-child-rank-author-report-v1",status:failed.length?"FAIL":"PASS",checks:checks.length,passed:checks.length-failed.length,failed:failed.length,findings:I.findings,selected:{source:I.source.pin,audit:I.audit.pin},call_sites:I.calls.length+5+1,explicit_operands:I.calls.reduce((n,c)=>n+c.args.length,0)+10+8,new_affine_certificates:8,records:checks,qualification:I.qualification,execution_kind:"JavaScript selected-source/API and exact symbolic identity comparison; not Lean compilation"};
})
