function reviewActualD1Following437(I,U){
  const checks=[],errors=[],seen=new Map(),facts={};
  const ob=(id,pass,detail)=>{checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});};
  const section=(id,f)=>{try{f();}catch(e){errors.push({section:id,error:String(e)});ob(id+".ERROR",false,String(e));}};
  const rec=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.computed_git_blob===b.computed_git_blob;
  const git=r=>typeof r==="string"?r:r?.computed_git_blob??r?.git_blob;
  const norm=s=>s.replace(/\s+/g,"");
  function auth(w,id){
    if(!w||typeof w.body!=="string"||!w.record)throw Error("missing whole wrapper "+id);
    const h=git(w.record);
    if(seen.has(h)){ob(id+".same_body_and_record",seen.get(h).body===w.body&&rec(seen.get(h).record,w.record));return;}
    const got=U.rawIdentity(U.utf8Encode(w.body,33554432));
    ob(id+".whole_bytes",rec(got,w.record),{record:got});seen.set(h,{body:w.body,record:got});
  }
  const A=I.author_input,E=I.independent_expected,S=I.supplemental;
  const w=role=>A.pool[A.roles[role]],J=role=>JSON.parse(w(role).body);
  const getS=role=>JSON.parse(S[role].body);
  let P,X,sd,pd,rd,ap,pp,newBranch,actualOut,rawBranch,rawArrows,rawProfile,profile,map;
  function comments(s){let out="",i=0,depth=0;while(i<s.length){if(depth){if(s.startsWith("/-",i)){depth++;i+=2;}else if(s.startsWith("-/",i)){depth--;i+=2;}else{if(s[i]==="\n")out+="\n";i++;}}else if(s.startsWith("/-",i)){depth=1;i+=2;}else if(s.startsWith("--",i)){const q=s.indexOf("\n",i);if(q<0)break;i=q;}else out+=s[i++];}if(depth)throw Error("unterminated comment");return out;}
  function canon(s){s=X.strip(s);for(const op of ["→","∨","∧"]){const a=X.split(s,op);if(a.length>1)return[op,...a.map(canon)];}return norm(s);}
  const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  function project(s,path){for(const n of path){const a=X.split(s,"∧");if(a.length<2)throw Error("not a conjunction");s=n===1?a[0]:a.slice(1).join(" ∧ ");}return X.strip(s);}
  function actual(d){const marker="let v := nextColumns s (N+1)",k=d.result.indexOf(marker);if(k<0)throw Error("missing final actual let");const q=k+marker.length;const ar=X.split(d.result.slice(q).trim(),"→");if(ar.length!==3)throw Error("actual outer arrows "+ar.length);return{prefix:d.result.slice(0,q),arrows:ar.slice(0,2),payload:ar[2]};}
  function inst(s){return s.replace(/\(\s*i\s*\+\s*(\d+)\s*\)/g,(_,n)=>String(10+Number(n))).replace(/\bi\s*\+\s*(\d+)\b/g,(_,n)=>String(10+Number(n))).replace(/\(\s*L\s*\+\s*4\s*\)/g,"(N+1)").replace(/\(\s*L\s*\+\s*3\s*\)/g,"N").replace(/\(\s*L\s*\+\s*2\s*\)/g,"(W+2)").replace(/\(\s*L\s*\+\s*1\s*\)/g,"(W+1)").replace(/\bf\b/g,"ff").replace(/\bL\b/g,"W").replace(/\bi\b/g,"10");}
  function inverse(V,label,expectedPairs,expectedStages,expectedPositions){
    const pool=new Map();for(let i=0;i<V.pool.length;i++){const z=V.pool[i];auth(z,label+".body."+i);pool.set(git(z.record),z.body);}
    let ns=0,np=0;
    function apply(body,spans,tag){let end=0;for(let i=0;i<spans.length;i++){const z=spans[i];ob(tag+".span."+i+".bounds",Number.isSafeInteger(z.position)&&z.position>=end&&z.position+z.remove.length<=body.length);ob(tag+".span."+i+".removed",body.slice(z.position,z.position+z.remove.length)===z.remove);end=z.position+z.remove.length;}let x=body;for(const z of [...spans].reverse())x=x.slice(0,z.position)+z.insert+x.slice(z.position+z.remove.length);return x;}
    for(const pair of V.pairs){
      const before=pool.get(git(pair.before)),after=pool.get(git(pair.after));
      if(typeof before!=="string"||typeof after!=="string")throw Error(label+" missing endpoint body");
      let current=before,head=git(pair.before);
      for(const st of pair.stages){ns++;np+=st.spans.length;const tag=label+"."+pair.id+"."+st.ordinal;ob(tag+".chain",git(st.before)===head&&current===pool.get(git(st.before)));const next=apply(current,st.spans,tag+".forward");ob(tag+".target",next===pool.get(git(st.after)));let shift=0;const rev=st.spans.map(z=>{const a={position:z.position+shift,remove:z.insert,insert:z.remove};shift+=z.insert.length-z.remove.length;return a;});ob(tag+".reverse",apply(next,rev,tag+".inverse")===current);current=next;head=git(st.after);}
      ob(label+"."+pair.id+".complete",current===after&&head===git(pair.after));
      if(pair.inverse){ob(label+"."+pair.id+".restore",pair.inverse.restore_complete_before_body===true&&pair.inverse.restore_absence===!pair.before_exists);}
    }
    ob(label+".counts",V.pairs.length===expectedPairs&&ns===expectedStages&&np===expectedPositions&&V.counts.pairs===expectedPairs&&V.counts.stages===expectedStages&&V.counts.positions===expectedPositions);
    facts[label]={pairs:V.pairs.length,stages:ns,positions:np,bodies:V.pool.length};
  }
  section("whole_inputs",()=>{
    ob("input.schema",I.schema==="p196-independent437-actual13-d1-following-complete-source-input-v1");
    ob("input.pool64",Object.keys(A.pool).length===64&&A.whole_body_count===64);
    for(const [sha,z]of Object.entries(A.pool)){auth(z,"pool."+sha);ob("pool.key."+sha,git(z.record)===sha);}
    for(const [role,sha]of Object.entries(A.roles))ob("role."+role,!!A.pool[sha]&&git(A.pool[sha].record)===sha);
    for(const [role,z]of Object.entries(S))auth(z,"supplemental."+role);
    ob("selected.source",git(w("source").record)==="9ba865fca86a9d633ceef92081834a5e289f704a"&&rec(w("source").record,I.selected.source));
    ob("selected.audit",git(w("audit").record)==="7e5466b1b58aa9982482dbb377ad27f98aac6e7c"&&rec(w("audit").record,I.selected.audit));
    ob("selected.parent",git(w("actual_parent_source").record)==="773831035ca289ce723d349bc890066e84a3fdaf"&&git(w("actual_parent_audit").record)==="2b07b01deb1e4af7979f1a041aedcbe7330d881c");
    ob("selected.raw",git(w("raw_source").record)==="21b076e232f2a96681e16bb64b69149b360102d9"&&git(w("raw_audit").record)==="cad6497da7c026bfe6ce4b1d411c764d35eac4c3");
    ob("utility.exact",git(w("utility").record)==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
    ob("parser.exact",git(w("declaration_parser").record)==="ffe634677926ac12ccb77c1fbb295388affd187e");
    ob("lexical.exact",git(w("lexical").record)==="251952b0ae14fbfcc69f52ffee8d84aa61a7220a");
    P=Function(w("declaration_parser").body+";return declaration;")();
    X=Function(w("lexical").body+";return q14ThreeLexical437;")()();
    sd=P(w("source").body,E.endpoint);pd=P(w("actual_parent_source").body,A.config.parent_endpoint);rd=P(w("raw_source").body,A.config.raw_endpoint);
    ap=actual(sd);pp=actual(pd);map=J("operand_map");
  });
  section("interface",()=>{
    ob("module.namespace",w("source").body.includes("namespace "+E.module)&&w("source").body.includes("end "+E.module));
    const imports=[...w("source").body.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);
    ob("imports.exact",JSON.stringify(imports)===JSON.stringify([A.config.parent_module,A.config.raw_module]));
    ob("original.header.literal",sd.header===pd.header);
    ob("original.named7",JSON.stringify(sd.args)===JSON.stringify(E.original_named_arguments));
    const firstLets=sd.result.indexOf("let ff :="),initial=X.split(sd.result.slice(0,firstLets).replace(/→\s*$/,""),"→");
    ob("original.arrows6",JSON.stringify(initial.map(norm))===JSON.stringify(E.original_arrows.map(norm)));
    ob("original.lets.literal",ap.prefix===pp.prefix);
    ob("outer.returned.conditions",JSON.stringify(ap.arrows.map(norm))===JSON.stringify(["v11=9","q14=9"]));
    const top=X.split(ap.payload,"∧");ob("whole_parent.first",top.length===2&&same(top[0],pp.payload));
    newBranch=X.strip(top[1]);const ar=X.split(newBranch,"→");
    ob("new.returned.five",ar.length===6&&JSON.stringify(ar.slice(0,5).map(norm))===JSON.stringify(E.returned_conditions.map(norm)));
    actualOut=ar[5];const out=X.split(actualOut,"∧");ob("new.guard_and_profile",out.length===2);
    profile=X.strip(out[1]);
    ob("new.guard20.type",same(out[0],"_root_.Direct196Nongrowth.DoubleLowGuard (s 20) (carry s 20+backCarry s (N+1) 21) (carry v 20+backCarry v (N+1) 21)"));
    const stripped=comments(w("source").body);
    ob("public.one",([...stripped.matchAll(/^theorem /gm)]).length===1);
    ob("no.holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(stripped));
    ob("public.solver0",!/\b(omega|aesop|simp_all|native_decide)\b/.test(comments(sd.proof)));
    ob("autoImplicit.false",w("source").body.includes("set_option autoImplicit false"));
    ob("source.only",w("source").body.includes("SOURCE_ONLY_UNCOMPILED")&&w("source").body.includes("pending at this creation boundary"));
    facts.original_frame_arguments=13;facts.new_returned_conditions=E.returned_conditions;facts.full_result=sd.result;
  });
  section("literal_template",()=>{
    const frameEnd="intro hVNine hQExceptional",a=sd.proof.indexOf(frameEnd),b=pd.proof.indexOf(frameEnd);
    ob("frame.before_returned.literal",a>0&&b>0&&sd.proof.slice(0,a)===pd.proof.slice(0,b));
    ob("frame.map.literal",typeof map.copied_frame==="string"&&sd.proof.includes(map.copied_frame)&&pd.proof.includes(map.copied_frame));
    const priv=[...w("source").body.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]);
    ob("helpers.exact8",JSON.stringify(priv)===JSON.stringify(E.copies));
    for(const name of E.copies){const donor=w(name==="scalar_actual_guard_twenty"?"actual_second_source":"actual_parent_source").body;const a=P(comments(w("source").body),name),b=P(comments(donor),name);ob("helper."+name+".type",a.type===b.type);ob("helper."+name+".proof",a.proof===b.proof);const m=map.copied_helpers.find(x=>x.name===name);ob("helper."+name+".whole_literal",!!m&&w("source").body.includes(m.declaration)&&donor.includes(m.declaration));}
    ob("parent.call15",JSON.stringify(X.call(sd.proof,A.config.parent_module+"."+A.config.parent_endpoint,"refine ⟨hWholeActual, ?_⟩"))===JSON.stringify(["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","hF11","hVNine","hQExceptional"]));
    ob("parent.pair.retained",sd.proof.includes("refine ⟨hWholeActual, ?_⟩"));
  });
  section("raw_call_and_result",()=>{
    const terms=X.call(sd.proof,A.config.raw_module+"."+A.config.raw_endpoint,"intro hDT hRT hDX");
    ob("raw.arity63",rd.args.length===63&&terms.length===63&&E.raw_terms.length===63);
    for(let k=0;k<63;k++){ob("raw.operand."+String(k+1).padStart(2,"0"),rd.args[k]===E.raw_names[k]&&norm(terms[k])===norm(E.raw_terms[k]),{name:rd.args[k],term:terms[k]});}
    ob("raw.one_call",(sd.proof.split(A.config.raw_module+"."+A.config.raw_endpoint).length-1)===1);
    ob("raw.rfl_maps8",terms.filter(x=>norm(x)==="(fun__=>rfl)").length===8);
    const top=X.split(rd.result,"∧");ob("raw.parent_and_branch",top.length===2);
    rawBranch=X.strip(top[1]);rawArrows=X.split(rawBranch,"→");ob("raw.five_conditions",rawArrows.length===6);
    rawProfile=rawArrows[5];
    ob("profile.whole_instantiation",same(inst(rawProfile),profile));
    const gs=X.split(rawProfile,"∧"),as=X.split(profile,"∧");ob("profile.groups10",gs.length===10&&as.length===10);
    for(let k=0;k<gs.length;k++)ob("profile.group."+k,same(inst(gs[k]),as[k]));
    const rawExpected=["d 17=17","r 17=8","_root_.Direct196Nongrowth.DoubleLowGuard (s 17) (carry s 17+backCarry s (N+1) 18) (carry v 17+backCarry v (N+1) 18)","d 18=1","_root_.Direct196Nongrowth.DoubleLowGuard (s 20) (carry s 20+backCarry s (N+1) 21) (carry v 20+backCarry v (N+1) 21)"];
    for(let k=0;k<5;k++)ob("raw.returned_inlet."+k,same(inst(rawArrows[k]),rawExpected[k]));
    ob("raw.final_application",norm(sd.proof).endsWith("exact⟨hGuardZ,hDFollowing.2hDThRThGuardThDXhGuardZ⟩"));
    const rows=X.split(as[2],"∨");ob("profile.rows4",rows.length===4);
    for(let k=0;k<4;k++){const [r,q,s]=E.rows[k];ob("profile.row."+k,same(rows[k],`r 20=${r} ∧ q 20=${q} ∧ s 20=${s}`));}
    ob("profile.Aphases2",X.split(as[4],"∨").length===2&&as[4].includes("a 20=4")&&as[4].includes("a 20=13"));
    ob("profile.SV4",X.split(as[7],"∨").length===4);
    ob("profile.balances7",X.split(as[9],"∧").length===7);
    facts.raw_operands=terms.map((term,k)=>({position:k+1,name:rd.args[k],term}));
    facts.profile=profile;facts.raw_returned_inlets=rawArrows.slice(0,5);
  });
  section("room_and_guard",()=>{
    const prior=project(pp.payload,[1,1]),branch=project(project(prior,[1]),[2]);
    const bars=X.split(branch,"→");ob("room.SH_SK",bars.length===3&&norm(bars[0])==="s14=1"&&norm(bars[1])==="s15=0");
    const roomFunction=project(bars[2],[1,1,2]),rf=X.split(roomFunction,"→");
    ob("room.DT",rf.length===2&&norm(rf[0])==="d17=17");
    ob("room18.exact",norm(X.split(rf[1],"∧")[0])==="18<W");
    for(const line of ["have hPriorContinuation := hWholeActual.1.1","have hParentBranch := hPriorContinuation.1.2 hSHOne hSKZero","have hRoom18 : 18<W := (hParentBranch.1.1.2 hDT).1"])ob("room.proof."+line.slice(5,24),sd.proof.includes(line));
    const h=P(comments(w("source").body),"scalar_actual_guard_twenty");
    ob("guard20.helper.contract",norm(h.header)==="(W:Nat)(hRoom:18<W)"&&same(h.result,"20<W+4 ∧ W+4-1-20=W+4-21")&&h.proof==="omega");
    const g=P(w("actual_guard_source").body,"actual_seven_step_guards_public");
    ob("guard.supplier.width",g.header.includes("iterPairs (columnSum f W) W 7=(W+4,v)")&&g.header.includes("Palindrome (orbit 196 (t+7))"));
    ob("guard.supplier.mirror",norm(g.result).includes("∀i,i<W+4→")&&norm(g.result).includes("carryv(W+4-1-i)")&&g.proof.startsWith("exact actual_seven_step_guards"));
    for(const piece of ["t W f s ht hf hSameActual hSNG hVNG hNextVNG hPal","simpa only [N,Nat.add_assoc] using hSame","have hGuardZ := hGuards 20 hGuardRoom20","rw [hMirror20] at hGuardZ","carry s 20+backCarry s (N+1) 21","carry v 20+backCarry v (N+1) 21"])ob("guard.proof."+piece.slice(0,30),sd.proof.includes(piece));
    ob("guard20.after_room",sd.proof.indexOf("have hRoom18")<sd.proof.indexOf("have hGuardZ"));
    ob("guard20.no_new_caller",!sd.header.includes("20")&&!ap.prefix.includes("guard20")&&!E.original_arrows.some(x=>/20|Guard/.test(x)));
    ob("residue.carry_first",sd.proof.indexOf("have hSLow12")<sd.proof.indexOf("have hNextResidue"));
    ob("guard.only_internal_inlet",sd.proof.includes("hDFollowing.2 hDT hRT hGuardT hDX hGuardZ"));
    facts.room_projection={from:"hWholeActual.1.1; .1.2 hSHOne hSKZero; .1.1.2 hDT; .1",result:"18<W",guard_domain:"20<W+4",mirror:"W+4-1-20=W+4-21"};
  });
  section("full_audit",()=>{
    const body=w("audit").body,ms=[...body.matchAll(/^example\b/gm)],fq=E.module+"."+E.endpoint;
    ob("audit.import",body.startsWith("import "+E.module+"\n"));
    ob("audit.eight",ms.length===8);
    ob("audit.query.one",body.split("#print axioms ").length===2&&body.trim().endsWith("#print axioms "+fq));
    for(let k=0;k<ms.length;k++){
      const end=k+1<ms.length?ms[k+1].index:body.indexOf("#print",ms[k].index);
      const segment=body.slice(ms[k].index,end).replace(/^example/,"theorem independent_example_"+k),d=P(comments(segment),"independent_example_"+k);
      ob("audit."+E.audit_arities[k]+".header",d.header===sd.header);
      const expected=k<3?sd.result:ap.prefix+"\n"+ap.arrows.join(" → ")+" → "+newBranch;
      ob("audit."+E.audit_arities[k]+".whole_type",same(d.result,expected));
      const callPos=d.proof.indexOf(fq);ob("audit."+E.audit_arities[k]+".single_call",callPos>=0&&d.proof.indexOf(fq,callPos+fq.length)<0);
      const tail=d.proof.slice(callPos+fq.length),callText=k<3?tail:tail.slice(0,tail.indexOf("exact hActual.2"));
      const args=X.atoms(callText.trim()),base=["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","hF11"];
      const expectedArgs=k<3?base.concat(["hVNine","hQExceptional"].slice(0,k)):base.concat(["hVNine","hQExceptional"]);
      ob("audit."+E.audit_arities[k]+".call",JSON.stringify(args)===JSON.stringify(expectedArgs));
      if(k>=3){const cond=["hSHOne","hSKZero","hDT","hRT","hDX"].slice(0,k-2);ob("audit."+E.audit_arities[k]+".projection",norm(d.proof).endsWith(norm("exact hActual.2 "+cond.join(" "))));}
      ob("audit."+E.audit_arities[k]+".no_solver",!/\b(omega|aesop|simp_all|sorry|admit|native_decide)\b/.test(d.proof));
    }
    facts.full_audit_arities=E.audit_arities;
  });
  section("whole_inverses",()=>{
    inverse(J("creation"),"creation",2,2,2);
    inverse(J("donor_inverse"),"donor",2,2,2);
    inverse(getS("author_complete_correction"),"author_checker_history",1,2,2);
    const c=J("creation"),d=J("donor_inverse");
    ob("creation.selected",git(c.pairs[0].after)===git(w("source").record)&&git(c.pairs[1].after)===git(w("audit").record));
    ob("donor.selected",git(d.pairs[0].before)===git(w("actual_parent_source").record)&&git(d.pairs[1].before)===git(w("actual_parent_audit").record)&&git(d.pairs[0].after)===git(w("source").record)&&git(d.pairs[1].after)===git(w("audit").record));
  });
  section("qualified_history",()=>{
    const h=getS("author_full_history"),c=getS("author_closure"),er=getS("author_first_error"),pr=getS("author_prefix_result"),tr=getS("author_tail_result"),fr=getS("author_focused_result"),review=getS("author_review");
    ob("author.error.preserved",er.status==="ERROR_FIRST_SOURCE_COMPARISON"&&er.error.includes("trim")&&git(er.checker)==="27132ea056fc89445e24f2aac94167de70e39d4f");
    ob("author.prefix101",pr.count===101&&pr.passed===101&&pr.failures.length===0);
    ob("author.tail217",tr.count===217&&tr.passed===216&&tr.failures.length===1);
    ob("author.focus14",fr.count===14&&fr.passed===14&&fr.failures.length===0&&fr.resolved_original_id==="helper.scalar_actual_guard_twenty");
    ob("author.effective315",c.effective_original_observations===315&&c.effective_passed===315&&c.effective_failures.length===0);
    ob("author.first_prefix_unknown",c.first_original_prefix_ledger.startsWith("UNKNOWN"));
    ob("author.no_full_replay",c.corrected_full_main_invocations===0&&c.whole_main_replays===0&&c.first_full_pass_claim===false&&h.exact_operations.corrected_full_main===0);
    for(const n of ["selected_source_changes","full_main_replays"]){const z=getS("author_complete_correction");ob("author.correction."+n,z[n]===0);}
    ob("author.history.fixed",rec(h.selected.source,w("source").record)&&rec(h.selected.audit,w("audit").record));
    const lc=getS("late_parent_closure");ob("late.selected",rec(lc.applies_to_source,w("source").record)&&rec(lc.applies_to_audit,w("audit").record));
    ob("late.parent.selected",rec(lc.parent_selected.source,w("actual_parent_source").record)&&rec(lc.parent_selected.audit,w("actual_parent_audit").record));
    for(const z of lc.files)auth(z,"late."+z.role);
    const lcChecks=JSON.parse(lc.files.find(x=>x.role==="parent_peer_checks").body);
    ob("late.parent510",lc.observations===510&&lcChecks.count===510&&lcChecks.passed===510&&lcChecks.failures.length===0);
    ob("late.review_binding",git(review.dependency_closure.actual_parent_peer.external_late_closure)===git(S.late_parent_closure.record));
    const rawChecks=J("raw_peer_checks");ob("raw.closed292",rawChecks.count===292&&rawChecks.passed===292&&rawChecks.failures.length===0);
    ob("frozen.pending.retained",J("first_complete").qualification.includes("pending at creation")&&w("source").body.includes("pending at this creation boundary"));
    facts.author_history={first_error:S.author_first_error.record,prefix101:S.author_prefix_result.record,tail216_of217:S.author_tail_result.record,focused14:S.author_focused_result.record,effective315:S.author_closure.record,whole_replays:0,corrected_full_invocations:0};
    facts.late_parent={closure:S.late_parent_closure.record,files:lc.files.map(x=>({role:x.role,record:x.record})),observations:510};
  });
  section("scope_status",()=>{
    ob("manual17",I.manual_topics.length===17&&I.manual_topics.every(x=>typeof x.finding==="string"&&x.finding.length>0));
    ob("disclosure.raw_authorship",I.disclosure.includes("authored raw21b076")&&I.disclosure.includes("selected actual9ba865 is authored by433"));
    ob("precomparison.zero",Object.values(I.operations_at_freeze).every(x=>x===0));
    ob("native.null",I.native_result===null&&I.object===null&&I.observed_axioms===null);
    facts.selected=I.selected;facts.unique_authenticated_bodies=seen.size;facts.independence_disclosure=I.disclosure;facts.manual_topics=I.manual_topics;
  });
  const failures=checks.filter(x=>!x.pass);
  return{schema:"p196-independent437-actual13-d1-following-source-checks-v1",status:failures.length?"FAIL_OR_ERROR_INDEPENDENT_SOURCE_NATIVE_UNRUN":"PASS_INDEPENDENT_SOURCE_NATIVE_UNRUN",checks,count:checks.length,passed:checks.length-failures.length,failures,errors,facts,operations:{new_independent_source_comparison:1,author_gate_replay:0,ancestor_gate_replay:0,native:0,finite_search:0,actual_reader:0,decoder:0,provider_original:0,ref_mutation:0},native_result:null,object:null,observed_axioms:null};
}
