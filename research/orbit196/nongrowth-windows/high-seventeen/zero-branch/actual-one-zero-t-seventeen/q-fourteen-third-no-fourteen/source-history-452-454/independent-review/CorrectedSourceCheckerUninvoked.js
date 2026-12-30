function reviewActualNoFourteen437(I,U){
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
    ob(id+".whole_identity",rec(got,w.record),got);seen.set(h,{body:w.body,record:got});
  }
  function comments(s){let out="",i=0,depth=0;while(i<s.length){if(depth){if(s.startsWith("/-",i)){depth++;i+=2;}else if(s.startsWith("-/",i)){depth--;i+=2;}else{if(s[i]==="\n")out+="\n";i++;}}else if(s.startsWith("/-",i)){depth=1;i+=2;}else if(s.startsWith("--",i)){const q=s.indexOf("\n",i);if(q<0)break;i=q;}else out+=s[i++];}if(depth)throw Error("unterminated comment");return out;}
  const E=I.independent_expected,S=I.supplemental;
  let A,P,Q,X,sd,pd,rd,ap,pp,actualBranch,actualConditions,actualOutput,rawBranch,rawConditions,rawOutput,map;
  const w=role=>A.pool[A.roles[role]],J=role=>JSON.parse(w(role).body),SJ=role=>JSON.parse(S[role].body);
  function canon(s){s=X.strip(s);for(const op of ["→","∨","∧"]){const a=X.split(s,op);if(a.length>1)return[op,...a.map(canon)];}return norm(s);}
  const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  function project(s,path){for(const n of path){const a=X.split(s,"∧");if(a.length<2)throw Error("not a conjunction");s=n===1?a[0]:a.slice(1).join(" ∧ ");}return X.strip(s);}
  function actual(d){const marker="let v := nextColumns s (N+1)",k=d.result.indexOf(marker);if(k<0)throw Error("missing final actual let");const q=k+marker.length,a=X.split(d.result.slice(q).trim(),"→");return{prefix:d.result.slice(0,q),arrows:a.slice(0,2),payload:a.slice(2).join(" → ")};}
  function inst(s){return s.replace(/\(\s*i\s*\+\s*(\d+)\s*\)/g,(_,n)=>String(10+Number(n))).replace(/\bi\s*\+\s*(\d+)\b/g,(_,n)=>String(10+Number(n))).replace(/\(\s*L\s*\+\s*4\s*\)/g,"(N+1)").replace(/\(\s*L\s*\+\s*3\s*\)/g,"N").replace(/\(\s*L\s*\+\s*2\s*\)/g,"(W+2)").replace(/\(\s*L\s*\+\s*1\s*\)/g,"(W+1)").replace(/\bf\b/g,"ff").replace(/\bL\b/g,"W").replace(/\bi\b/g,"10");}
  function guard(j){return "_root_.Direct196Nongrowth.DoubleLowGuard (s "+j+") (carry s "+j+"+backCarry s (N+1) "+(j+1)+") (carry v "+j+"+backCarry v (N+1) "+(j+1)+")";}
  function inverse(V,label){
    const pool=new Map();
    for(const [h,z]of Object.entries(V.pool)){auth(z,label+".body."+h);ob(label+".pool_key."+h,git(z.record)===h);pool.set(h,z.body);}
    let ns=0,np=0;
    for(const pair of V.pairs){
      let current=pool.get(git(pair.before)),head=git(pair.before);
      const target=pool.get(git(pair.after));
      if(typeof current!=="string"||typeof target!=="string")throw Error(label+" missing complete endpoint");
      ob(label+"."+pair.role+".before_record",rec(U.rawIdentity(U.utf8Encode(current,33554432)),pair.before));
      ob(label+"."+pair.role+".after_record",rec(U.rawIdentity(U.utf8Encode(target,33554432)),pair.after));
      for(let t=0;t<pair.stages.length;t++){
        const st=pair.stages[t],tag=label+"."+pair.role+".stage"+t;ns++;np+=st.positions.length;
        ob(tag+".chain",git(st.before)===head&&current===pool.get(git(st.before)));
        let cursor=0,delta=0,next="";
        for(let n=0;n<st.positions.length;n++){
          const z=st.positions[n],k=tag+".position"+n;
          ob(k+".bounds",Number.isSafeInteger(z.before_start)&&Number.isSafeInteger(z.after_start)&&z.before_start>=cursor&&z.before_start+z.removed.length<=current.length);
          ob(k+".coordinate",z.after_start===z.before_start+delta);
          ob(k+".removed",current.slice(z.before_start,z.before_start+z.removed.length)===z.removed);
          next+=current.slice(cursor,z.before_start)+z.inserted;cursor=z.before_start+z.removed.length;delta+=z.inserted.length-z.removed.length;
        }
        next+=current.slice(cursor);
        ob(tag+".forward",next===pool.get(git(st.after)));
        let rc=0,restored="";
        for(let n=0;n<st.positions.length;n++){
          const z=st.positions[n];
          ob(tag+".inverse.position"+n,next.slice(z.after_start,z.after_start+z.inserted.length)===z.inserted);
          restored+=next.slice(rc,z.after_start)+z.removed;rc=z.after_start+z.inserted.length;
        }
        restored+=next.slice(rc);ob(tag+".reverse",restored===current);current=next;head=git(st.after);
      }
      ob(label+"."+pair.role+".complete",current===target&&head===git(pair.after));
    }
    ob(label+".counts",V.pairs.length===2&&ns===2&&np===2&&V.counts.pairs===2&&V.counts.stages===2&&V.counts.positions===2&&V.counts.pooled_bodies===pool.size);
    ob(label+".selected_source",rec(V.selected.source,I.selected.source));
    ob(label+".selected_audit",rec(V.selected.audit,I.selected.audit));
    facts[label]={pairs:V.pairs.length,stages:ns,positions:np,bodies:pool.size};
  }
  section("whole_input",()=>{
    ob("input.schema",I.schema==="p196-independent437-actual13-no-fourteen-complete-source-input-v1");
    auth(I.author_input,"author_input");A=JSON.parse(I.author_input.body);
    ob("author_input.pin",git(I.author_input.record)==="736af0b1b118dd20c3560145d4bcf1ffbdf48268");
    ob("author_input.pool33",Object.keys(A.pool).length===33&&A.whole_body_count===33);
    for(const[h,z]of Object.entries(A.pool)){auth(z,"pool."+h);ob("pool.key."+h,git(z.record)===h);}
    for(const[role,h]of Object.entries(A.roles))ob("role."+role,!!A.pool[h]&&git(A.pool[h].record)===h);
    for(const[role,z]of Object.entries(S))auth(z,"supplemental."+role);
    for(const role of ["source","audit"])ob("selected."+role,rec(w(role).record,I.selected[role]));
    ob("selected.source.pin",git(w("source").record)==="25930cdea98c2ee5d5e44793074b4ddb7aba24fd");
    ob("selected.audit.pin",git(w("audit").record)==="403d32fa27ed4a0688e07af989e6441e8cb4232b");
    ob("parent.source.pin",git(w("parent_source").record)==="9ba865fca86a9d633ceef92081834a5e289f704a");
    ob("parent.audit.pin",git(w("parent_audit").record)==="7e5466b1b58aa9982482dbb377ad27f98aac6e7c");
    ob("raw.source.pin",git(w("raw_source").record)==="3a651eb49f33886cfb5abb57aed5bb9de33dd026");
    ob("raw.audit.pin",git(w("raw_audit").record)==="d6bc91babdd986b6d08f921cfd453f0f9742a2cf");
    ob("utility.pin",git(w("utility").record)==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
    ob("actual_parser.pin",git(w("actual_parser").record)==="ffe634677926ac12ccb77c1fbb295388affd187e");
    ob("raw_parser.pin",git(w("raw_parser").record)==="b0fd4806d162a471dda75f282e739c6cc24b5cb8");
    ob("lexical.pin",git(w("lexical").record)==="251952b0ae14fbfcc69f52ffee8d84aa61a7220a");
    P=Function(w("actual_parser").body+";return declaration;")();
    Q=Function(w("raw_parser").body+";return parseDH16Declaration;")();
    X=Function(w("lexical").body+";return q14ThreeLexical437;")()();
    sd=P(w("source").body,E.endpoint);pd=P(w("parent_source").body,E.parent_endpoint);rd=Q(w("raw_source").body,E.raw_endpoint);
    ap=actual(sd);pp=actual(pd);map=J("operand_map");
  });
  section("interface",()=>{
    ob("module.exact",A.module===E.module&&A.endpoint===E.endpoint&&w("source").body.includes("namespace "+E.module)&&w("source").body.includes("end "+E.module));
    ob("imports.exact",JSON.stringify([...w("source").body.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]))===JSON.stringify([E.parent_module,E.raw_module]));
    ob("original.header.literal",sd.header===pd.header);
    ob("original.named7",JSON.stringify(sd.args)===JSON.stringify(E.original_named_arguments));
    const k=sd.result.indexOf("let ff :="),a=X.split(sd.result.slice(0,k).replace(/→\s*$/,""),"→");
    ob("original.arrows6",a.length===6&&JSON.stringify(a.map(norm))===JSON.stringify(E.original_arrows.map(norm)));
    ob("original.lets.literal",ap.prefix===pp.prefix);
    ob("outer.VQ.returned",JSON.stringify(ap.arrows.map(norm))===JSON.stringify(["v11=9","q14=9"]));
    const top=X.split(ap.payload,"∧");
    ob("whole_parent.first_conjunct",top.length===2&&same(top[0],pp.payload));
    actualBranch=X.strip(top[1]);const ar=X.split(actualBranch,"→");actualConditions=ar.slice(0,-1);actualOutput=ar.at(-1);
    ob("new.conditions.five",ar.length===6&&JSON.stringify(actualConditions.map(norm))===JSON.stringify(E.returned_conditions.map(norm)));
    const outer=X.split(actualOutput,"∧"),right=X.split(outer[1],"∧");
    const co=[outer[0],right[0],right[1]];
    ob("new.not14",same(co[0],"s 21≠14"));
    ob("new.output.three_conjuncts",outer.length===2&&right.length===2);
    const rows=X.split(co[1],"∨");
    ob("new.rows5",rows.length===5);
    for(let i=0;i<E.rows.length;i++)ob("new.row."+i,same(rows[i],["d","u","r","q","s"].map((n,j)=>n+" 21="+E.rows[i][j]).join(" ∧ ")));
    ob("new.S_values",same(co[2],"s 21=6 ∨ s 21=9 ∨ s 21=10 ∨ s 21=11"));
    const code=comments(w("source").body),proof=comments(sd.proof);
    ob("public.one",([...code.matchAll(/^theorem /gm)]).length===1);
    ob("no.holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(code));
    ob("public.solver0",!/\b(omega|aesop|simp_all|native_decide)\b/.test(proof));
    ob("autoImplicit.false",w("source").body.includes("set_option autoImplicit false"));
    ob("source.pending.annotation",w("source").body.includes("pending at this freeze")&&w("source").body.includes("Later closures must be attached externally"));
    facts.original_arguments=13;facts.new_conditions=actualConditions;facts.rows=E.rows;facts.new_branch=actualBranch;
  });
  section("literal_helpers_and_frame",()=>{
    const names=[...w("source").body.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]);
    ob("helpers.exact8",JSON.stringify(names)===JSON.stringify(E.copies));
    for(const name of E.copies){
      const donor=w(name==="scalar_actual_guard_twenty_one"?"q14third_source":"parent_source");
      const a=P(comments(w("source").body),name),b=P(comments(donor.body),name);
      ob("helper."+name+".header",a.header===b.header);
      ob("helper."+name+".result",a.result===b.result);
      ob("helper."+name+".proof",a.proof===b.proof);
      const mr=map.copied_declarations.find(x=>x.name===name);
      ob("helper."+name+".map_donor",!!mr&&rec(mr.source,donor.record));
    }
    const frameEnd="  have hWholeActual :=",a=sd.proof.indexOf(frameEnd),b=pd.proof.indexOf(frameEnd);
    ob("frame.complete_prefix.literal",a>0&&b>0&&sd.proof.slice(0,a)===pd.proof.slice(0,b));
    ob("frame.map_whole_span",typeof map.copied_frame==="string"&&sd.proof.includes(map.copied_frame)&&pd.proof.includes(map.copied_frame));
    ob("frame.lowS12_before_residue12",sd.proof.indexOf("have hSLow12")<sd.proof.indexOf("have hNextResidue")&&sd.proof.indexOf("have hSLow12")>0);
    const h=P(w("q14third_source").body,"scalar_actual_guard_twenty_one");
    ob("room.helper.exact",same(h.result,"18<W ∧ 21<W+4 ∧ W+4-1-21=W+4-22"));
    const h17=P(w("source").body,"scalar_actual_guard_seventeen");
    ob("room.guard17.exact",same(h17.result,"17<W+4 ∧ W+4-1-17=W+4-18"));
    const gs=P(w("actual_guard_source").body,"actual_seven_step_guards_public");
    ob("guard.supplier.full_domain",gs.result.includes("∀ i, i<W+4")&&gs.result.includes("carry v (W+4-1-i)")&&gs.result.includes("carry (nextColumns v (W+4)) (W+4-1-i)"));
    ob("guard.supplier.same_history",gs.header.includes("iterPairs (columnSum f W) W 7=(W+4,v)")&&gs.header.includes("Palindrome (orbit 196 (t+7))"));
    facts.copied_helpers=E.copies.map(name=>({name,source:w(name==="scalar_actual_guard_twenty_one"?"q14third_source":"parent_source").record}));
  });
  section("raw63_application",()=>{
    ob("raw.named63",rd.args.length===63&&JSON.stringify(rd.args)===JSON.stringify(E.raw_argument_names));
    const rfq=E.raw_module+"."+E.raw_endpoint;
    const call=X.call(sd.proof,rfq,"\n  intro hDT hRT hQX");
    ob("raw.call63",call.length===63);
    for(let n=0;n<63;n++){
      ob("raw.operand."+String(n+1).padStart(2,"0"),norm(call[n])===norm(E.raw_operands[n]),{name:E.raw_argument_names[n],term:call[n]});
      const a=map.raw_operands[n];
      ob("raw.map."+String(n+1).padStart(2,"0"),a.position===n+1&&a.name===E.raw_argument_names[n]&&norm(a.term)===norm(E.raw_operands[n]));
    }
    ob("raw.calls.one",sd.proof.split(rfq).length-1===1&&map.new_raw_calls===1);
    const rb=X.split(rd.result,"∧");
    ob("raw.conjunction2",rb.length===2);rawBranch=X.strip(rb[1]);
    const ar=X.split(rawBranch,"→");rawConditions=ar.slice(0,-1);rawOutput=ar.at(-1);
    ob("raw.returned6",rawConditions.length===6);
    const target=["d 17=17","r 17=8",guard(17),"q 18=14",guard(20),guard(21)];
    for(let n=0;n<6;n++)ob("raw.condition."+n,same(inst(rawConditions[n]),target[n]));
    ob("raw.full_output.translated",same(inst(rawOutput),actualOutput));
    ob("raw.map.profile",same(map.raw_profile,rawOutput)&&same(map.actual_profile,actualOutput));
    ob("raw.map.header",map.raw_header===rd.header);
    ob("raw.map.final",norm(map.raw_final_application)==="hNoFourteen.2hDThRThGuardThQXhGuardZhGuardK");
    ob("raw.final.literal",comments(sd.proof).trim().endsWith("exact hNoFourteen.2 hDT hRT hGuardT hQX hGuardZ hGuardK"));
    const parentCall=X.call(sd.proof,E.parent_module+"."+E.parent_endpoint,"\n  refine");
    ob("parent.call15",JSON.stringify(parentCall)===JSON.stringify(["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","hF11","hVNine","hQExceptional"]));
    ob("parent.retention.literal",sd.proof.includes("refine ⟨hWholeActual, ?_⟩"));
    facts.raw_operands=call;facts.raw_conditions=rawConditions;facts.translated_raw_output=inst(rawOutput);
  });
  section("guard_projections",()=>{
    const second=project(pp.payload,[1,1,2]),third=project(pp.payload,[1,2]);
    const sec=X.split(second,"→"),thi=X.split(third,"→");
    ob("projection.second.conditions",sec.length===6&&JSON.stringify(sec.slice(0,5).map(norm))===JSON.stringify(E.returned_conditions.map(norm)));
    ob("projection.third.conditions",thi.length===6&&JSON.stringify(thi.slice(0,5).map(norm))===JSON.stringify(E.returned_conditions.map(norm)));
    ob("projection.guard20",same(project(sec.at(-1),[1]),guard(20)));
    ob("projection.room20",same(project(sec.at(-1),[2,1]),"20<W"));
    ob("projection.guard21",same(project(thi.at(-1),[1]),guard(21)));
    for(const [id,needle]of [
      ["second","have hSecond := hWholeActual.1.1.2 hSHOne hSKZero hDT hRT hQX"],
      ["third","have hThird := hWholeActual.1.2 hSHOne hSKZero hDT hRT hQX"],
      ["room","have hRoom20 : 20<W := hSecond.2.1"],
      ["to18","rcases scalar_actual_guard_twenty_one W hRoom20 with"],
      ["room17","rcases scalar_actual_guard_seventeen W hRoom18 with"],
      ["get17","have hGuardT := hGuards 17 hGuardRoom17"],
      ["mirror17","rw [hMirror17] at hGuardT"]
    ])ob("projection.code."+id,sd.proof.includes(needle));
    const tail=sd.proof.slice(sd.proof.indexOf("  intro hDT hRT hQX"));
    ob("projection.guard20.code",norm(tail).includes(norm("have hGuardZ : "+guard(20)+" := hSecond.1")));
    ob("projection.guard21.code",norm(tail).includes(norm("have hGuardK : "+guard(21)+" := hThird.1")));
    ob("projection.guard17.change",norm(tail).includes(norm("change "+guard(17)+" at hGuardT")));
    ob("projection.no_next_guard",!/\bhGuard(?:22|M)\b/.test(tail));
    facts.parent_projection_types={second,third};
  });
  section("audit_applications",()=>{
    const b=w("audit").body,starts=[...b.matchAll(/^example\b/gm)].map(m=>m.index),fq=E.module+"."+E.endpoint;
    ob("audit.example7",starts.length===7);
    ob("audit.import",b.startsWith("import "+E.module+"\n"));
    const arities=[];
    for(let n=0;n<starts.length;n++){
      const end=starts[n+1]??b.indexOf("#print",starts[n]),piece=b.slice(starts[n],end<0?b.length:end);
      const d=P(piece.replace(/^example\b/,"theorem audit_"+n),"audit_"+n),a=actual(d),pr=comments(d.proof).trim();
      ob("audit."+n+".header",d.header===sd.header);
      ob("audit."+n+".original_prefix",a.prefix===ap.prefix);
      ob("audit."+n+".outerVQ",JSON.stringify(a.arrows.map(norm))===JSON.stringify(ap.arrows.map(norm)));
      ob("audit."+n+".full_result",same(a.payload,n<2?ap.payload:actualBranch));
      ob("audit."+n+".single_callee",pr.split(fq).length-1===1);
      const base=["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","hF11"];
      if(n===0){
        const call=X.atoms(pr.slice(pr.indexOf(fq)+fq.length));
        ob("audit."+n+".call",JSON.stringify(call)===JSON.stringify(base));arities.push(call.length);
      }else if(n===1){
        const call=X.atoms(pr.slice(pr.indexOf(fq)+fq.length));
        ob("audit."+n+".call",JSON.stringify(call)===JSON.stringify([...base,"hVNine","hQExceptional"]));arities.push(call.length);
      }else{
        const call=X.call(pr,fq,"\n  exact hActual.2"),args=["hSHOne","hSKZero","hDT","hRT","hQX"].slice(0,n-1);
        ob("audit."+n+".call15",JSON.stringify(call)===JSON.stringify([...base,"hVNine","hQExceptional"]));
        ob("audit."+n+".projection",norm(pr.slice(pr.indexOf("exact hActual.2")))==="exacthActual.2"+args.join(""));
        arities.push(call.length+args.length);
      }
      ob("audit."+n+".no_solver_or_hole",!/\b(omega|aesop|sorry|admit|native_decide)\b/.test(pr));
    }
    ob("audit.arities",JSON.stringify(arities)===JSON.stringify([13,15,16,17,18,19,20])&&JSON.stringify(arities)===JSON.stringify(E.audits));
    const prints=[...b.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]);
    ob("audit.exact_query",JSON.stringify(prints)===JSON.stringify([fq]));
    facts.audit_arities=arities;
  });
  section("complete_source_evidence",()=>{
    const first=J("first_complete");
    ob("first.selected.source",rec(first.selected.source,I.selected.source));
    ob("first.selected.audit",rec(first.selected.audit,I.selected.audit));
    ob("first.source.body",first.source_body===w("source").body);
    ob("first.audit.body",first.audit_body===w("audit").body);
    ob("first.uninvoked",first.source_comparison_invocations===0&&first.native_result===null);
    ob("map.complete_proof",map.complete_public_proof===sd.proof);
    ob("map.complete_result",map.complete_result===sd.result);
    ob("map.new_branch",same(map.new_branch,actualBranch));
    ob("map.row_exact",JSON.stringify(map.rows_at21.rows)===JSON.stringify(E.rows));
    ob("map.no_new",map.new_caller_guard===0&&map.new_caller_room===0&&map.new_private_helpers===0&&map.new_public_solver===0);
    inverse(J("creation_inverse"),"creation_inverse");
    inverse(J("donor_inverse"),"donor_inverse");
    const c=J("creation_inverse"),d=J("donor_inverse");
    for(const role of ["source","audit"]){
      ob("creation."+role+".empty",c.pairs.find(x=>x.role===role).before.bytes===0);
      ob("donor."+role+".parent",rec(d.pairs.find(x=>x.role===role).before,w("parent_"+role).record));
    }
  });
  section("closed_history_and_late_parent",()=>{
    const ac=SJ("author_checks"),ah=SJ("author_history"),ai=SJ("author_index"),ar=SJ("author_review"),co=SJ("author_checker_correction");
    ob("author.first329",ac.count===329&&ac.passed===329&&ac.failures.length===0&&ac.error===null);
    ob("author.result_link",rec(ar.first_result,S.author_checks.record)&&rec(ai.comparison.result,S.author_checks.record));
    ob("author.selected_exact",rec(ar.selected.source,I.selected.source)&&rec(ar.selected.audit,I.selected.audit));
    ob("author.input_link",rec(ar.complete_input.record,I.author_input.record)&&rec(ai.complete_input.record,I.author_input.record));
    ob("author329.no_replay",ah.new_source_comparison_entries===1&&ah.whole_comparison_replays===0&&ah.post_first_complete_Lean_edits===0);
    ob("author.checker_fix.preentry",co.before_entry_invocations===0&&co.after_entry_invocations===0&&co.selected_Lean_source_changes===0&&co.selected_audit_changes===0);
    auth(co.before,"author.checker_before");auth(co.after,"author.checker_after");
    ob("author.checker_fix.selected",rec(co.after.record,ah.checker)&&rec(co.before.record,ah.checker_before_preparation_fix));
    const lr=J("late_closure"),pr=SJ("parent_peer_review"),pc=SJ("parent_peer_closure"),pi=SJ("parent_peer_index"),ph=SJ("parent_peer_history");
    ob("late.frozen_parent_pending",lr.actual_parent.independent_source_peer==="PENDING");
    ob("late.parent_source",rec(pr.selected.source,w("parent_source").record)&&rec(pc.selected.source,w("parent_source").record));
    ob("late.parent_audit",rec(pr.selected.audit,w("parent_audit").record)&&rec(pc.selected.audit,w("parent_audit").record));
    ob("late.parent514",pc.effective_original_observations===514&&pc.effective_passed===514&&Array.isArray(pc.effective_failures)&&pc.effective_failures.length===0);
    ob("late.parent_qualified",pc.first_full_pass_claim===false&&pc.corrected_full_invocations===0&&pc.whole_main_replays===0&&pc.selected_source_changes===0);
    ob("late.parent_index_join",rec(pi.review,S.parent_peer_review.record)&&rec(pi.comparison.closure,S.parent_peer_closure.record));
    ob("late.parent_history_whole",typeof ph.schema==="string"&&typeof S.parent_peer_first_result.body==="string"&&typeof S.parent_peer_focus_result.body==="string"&&typeof S.parent_peer_correction.body==="string");
    const rr=J("raw_review"),rp=J("raw_peer_review");
    ob("raw.author_qualified153",rr.comparison.first_count===153&&rr.comparison.first_passed===152&&rr.comparison.first_failed===1&&rr.comparison.focused_passed===11&&rr.comparison.corrected_main_invocations===0);
    ob("raw.peer332",rp.comparison.count===332&&rp.comparison.passed===332&&rp.comparison.first_pass===true);
    ob("raw.peer_source_join",rec(rp.selected.source,w("raw_source").record)&&rec(rp.selected.audit,w("raw_audit").record));
    ob("history.selected_native_null",A.native_result===null&&A.object===null&&A.observed_axioms===null&&I.native_result===null);
    ob("review.manual17",I.manual_topics.length===17&&I.manual_topics.every(x=>typeof x.id==="string"&&typeof x.finding==="string"));
    ob("review.disclosure",I.authorship_disclosure.includes("did not author source25930c")&&I.authorship_disclosure.includes("raw D1-following"));
    ob("review.no_old_invocations",Object.values(I.operations_at_freeze).every(x=>x===0));
    facts.late_parent={index:S.parent_peer_index.record,review:S.parent_peer_review.record,closure:S.parent_peer_closure.record,effective:514,first_pass:false};
    facts.raw_source_peer={index:w("raw_peer_index").record,review:w("raw_peer_review").record,count:332};
  });
  const failures=checks.filter(x=>!x.pass);
  return{
    schema:"p196-independent437-actual13-no-fourteen-source-comparison-v1",
    status:failures.length||errors.length?"SOURCE_REVIEW_REQUIRES_QUALIFICATION":"PASS_SOURCE_COMPARISON_NATIVE_UNRUN",
    selected:I.selected,checks,passed:checks.length-failures.length,failures,errors,facts,
    distinct_whole_bodies:seen.size,manual_topics:I.manual_topics,
    operations:{new_source_comparison:1,author_comparison:0,ancestor_gate:0,native:0,finite_search:0,actual_reader:0,decoder:0,fixture:0,provider_original:0,archive_intake:0,ref_mutation:0},
    native_result:null,object:null,observed_axioms:null,
    qualification:"This single new static source comparison reuses closed source receipts. It does not execute Lean, a native proof, an author gate, an actual reader, a decoder, or a fixture.",
    check_count:checks.length
  };
}
