function verifyQ16FollowingSource436(wrapper,U){
 const checks=[],check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 let I=null,executionError=null;
 try{
  check("complete input identity",same(id(wrapper.body),wrapper.record));
  I=JSON.parse(wrapper.body);
  check("source input schema",I.schema==="p196-436-q16-following-complete-source-input-v1");
  check("whole body count",Object.keys(I.pool).length===I.whole_body_count);
  for(const[sha,w]of Object.entries(I.pool))check("whole source body "+sha,w.record.computed_git_blob===sha&&same(id(w.body),w.record));
  const get=r=>{const w=I.pool[I.roles[r]];if(!w)throw Error("missing role "+r);return w;};
  const source=get("source").body,audit=get("audit").body,parent=get("parent_source").body,map=JSON.parse(get("map").body);
  const parse=Function(get("parser").body+";return parseDH16Declaration;")(),lex=Function(get("lexical").body+";return q14ThreeLexical437;")()(),n=lex.norm;
  const D=parse(source,I.endpoint),P=parse(parent,I.parent_endpoint);
  check("fixed selected source",get("source").record.computed_git_blob==="1e761c5b253eb3e1eb096485d6a3f5ba9705ad9c");
  check("fixed selected audit",get("audit").record.computed_git_blob==="619e44052f2b2e090586d63bb085f80be2e99099");
  check("fixed parent source",get("parent_source").record.computed_git_blob==="cca26a7353e3a39979c17f6c5a93ea8585cbc731");
  check("literal original63 header",D.header===P.header&&D.args.length===63&&JSON.stringify(D.args)===JSON.stringify(P.args));
  const result=lex.split(D.result,"∧");
  check("whole parent first",result.length===2&&D.result.startsWith("("+P.result+") ∧"));
  check("map complete result and proof",map.complete_result===D.result&&map.complete_public_proof===D.proof);
  check("map exact parent result",map.whole_parent_result===P.result);
  const conditions=lex.split(result[1],"→");
  check("five returned inlets",conditions.length===6);
  check("returned D/R/Q selections",n(conditions[0])==="d (i+7)=17"&&n(conditions[1])==="r (i+7)=8"&&n(conditions[3])==="q (i+8)=16");
  check("returned exact guardT",n(conditions[2])==="_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7)) (carry s (i+7)+backCarry s (L+4) (i+8)) (carry v (i+7)+backCarry v (L+4) (i+8))");
  check("returned exact guardY",n(conditions[4])==="_root_.Direct196Nongrowth.DoubleLowGuard (s (i+9)) (carry s (i+9)+backCarry s (L+4) (i+10)) (carry v (i+9)+backCarry v (L+4) (i+10))");
  check("complete profile map",n(conditions[5])===n(map.new_profile));
  const groups=lex.split(conditions[5],"∧");
  check("eight complete new profile groups",groups.length===8);
  check("only derived non-strict Z room",n(groups[0])==="i+10≤L+1");
  check("both Q reflected zeros",n(lex.strip(groups[1]))==="backCarry q (L+3) (i+9)=0 ∧ backCarry q (L+3) (i+10)=0");
  check("parent S/Y V/Y specialization",n(lex.strip(groups[2]))==="s (i+9)=6 ∧ v (i+9)=13+backCarry s (L+4) (i+10)");
  check("six incoming lows",lex.split(groups[3],"∧").length===6);
  check("four incoming reflected ports",lex.split(groups[4],"∧").length===4);
  check("weighted S/V and free future bit bounds",lex.split(groups[5],"∧").length===6&&n(groups[5]).includes("backCarry q (L+3) (i+11)≤1"));
  check("six exact SAME balances",lex.split(groups[6],"∧").length===6);
  const rows=lex.split(groups[7],"∨");
  check("nine-group versus fifteen-group retained",rows.length===2&&n(lex.strip(rows[1]))===n(map.fifteen_profile));
  check("nine complete group literal",n(lex.strip(rows[0])).endsWith(n(map.nine_profile)));
  check("D9/D14 different next low",n(rows[0]).includes("d (i+10)=9 ∧ carry d (i+11)=0")&&n(rows[0]).includes("d (i+10)=14 ∧ carry d (i+11)=1"));
  check("D15 exact U and R/Q range",n(rows[1]).includes("d (i+10)=15 ∧ u (i+10)=10")&&n(rows[1]).includes("r (i+10)=0 ∨ r (i+10)=1")&&n(rows[1]).includes("1≤q (i+10) ∧ q (i+10)≤4"));
  check("D15 free next R/S relations",n(rows[1]).includes("q (i+10)=2*r (i+10)+1+backCarry r (L+3) (i+11)")&&n(rows[1]).includes("v (i+10)=2*q (i+10)+backCarry s (L+4) (i+11)"));
  check("D15 E5 to9 exact ports",n(rows[1]).includes("e (i+9)=5 ∧ e (i+10)=9 ∧ carry e (i+10)=0 ∧ carry e (i+11)=0")&&n(rows[1]).includes("backCarry e (L+2) (i+10)=1 ∧ backCarry e (L+2) (i+11)=1"));
  check("both nine S/V phases",n(map.nine_profile).includes("v (i+10)=18")&&n(map.nine_profile).includes("v (i+10)=9")&&n(map.nine_profile).includes("backCarry v (L+4) (i+11)=0"));
  check("one original parent application",D.proof.split(I.parent_module+"."+I.parent_endpoint).length-1===1);
  const args=lex.call(D.proof,I.parent_module+"."+I.parent_endpoint,"\n  refine ⟨hWhole");
  check("63 ordered operands",args.length===63&&map.ordered_parent_operands.length===63);
  for(let k=0;k<63;k++)check("SAME operand "+(k+1)+" "+P.args[k],n(args[k])===P.args[k]&&map.ordered_parent_operands[k].position===k+1&&map.ordered_parent_operands[k].term===P.args[k]);
  check("whole retained proof first",D.proof.includes("refine ⟨hWhole, ?_⟩\n  intro hDT hRT hGuardT hQX hGuardY"));
  check("exact guardY iff inlet",D.proof.includes("have hGuardPorts := hGuardIff.mp hGuardY")&&D.proof.includes("hZBack.2.2.2.trans hGuardPorts.1"));
  check("explicit guardY S cap chain",D.proof.includes("have hSP := q16z_s_large")&&D.proof.includes("have hBV0 := q16z_guard_zero")&&D.proof.includes("have hVUpper := q16z_v_upper")&&D.proof.includes("have hSCap := q16z_s_cap")&&D.proof.includes("have hU10 := q16z_u_ten"));
  check("no A column at Z",!D.proof.includes("hAE (i+10)")&&!D.proof.includes("hFA (i+10)"));
  check("no new strict Z room or guardZ inlet",!D.header.includes("i+10")&&!D.proof.includes("have hZStrict")&&!D.proof.includes("hGuardZ"));
  check("no public solver",!/\b(?:omega|linarith|nlinarith|unfold|simp_all|native_decide|sorry|admit|unsafe|run_tac)\b/.test(D.proof));
  check("one public endpoint",source.match(/^theorem /gm).length===1);
  check("single parent import",source.split("\n").filter(x=>x.startsWith("import ")).join("")==="import "+I.parent_module);
  const scalar=s=>s.slice(s.indexOf("private def ScalarColumn"),s.indexOf("private theorem scalar_column_of_equations")).trimEnd();
  check("literal ScalarColumn definition",scalar(source)===scalar(parent));
  check("eight copied declarations",map.copied_declarations.length===8);
  for(const item of map.copied_declarations){const actual=item.name==="ScalarColumn"?scalar(source):parse(source,item.name).declaration,donor=item.name==="ScalarColumn"?scalar(parent):parse(parent,item.name).declaration;check("literal copied declaration "+item.name,actual===donor&&actual===item.body);}
  const newNames=[...source.matchAll(/^private theorem (q16z_[A-Za-z0-9_]+)/gm)].map(x=>x[1]);
  check("27 new helper declarations",newNames.length===27&&map.new_helpers.length===27&&I.helper_assessments.length===27);
  for(const [k,name]of newNames.entries()){
   const h=parse(source,name),count=[...h.header.matchAll(/\(([^:()]*) : Nat\)/g)].reduce((a,m)=>a+m[1].trim().split(/\s+/).length,0);
   check("helper exact body "+name,h.declaration===map.new_helpers[k].declaration&&name===map.new_helpers[k].name);
   check("helper max5 Nat "+name,count<=5&&count===I.helper_assessments[k].Nat_value_arguments&&I.helper_assessments[k].name===name);
  }
  const indices=parse(source,"q16z_indices");
  check("exact domain helper",n(indices.result)==="i+10≤L+1 ∧ 0<i+10 ∧ i+10<L+2 ∧ i+10<L+3 ∧ i+10<L+4 ∧ (i+10)-1=i+9");
  check("one selected axiom query",audit.trimEnd().endsWith("#print axioms "+I.module+"."+I.endpoint)&&audit.match(/^#print axioms /gm).length===1);
  const starts=[...audit.matchAll(/^example\n/gm)].map(m=>m.index);
  check("six full audit examples",starts.length===6&&map.audit_applications.join(",")==="63,64,65,66,67,68");
  const expectedResults=[D.result,...[1,2,3,4,5].map(k=>conditions.slice(k).join(" →\n    "))],extraNames=["hDT","hRT","hGuardT","hQX","hGuardY"];
  for(let k=0;k<starts.length;k++){
   const end=k+1<starts.length?starts[k+1]:audit.indexOf("\n#print axioms",starts[k]),segment=audit.slice(starts[k],end).trim(),fake=segment.replace(/^example/,"theorem audit_"+k),ex=parse(fake,"audit_"+k);
   check("audit full arity "+(63+k),ex.args.length===63+k);
   check("audit complete type "+(63+k),n(ex.result)===n(expectedResults[k]));
   check("audit original caller prefix "+(63+k),ex.header.startsWith(D.header));
   check("audit exact endpoint "+(63+k),ex.proof.split(I.module+"."+I.endpoint).length-1===1);
   if(k>0)check("audit exact projection "+(63+k),ex.proof.trimEnd().endsWith(".2 "+extraNames.slice(0,k).join(" ")));
  }
  function inverse(role,bodyCount){const V=JSON.parse(get(role).body);check(role+" complete2/2/2",V.counts.pairs===2&&V.counts.stages===2&&V.counts.positions===2&&Object.keys(V.pool).length===bodyCount);for(const[sha,w]of Object.entries(V.pool))check(role+" full pooled "+sha,same(id(w.body),w.record)&&w.record.computed_git_blob===sha);
   for(const pair of V.pairs){let cur=V.pool[pair.before.computed_git_blob].body;for(const st of pair.stages){check(role+" stage uses literal Git keys "+pair.role,typeof st.before==="string"&&typeof st.after==="string");check(role+" exact before "+pair.role,cur===V.pool[st.before].body);let next=cur;for(const pos of [...st.positions].sort((a,b)=>b.before_start-a.before_start)){check(role+" complete removed "+pair.role,next.slice(pos.before_start,pos.before_start+pos.removed.length)===pos.removed);next=next.slice(0,pos.before_start)+pos.inserted+next.slice(pos.before_start+pos.removed.length);}check(role+" exact after "+pair.role,next===V.pool[st.after].body);let back=next;for(const pos of [...st.positions].sort((a,b)=>b.after_start-a.after_start)){check(role+" complete inserted "+pair.role,back.slice(pos.after_start,pos.after_start+pos.inserted.length)===pos.inserted);back=back.slice(0,pos.after_start)+pos.removed+back.slice(pos.after_start+pos.inserted.length);}check(role+" whole reverse "+pair.role,back===cur);cur=next;}check(role+" selected output "+pair.role,cur===get(pair.role).body);}
  }
  inverse("creation",3);inverse("donor_inverse",4);
  check("closed parent author and peer bound",I.roles.parent_author_index==="d789bd79d0fa2449366fd9949a28df1402a35ec5"&&I.roles.parent_peer_index==="5be6bf64b947a5e1146898045a94472240879db2"&&get("parent_peer_review").body.includes(I.roles.parent_source));
  check("source-only first complete unchanged",JSON.parse(get("history").body).selected_changes_after_first_complete===0);
  check("18 manual topics",I.manual_topics.length===18);
  check("no prohibited operation",Object.values(I.operations).every(v=>v===0)&&I.native_result===null&&I.observed_axioms===null);
 }catch(error){executionError={message:String(error?.message||error),stack:String(error?.stack||"")};check("source comparison completed without exception",false,executionError);}
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-436-q16-following-source-checks-v1",status:failures.length?"FAIL_PRESERVE_SOURCE_HISTORY":"PASS_AUTHOR_SOURCE_ONLY_UNCOMPILED",input:wrapper.record,selected:I?.selected||null,checks,count:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,execution_error:executionError,helper_assessments:I?.helper_assessments||null,manual_topics:I?.manual_topics||null,operations:I?.operations||null,native_result:null,observed_axioms:null,qualification:"New source/interface/custody comparisons only; no Lean proof checker, ancestor gate, finite search, native or provider-original operation."};
}
