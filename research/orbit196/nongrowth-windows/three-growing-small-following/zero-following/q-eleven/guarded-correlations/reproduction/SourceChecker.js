function checkBGuardedFollowing58Source(input,U) {
  "use strict";
  const checks=[];
  function check(label,pass,details){checks.push({label,pass:pass===true,details:details===undefined?null:details});if(pass!==true)throw new Error("SOURCE_CHECK_FAILED: "+label);}
  function identity(body){return U.rawIdentity(U.utf8Encode(body,33554432));}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function decl(text,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(text);if(!m)throw new Error("Missing declaration "+name);const tail=text.slice(m.index);const n=/\n(?:(?:private )?(?:theorem|def) |#print|end |namespace )/.exec(tail);return (n?tail.slice(0,n.index):tail).trimEnd();}
  function binders(text){const out=[];for(let i=0;i<text.length;i++){if(text[i]!=="(")continue;let d=1,j=i+1;for(;j<text.length&&d;j++){if(text[j]==="(")d++;if(text[j]===")")d--;}const v=text.slice(i+1,j-1),k=v.indexOf(":");if(k>=0)out.push(...v.slice(0,k).trim().split(/\s+/));i=j-1;}return out;}
  check("exact source input schema",input.schema==="p196-root179-b-guarded-following58-complete-source-input-v1");
  check("new source remains native-unrun",input.status==="COMPLETE_SOURCE_INPUT_NATIVE_UNRUN_NEW_SOURCE_CHECK_NOT_YET_INVOKED");
  check("precise claimed lane",input.ownership.task_id==="p196-r179-b-guarded-following-correlated-full58"&&input.ownership.fence===1);
  check("scope and direct386 query preserved",input.ownership.scope_event===12055&&input.ownership.direct_386_query===12062);
  const pool=input.pool;
  for(const [git,x]of Object.entries(pool)){check("whole body identity "+git,same(identity(x.body),x.record)&&x.record.computed_git_blob===git);}
  for(const [role,git]of Object.entries(input.roles)){check("complete role "+role,!!pool[git]);}
  const source=pool[input.roles.source].body,audit=pool[input.roles.audit].body;
  check("selected source literal identity",input.roles.source==="22bd171120b416422b22edfe294f8c6413ed9ddb"&&same(input.selected.source,pool[input.roles.source].record));
  check("selected full audit literal identity",input.roles.audit==="99a8008afa56f68359ed842d6da4ba70ff35c705"&&same(input.selected.audit,pool[input.roles.audit].record));
  check("literal rawF9 donor",input.roles.raw_f9==="bee7a0e7aad8be175588dc11e512f1782998d00f");
  check("literal joint56 donor",input.roles.JointZeroArm56Source==="f8eac2cc4aaa56781a1c5025bfe95f01bf240d50");
  check("literal Foundation",input.roles.Foundation==="8a865176625283648a8a20dd2411ed77670eb0a2");
  check("literal Double guard",input.roles.Double==="a10df83304707039c299ff7737d31a057e5f1749");
  const endpoint="three_growing_zero_following_b_guarded_correlation",pub=decl(source,endpoint);
  const original=decl(pool[input.roles.JointZeroArm56Source].body,"three_growing_zero_following_joint_continuation");
  const oldHeader=original.slice(original.indexOf("\n    (f"),original.indexOf(" :\n    d (i+2)=9"));
  check("entire original56 header literal",oldHeader===input.interface.original56_header&&pub.startsWith("theorem "+endpoint+oldHeader+"\n"));
  const fullHeader=pub.slice(0,pub.indexOf(" :\n    a (i+3)"));
  check("full58 header exact",fullHeader===input.interface.full_header);
  const names=binders(fullHeader);
  check("full top-level arity58",names.length===58&&input.interface.full_top_level_arity===58);
  check("all58 names in declared order",same(names,input.interface.explicit_argument_names));
  check("first56 unchanged",same(names.slice(0,56),binders(oldHeader)));
  check("exact two added premises",same(names.slice(56),["hQEleven","hFollowingGuard"]));
  check("Q11 explicit premise",fullHeader.includes("(hQEleven : q (i+1)=11)"));
  check("following guard exact SAME inlets",fullHeader.includes("(hFollowingGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))\n      (carry s (i+3)+backCarry s (L+4) (i+4))\n      (carry v (i+3)+backCarry v (L+4) (i+4)))"));
  check("full conclusion literal",pub.includes(" :\n    "+input.interface.full_statement+" := by"));
  check("audit repeats full58 statement",audit.includes(fullHeader.replace("theorem "+endpoint,"example")+" :\n    "+input.interface.full_statement+" := by"));
  check("audit calls every explicit argument",audit.includes("    "+names.join(" ")+"\n"));
  check("audit observes original full endpoint axioms",audit.includes("#print axioms "+input.interface.endpoint));
  check("one public endpoint",([...source.matchAll(/^theorem /gm)]).length===1);
  check("one full imported example",([...audit.matchAll(/^example/gm)]).length===1);
  check("public proof has no wide solver or unfolding",!/\b(omega|unfold|simp_all|aesop)\b/.test(pub.slice(pub.indexOf(":= by"))));
  check("SV assembly has no wide solver",!/\b(omega|unfold|simp_all|aesop)\b/.test(decl(source,"following_sv_profiles").split(":= by")[1]));
  check("no sorry/admit/axiom declaration",!/\b(sorry|admit)\b|^axiom\s/m.test(source+"\n"+audit));
  check("no native or process infrastructure",!/subprocess|os\.system|exec_command|urllib|curl|wget|lake env|lean --run/.test(source+"\n"+audit));
  check("fixed options unchanged",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>source.includes("set_option "+x)&&audit.includes("set_option "+x)));
  check("only two intended imports",same(source.split("\n").filter(x=>x.startsWith("import ")),["import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingF9Refinement","import P196.Direct196Nongrowth.Double"]));
  check("nine complete literal adapters",input.copied_adapters.length===9);
  for(const a of input.copied_adapters){
    check("donor adapter body "+a.name,decl(pool[a.donor].body,a.name)===a.donor_full_declaration);
    check("selected adapter literal "+a.name,decl(source,a.name)===a.selected_full_declaration&&a.selected_full_declaration===a.donor_full_declaration);
  }
  const smallNames=[...source.matchAll(/^private theorem (small_\w+)/gm)].map(x=>x[1]);
  check("all36 manual scalar implications present",smallNames.length===36&&input.manual_helper_ledger.length===36);
  check("manual ledger exact declaration order",same(smallNames,input.manual_helper_ledger.map(x=>x.name)));
  for(const h of input.manual_helper_ledger){
    const d=decl(source,h.name),head=d.slice(0,d.indexOf(":="));
    const natNames=[...head.matchAll(/\(([\w ]+) : Nat\)/g)].flatMap(m=>m[1].trim().split(/\s+/));
    check("whole scalar declaration "+h.name,d===h.full_declaration&&same(identity(d),h.record));
    check("bounded scalar context "+h.name,same(natNames,h.nat_parameter_names)&&natNames.length===h.maximum_nat_values&&natNames.length<=5);
    check("manual implication and no Lean claim "+h.name,typeof h.manual_implication==="string"&&h.manual_implication.length>20&&h.lean_invoked===false);
  }
  check("twelve manual correlated rows preserved",same(input.manual_correlated_rows.rows,[[15,10,0,0,9],[15,10,0,1,10],[15,10,1,2,11],[15,11,2,5,14],[15,11,3,6,15],[15,11,3,7,16],[16,12,4,9,9],[16,12,5,10,10],[16,12,5,11,11],[16,13,7,14,14],[16,13,7,15,15],[17,14,8,16,16]]));
  check("five-value chain helpers",["small_chain_fifteen","small_chain_sixteen","small_chain_seventeen","small_q_s_guarded"].every(n=>input.manual_helper_ledger.find(x=>x.name===n).maximum_nat_values===5));
  check("Q9 reflected boundary explicit",input.interface.full_statement.includes("(q (i+3)=9 → backCarry q (L+3) (i+4)=1)"));
  check("both S9 reflected profiles explicit",input.interface.full_statement.includes("s (i+3)=9 ∧ backCarry s (L+4) (i+3)=0")&&input.interface.full_statement.includes("s (i+3)=9 ∧ backCarry s (L+4) (i+3)=1"));
  check("F9 and F18 remain disjoint explicit branches",input.interface.full_statement.includes("f (i+2)=9 ∧")&&input.interface.full_statement.includes("(f (i+2)=18 ∧ backCarry f L (i+2)=1 ∧ carry f (i+3)=1)"));
  check("F9 exact range retained",input.interface.full_statement.includes("(f (i+3)=6 ∨ f (i+3)=7 ∨ f (i+3)=8)"));
  const inv=JSON.parse(pool[input.roles.construction].body);
  check("whole inverse selected",same(input.construction,pool[input.roles.construction].record));
  check("two complete creation pairs/stages/positions",inv.pair_count===2&&inv.stage_count===2&&inv.position_count===2&&inv.pairs.length===2&&inv.stages.length===2);
  check("three pooled whole bodies",inv.complete_body_count===3&&Object.keys(inv.pool).length===3);
  for(const [git,x]of Object.entries(inv.pool)){check("inverse whole body "+git,same(identity(x.body),x.record)&&git===x.record.computed_git_blob);}
  for(const p of inv.pairs){
    const stages=p.stage_ids.map(n=>inv.stages.find(x=>x.stage===n));let body=inv.pool[p.before.computed_git_blob].body;
    check("explicit empty before "+p.role,body==="");
    for(const s of stages){check("stage before "+p.role,same(identity(body),s.before));for(const pos of s.positions){check("literal creation position "+p.role,pos.offset_code_units===0&&pos.offset_utf8_bytes===0&&pos.before===""&&body==="");body=pos.after;}check("stage after "+p.role,same(identity(body),s.after));}
    check("forward whole pair "+p.role,same(identity(body),p.after));
    for(const s of [...stages].reverse()){for(const pos of [...s.positions].reverse()){check("inverse exact selected body "+p.role,body===pos.after);body=pos.before;}}
    check("reverse whole pair "+p.role,same(identity(body),p.before));
  }
  check("pre-dispatch construction interruption preserved",input.preparation_history.length===1&&input.preparation_history[0].status==="ABORTED_BEFORE_DISPATCH"&&input.preparation_history[0].candidate_created===false);
  check("all execution/original counters remain0",Object.values(input.operations).every(x=>x===0));
  check("no hidden following guard assertion",input.interface.following_guard.includes("No guard atT+1"));
  return {schema:"p196-root179-b-guarded-following58-author-source-checks-v1",status:"PASS_COMPLETE_SOURCE_DATA_INTERFACE_INVERSE_NATIVE_UNRUN",check_count:checks.length,checks,selected:input.selected,full_top_level_arity:58,manual_scalar_implications:36,literal_adapter_declarations:9,correlated_rows:12,new_source_check_invocations:1,operations:{native:0,lean:0,finite_search:0,actual_reader:0,decoder:0,old_source_gate:0},qualification:"This checker authenticates source/data/interfaces and the complete construction. The separately preserved manual implication ledger is a source review; no Lean compilation, native validation, finite search, or global realization claim is made."};
}
