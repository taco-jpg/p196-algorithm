function checkRT8GuardSource(I,U){
 const checks=[],req=(name,pass)=>checks.push({name,pass:pass===true});
 const rec=x=>({bytes:x.bytes,computed_git_blob:x.computed_git_blob,sha256:x.sha256});
 const same=(a,b)=>JSON.stringify(rec(a))===JSON.stringify(rec(b));
 const id=s=>U.rawIdentity(U.utf8Encode(s));
 const body=role=>I.pool[I.roles[role]].body;
 const parse=Function(body("declaration_parser")+";return declaration;")();
 const terms=Function(body("argument_parser")+";return splitArgs;")();
 const norm=s=>s.replace(/\s+/g," ").trim();
 function literal(b,n){
  const m=new RegExp("^(?:private )?(?:def|theorem) "+n+"\\b","m").exec(b);
  if(!m)throw Error("missing "+n);
  const tail=b.slice(m.index+m[0].length),next=/^(?:private )?(?:def|theorem) \w+/m.exec(tail);
  return b.slice(m.index,next?m.index+m[0].length+next.index:b.length).trim()+"\n";
 }
 const S=body("source"),A=body("audit"),P=body("parent_source");
 const M=JSON.parse(body("operand_map")),V=JSON.parse(body("inverse"));
 const D=parse(S,I.endpoint),PD=parse(P,I.parent_endpoint);
 for(const [sha,row] of Object.entries(I.pool))
  req("whole body "+sha,same(id(row.body),row.record)&&row.record.computed_git_blob===sha);
 req("whole pool count",Object.keys(I.pool).length===I.whole_body_count);
 req("selected source",I.roles.source==="51ad0546c570be25a69af9a4914995ed8915cf71");
 req("selected audit",I.roles.audit==="5089e9acc5b9af3a98028723aaa6e22b95c81746");
 req("parent source",I.roles.parent_source==="3a3eedfdeee6ca698b8493a0313cd71fbfda7193");
 req("literal original63 header",D.header===PD.header&&D.header===M.original_header&&D.header===M.selected_header);
 req("original63 argument order",D.args.length===63&&JSON.stringify(D.args)===JSON.stringify(PD.args));
 req("map original63",M.original_arguments===63);
 req("whole parent result",M.whole_parent_result===PD.result);
 req("selected result",D.result===M.selected_result);
 req("whole parent first",D.result==="("+PD.result+") ∧\n    ("+M.added_result+")");
 req("D returned inlet",M.added_result==="d (i+7)=17 → "+M.after_D);
 req("R returned inlet",M.after_D==="i+8<L ∧\n    (r (i+7)=8 → "+M.after_R+")");
 req("guard returned inlet",M.after_R==="(s (i+7)=8 ∨ s (i+7)=9) ∧\n    ("+M.guard_T+" → "+M.common_result+")");
 req("no caller guard or room",M.new_caller_guard_or_room===false&&!D.header.includes("hGuardT"));
 req("D9 retained",M.DX9_excluded===false&&M.common_result.includes("d (i+8)=9 →"));
 req("common14 and D9 ten",M.common_group_order.length===14&&M.D9_port_order.length===10);
 const fullParent=I.parent_module+"."+I.parent_endpoint;
 const pi=D.proof.indexOf("have hWhole := "+fullParent),pe=D.proof.indexOf("\n  have hRetained",pi);
 req("one exact parent call",pi===0&&D.proof.split(fullParent).length===2);
 const actualTerms=terms(D.proof.slice(pi+("have hWhole := "+fullParent).length,pe));
 req("all63 parent operands",JSON.stringify(actualTerms)===JSON.stringify(D.args)&&JSON.stringify(actualTerms)===JSON.stringify(M.parent_operands));
 req("whole retained constructor",D.proof.includes("have hRetained := hWhole\n  refine ⟨hRetained, ?_⟩"));
 req("public solver0",!/\b(?:omega|unfold|simp_all)\b/.test(D.proof));
 req("source import",S.split("\n")[0]==="import "+I.parent_module);
 req("audit import",A.split("\n")[0]==="import "+I.module);
 req("no proof shortcuts",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(S));
 req("source and audit axiom query",S.includes("#print axioms "+I.module+"."+I.endpoint)&&A.includes("#print axioms "+I.module+"."+I.endpoint));

 req("literal copies14",M.copied_declarations.length===14);
 for(const c of M.copied_declarations){
  req("literal declaration "+c.name,literal(S,c.name)===c.body&&literal(P,c.name)===c.body);
  req("declaration identity "+c.name,same(id(c.body),c.record));
 }
 req("new helpers28",M.new_helpers.length===28&&I.manual_helpers.length===28);
 for(const h of M.new_helpers){
  const q=parse(S,h.name),manual=I.manual_helpers.find(x=>x.name===h.name);
  req("helper body "+h.name,literal(S,h.name)===h.body&&same(id(h.body),h.record));
  req("helper header "+h.name,q.header===h.header&&JSON.stringify(q.args)===JSON.stringify(h.args));
  req("manual helper "+h.name,!!manual&&same(manual.record,h.record)&&manual.nat_values===h.nat_values&&h.nat_values<=6&&manual.finite_search===0&&manual.native===0&&manual.assessment.length>20);
 }
 req("exact28 helper names",JSON.stringify(M.new_helpers.map(x=>x.name))===JSON.stringify([...S.matchAll(/^private theorem (r8_\w+)/gm)].map(x=>x[1])));
 req("two literal public blocks",M.copied_public_blocks.length===2);
 for(const b of M.copied_public_blocks)req("public block "+b.name,D.proof.includes(b.body)&&PD.proof.includes(b.body));
 req("current-low growing balance",literal(S,"growing_balance").includes("q i + q (i - 1) + carry q i + backCarry q L i"));
 req("nongrowing balance",literal(S,"nongrowing_balance").includes("2 * q i + carry q i + backCarry q L (i + 1)"));
 req("SAME guard T",D.proof.includes("double_guard_excludes_three\n      (s (i+7))")&&D.proof.includes("(carry s (i+7)+backCarry s (L+4) (i+8))\n      (carry v (i+7)+backCarry v (L+4) (i+8)) hGuardT"));
 req("nine guard exact",D.proof.includes("double_guard_nine\n      (backCarry s (L+4) (i+8)) (backCarry v (L+4) (i+8))"));
 req("parent X room",D.proof.includes("next_n_indices L i hNRoom"));
 const rowText=M.rows.map(([d,u,r,q,s])=>"(d="+d+" ∧ u="+u+" ∧ r="+r+" ∧ q="+q+" ∧ s="+s+")").join(" ∨\n    ");
 req("thirteen correlated rows",M.rows.length===13&&norm(parse(S,"r8_correlated_rows").result)===norm(rowText));
 req("D9 tuple",JSON.stringify(M.rows[M.rows.length-1])===JSON.stringify([9,9,9,9,9]));
 req("D4 retained",M.rows.some(r=>JSON.stringify(r)===JSON.stringify([4,9,9,9,9])));
 req("both A branches",M.common_result.includes("a (i+8)+8=e (i+8)")&&M.common_result.includes("a (i+8)=e (i+8)+1"));
 req("both F offsets",M.common_result.includes("f (i+8)+3+backCarry f L (i+8)")&&M.common_result.includes("f (i+8)+5+backCarry f L (i+8)"));
 req("five SV profiles",["s=9","s=14","s=15","s=16","s=17"].every(x=>parse(S,"r8_s_v_profiles").result.includes(x)));
 req("free SV bits",parse(S,"r8_s_v_profiles").result.includes("(s=15 ∧ v=10+b ∧ c=1 ∧ k=1)")&&parse(S,"r8_s_v_profiles").result.includes("(s=17 ∧ v=14+b ∧ c=1 ∧ k=1)"));
 req("D9 exact construction",D.proof.includes("exact ⟨hUNine,hRNine,hQNine,hSNine,hSNinePorts.1,\n    hRNinePorts.1,hRNinePorts.2,hQNinePorts.1,hQNinePorts.2,hSNinePorts.2.2⟩"));

 const ex=[...A.matchAll(/^example\b/gm)].map(x=>x.index);
 req("four complete imported examples",ex.length===4);
 const er=[M.selected_result,M.added_result,"d (i+7)=17 → r (i+7)=8 → "+M.after_R,"d (i+7)=17 → r (i+7)=8 → "+M.guard_T+" → "+M.common_result];
 for(let n=0;n<ex.length;n++){
  let part=A.slice(ex[n],n+1<ex.length?ex[n+1]:A.indexOf("\n#print axioms",ex[n])).replace(/^example/,"theorem audit_"+n);
  const a=parse(part,"audit_"+n);
  req("audit"+n+" original63 header",a.header===D.header&&a.args.length===63);
  req("audit"+n+" full result",a.result===er[n]);
  const callee=I.module+"."+I.endpoint,pos=a.proof.indexOf(callee);
  let tail=a.proof.slice(pos+callee.length),end=tail.indexOf(").2");
  if(end>=0)tail=tail.slice(0,end);
  req("audit"+n+" exact63 operands",pos>=0&&JSON.stringify(terms(tail.trim()))===JSON.stringify(D.args));
  req("audit"+n+" arity",I.full_audit_arities[n]===63+n);
  if(n===1)req("audit D applied",a.proof.includes("intro hDT")&&a.proof.includes(").2 hDT"));
  if(n===2)req("audit R applied",a.proof.includes("intro hDT hRT")&&a.proof.includes("exact h.2 hRT"));
  if(n===3)req("audit guard applied",a.proof.includes("intro hDT hRT hGT")&&a.proof.includes("exact h.2 hGT"));
 }
 req("inverse2/2/2/3",V.pair_count===2&&V.stage_count===2&&V.position_count===2&&V.whole_body_count===3);
 req("inverse actual counts",V.pairs.length===2&&V.stages.length===2&&Object.keys(V.pool).length===3);
 for(const [sha,row] of Object.entries(V.pool))req("inverse pool "+sha,row.record.computed_git_blob===sha&&same(id(row.body),row.record));
 for(const pair of V.pairs){
  let cur=V.pool[pair.before_record.computed_git_blob].body;
  const stages=pair.stage_ids.map(i=>V.stages.find(x=>x.stage===i));
  for(const x of stages){
   req("stage before "+x.stage,same(id(cur),x.before_record));
   req("stage position "+x.stage,x.position_utf16===0&&x.position_utf8===0&&cur.slice(0,x.before_text.length)===x.before_text);
   cur=cur.slice(0,x.position_utf16)+x.after_text+cur.slice(x.position_utf16+x.before_text.length);
   req("stage after "+x.stage,same(id(cur),x.after_record));
  }
  req("pair target "+pair.role,cur===body(pair.role)&&same(id(cur),pair.after_record));
  for(const x of [...stages].reverse())cur=cur.slice(0,x.position_utf16)+x.before_text+cur.slice(x.position_utf16+x.after_text.length);
  req("pair reverse "+pair.role,cur===""&&same(id(cur),pair.before_record));
 }
 req("manual topics11",I.manual_topics.length===11&&I.manual_topics.every(x=>x.assessment.length>40));
 const F=JSON.parse(body("first_complete")),peer=JSON.parse(body("parent_peer_review"));
 req("firstcomplete selected unchanged",JSON.stringify(F).includes(I.roles.source)&&JSON.stringify(F).includes(I.roles.audit));
 req("closed parent peer",I.roles.parent_peer_review==="18d0bf3c1b0788fd4f2676ee3c16ada465d24594"&&JSON.stringify(peer).includes(I.roles.parent_source));
 req("authorship disclosed",I.authorship.prior_parent_source_peer==="CurrentGaps433"&&I.authorship.new_source_author==="CurrentGaps433");
 req("no native observations",I.native_result===null&&I.object===null&&I.observed_axioms===null);
 req("prohibited operations0",Object.values(I.operations).every(x=>x===0));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-r179-433-rt8-guard-source-checks-v1",status:failed.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_COMPARISON_UNCOMPILED",selected:I.selected,failed,checks,source_only:true,native_result:null,observed_axioms:null,check_count:checks.length};
}
