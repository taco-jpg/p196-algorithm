function checkRT8SmallEAFSource(I,U){
 const checks=[],req=(name,pass)=>checks.push({name,pass:pass===true});
 const id=b=>U.rawIdentity(U.utf8Encode(b)),rec=x=>({bytes:x.bytes,computed_git_blob:x.computed_git_blob,sha256:x.sha256});
 const same=(a,b)=>JSON.stringify(rec(a))===JSON.stringify(rec(b)),body=r=>I.pool[I.roles[r]].body;
 const parse=Function(body("declaration_parser")+";return declaration;")(),terms=Function(body("argument_parser")+";return splitArgs;")();
 function literal(b,n){const m=new RegExp("^(?:private )?(?:def|theorem) "+n+"\\b","m").exec(b);if(!m)throw Error(n);const tail=b.slice(m.index+m[0].length),q=/^(?:private )?(?:def|theorem) \w+/m.exec(tail);return b.slice(m.index,q?m.index+m[0].length+q.index:b.length).trim()+"\n";}
 function arrows(s){let d=0,n=0;for(const c of s){if("([{".includes(c))d++;if(")]}".includes(c))d--;if(c==="→"&&d===0)n++;}return n;}
 const S=body("source"),A=body("audit"),P=body("parent_source"),R=body("rt8_source");
 const M=JSON.parse(body("operand_map")),V=JSON.parse(body("inverse")),D=parse(S,I.endpoint),PD=parse(P,I.parent_endpoint);
 for(const [sha,row] of Object.entries(I.pool))req("whole body "+sha,row.record.computed_git_blob===sha&&same(id(row.body),row.record));
 req("whole pool count",I.whole_body_count===Object.keys(I.pool).length);
 req("selected source",I.roles.source==="bfc0e45f44508973ab6a5811da444e513ca82f00");
 req("selected audit",I.roles.audit==="d33e690bae3b27f170f28efec78999ae9813980a");
 req("parent source",I.roles.parent_source==="be01accbe83174dfacc5bf3f40b4413cc4b4ba1a");
 req("literal original63 header",D.header===PD.header&&D.header===M.original_header&&D.header===M.selected_header);
 req("original63 ordered arguments",D.args.length===63&&JSON.stringify(D.args)===JSON.stringify(PD.args));
 req("whole parent exact",PD.result===M.whole_parent_result);
 req("selected result exact",D.result===M.selected_result);
 req("whole parent first conjunct",D.result==="("+PD.result+") ∧\n    ("+M.added_result+")");
 req("returned three inlets",M.added_result==="d (i+7)=17 → r (i+7)=8 → "+M.guard_T+" →\n    "+M.common_result);
 req("no guardX or Y",M.new_caller_guards===0&&M.guard_X===false&&M.guard_Y===false);
 req("D4 retained",M.D4_excluded===false&&M.common_result.includes("d (i+8)=4"));
 const full=I.parent_module+"."+I.parent_endpoint,p=D.proof.indexOf("have hWhole := "+full),e=D.proof.indexOf("\n  refine ⟨hWhole",p);
 const operands=terms(D.proof.slice(p+("have hWhole := "+full).length,e));
 req("one exact parent invocation",p===0&&D.proof.split(full).length===2);
 req("all63 operands",JSON.stringify(operands)===JSON.stringify(D.args)&&JSON.stringify(operands)===JSON.stringify(M.parent_operands.map(x=>x.operand)));
 req("all63 operand positions",M.parent_operands.every((x,i)=>x.position===i+1&&x.formal===D.args[i]));
 req("source import",S.split("\n")[0]==="import "+I.parent_module);
 req("audit import",A.split("\n")[0]==="import "+I.module);
 req("source local axiom query",S.includes("namespace "+I.module+"\n")&&S.includes("#print axioms "+I.endpoint+"\n"));
 req("audit qualified axiom query",A.includes("#print axioms "+I.module+"."+I.endpoint+"\n"));
 req("public solver0",!/\b(?:omega|unfold|simp_all)\b/.test(D.proof));
 req("no proof shortcuts",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(S));
 req("four literal copies",M.copied_declarations.length===4);
 for(const c of M.copied_declarations)req("literal copy "+c.name,literal(S,c.name)===c.body&&literal(R,c.name)===c.body&&same(id(c.body),c.record));
 req("eight new helpers",M.new_helpers.length===8&&I.manual_helpers.length===8);
 for(const h of M.new_helpers){
  const x=parse(S,h.name),a=I.manual_helpers.find(y=>y.name===h.name);
  req("helper literal "+h.name,literal(S,h.name)===h.body&&same(id(h.body),h.record)&&x.header===h.header&&x.result===h.result);
  req("helper manual "+h.name,!!a&&same(a.record,h.record)&&a.nat_values===h.nat_values&&h.nat_values<=6&&a.finite_search===0&&a.native===0);
 }
 req("only eight new helper names",JSON.stringify([...S.matchAll(/^private theorem (eaf_\w+)/gm)].map(x=>x[1]))===JSON.stringify(M.new_helpers.map(x=>x.name)));

 req("parent projections literal",D.proof.includes("(hWhole.2 hDT hRT hGuardT).1")&&D.proof.includes("(hWhole.2 hDT hRT hGuardT).2")&&D.proof.includes("(((hWhole.1.2 hDT).2 hRT).2 hGuardT)"));
 req("E/A branches projected",D.proof.includes("exact hSmallEA.2")&&D.proof.includes("rcases hEAOnly with ⟨hEX,hLEY,hABranches⟩"));
 req("F SAME room provider",D.proof.includes("column_constraints f L (i+8) hf hXRoom"));
 req("four inverse helper applications",["eaf_low_three","eaf_high_three","eaf_low_five","eaf_high_five"].every(n=>D.proof.split(n).length===2));
 req("both A offsets",M.profiles.includes("a (i+8)=d (i+8)+2")&&M.profiles.includes("a (i+8)=d (i+8)+11"));
 req("both F phases",M.profiles.includes("a (i+4)=5")&&M.profiles.includes("a (i+4)=14"));
 req("exceptional lowA D2 F9",parse(S,"eaf_low_five").result.includes("(d=2 ∧ f=9 ∧ c=1 ∧ b=0)"));
 req("highA offset3 three rows",parse(S,"eaf_high_three").result.includes("(d=1 ∧ f=18 ∧ c=1 ∧ b=1)")&&parse(S,"eaf_high_three").result.includes("(d=2 ∧ f=9 ∧ c=0 ∧ b=1)"));
 req("highA D4 exceptional row",parse(S,"eaf_high_five").result.includes("(d=4 ∧ f=9 ∧ c=0 ∧ b=1)"));
 req("F9 distinct low and reflected equalities",parse(S,"eaf_nine_bits").result==="l=c ∧ b=n"&&M.common_result.includes("carry f (i+8)=carry f (i+9)")&&M.common_result.includes("backCarry f L (i+8)=backCarry f L (i+9)"));
 req("conditional strict Y room",M.common_result.endsWith("(carry f (i+9)=0 → i+9<L)")&&D.proof.includes("hFG.symm.trans hZeroL")&&D.proof.includes("eaf_strict_successor L i hXRoom hNe"));
 const starts=[...A.matchAll(/^example\b/gm)].map(x=>x.index);
 req("two full audit examples",starts.length===2);
 const expected=[M.selected_result,M.added_result];
 for(let n=0;n<starts.length;n++){
  const part=A.slice(starts[n],n+1<starts.length?starts[n+1]:A.indexOf("\n#print axioms",starts[n])).replace(/^example/,"theorem audit_"+n);
  const x=parse(part,"audit_"+n),callee=I.module+"."+I.endpoint,pos=x.proof.indexOf(callee);
  let tail=x.proof.slice(pos+callee.length),end=tail.indexOf(").2");if(end>=0)tail=tail.slice(0,end);
  req("audit"+n+" header63",x.header===D.header&&x.args.length===63);
  req("audit"+n+" full type",x.result===expected[n]);
  req("audit"+n+" full arity",x.args.length+arrows(x.result)===I.full_audit_arities[n]);
  req("audit"+n+" exact63 operands",pos>=0&&JSON.stringify(terms(tail.trim()))===JSON.stringify(D.args));
  if(n===1)req("audit allthree returned inlets",x.proof.includes("intro hDT hRT hGuardT")&&x.proof.includes(").2 hDT hRT hGuardT"));
 }
 req("inverse2/2/2/3",V.pair_count===2&&V.stage_count===2&&V.position_count===2&&V.whole_body_count===3&&V.pairs.length===2&&V.stages.length===2&&Object.keys(V.pool).length===3);
 for(const [sha,row] of Object.entries(V.pool))req("inverse body "+sha,same(id(row.body),row.record)&&sha===row.record.computed_git_blob);
 for(const p of V.pairs){
  let cur=V.pool[p.before_record.computed_git_blob].body;
  for(const no of p.stage_ids){
   const x=V.stages.find(y=>y.stage===no);
   req("stage before "+no,same(id(cur),x.before_record)&&x.position_utf16===0&&x.position_utf8===0&&cur===x.before_text);
   cur=x.after_text;
   req("stage after "+no,same(id(cur),x.after_record));
  }
  req("pair complete "+p.role,cur===body(p.role)&&same(id(cur),p.after_record));
  for(const no of [...p.stage_ids].reverse())cur=V.stages.find(y=>y.stage===no).before_text;
  req("pair reverse "+p.role,cur===""&&same(id(cur),p.before_record));
 }
 req("manual topics10",I.manual_topics.length===10&&I.manual_topics.every(x=>x.assessment.length>40));
 req("manual crosscheck qualified",I.manual_cross_check.scope.includes("not a full source or native review"));
 req("parent peer pending qualified",I.dependencies.parent_native_result===null&&I.dependencies.parent_source_peer_status==="PENDING_AT_FREEZE");
 req("closed RT8 peer",I.roles.rt8_peer_index==="b10da660915ba1721f00e7a9bdefa089022e80cb"&&I.roles.rt8_peer_review==="31b7a11128326894fac10f3f42d4bcaf0a007e67");
 req("no native observations",I.native_result===null&&I.object===null&&I.observed_axioms===null);
 req("prohibited operations0",Object.values(I.operations).every(x=>x===0));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-r179-433-rt8-small-eaf-source-checks-v1",status:failed.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_COMPARISON_UNCOMPILED",selected:I.selected,checks,failed,source_only:true,native_result:null,check_count:checks.length};
}
