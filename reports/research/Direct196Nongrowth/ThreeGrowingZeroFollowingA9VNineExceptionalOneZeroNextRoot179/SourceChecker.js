function checkExceptionalOneZeroNextSource(I,U){
 const checks=[];const ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const id=b=>U.rawIdentity(U.utf8Encode(b,8388608));
 const get=role=>{const x=I.pool[I.refs[role]];if(!x)throw Error("missing "+role);return x.body;};
 ck("scope is source-only",I.status==="SOURCE_ONLY_UNCOMPILED");
 ck("two selected fixed source identities",I.selected.source.computed_git_blob==="879d8760fb39d75a8f978d8520a34350d7484b0f"&&I.selected.audit.computed_git_blob==="8d1420590ea56504fa64b7e91912693a7cc87cce");
 ck("complete pool count",Object.keys(I.pool).length===I.whole_body_count);
 for(const [git,w] of Object.entries(I.pool))ck("whole body "+git,w.record.computed_git_blob===git&&eq(id(w.body),w.record));
 for(const [role,git] of Object.entries(I.refs))ck("reference "+role,!!I.pool[git]);
 const D=Function("return ("+get("declaration_parser")+")")();
 const s=get("source"),a=get("audit"),one=get("immediate_source"),donor=get("donor_source"),parent=get("retained_parent_source");
 const n=D(s,I.endpoint),o=D(one,"three_growing_zero_following_a9_v_nine_exceptional_one_zero");
 const d=D(donor,"three_growing_zero_following_a9_v_nine_exceptional_matched_next");
 const p=D(parent,"three_growing_zero_following_a9_v_nine_exceptional_next");
 const M=JSON.parse(get("port_map")),V=JSON.parse(get("inverse")),fq=I.module+"."+I.endpoint;
 ck("exact source header retained",n.header===o.header);
 ck("full63 top-level inputs",n.args.length===63&&eq(n.args,o.args));
 ck("all61 inherited operands literal",eq(n.args.slice(0,61),p.args));
 ck("only existing SH1 and SK0 inlets",eq(n.args.slice(61),["hSHOne","hSKZero"]));
 ck("header joined to map",n.header===M.header&&eq(n.args,M.arguments));
 ck("whole old61 result retained",n.result.startsWith("("+p.result+") ∧\n"));
 ck("result joined to map",n.result===M.result);
 ck("one public theorem",([...s.matchAll(/^theorem /gm)]).length===1);
 ck("only immediate import",eq([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZero"]));
 ck("audit imports selected module",a.startsWith("import "+I.module+"\n"));
 ck("source prints full endpoint",s.includes("#print axioms "+fq+"\n"));
 ck("audit prints full endpoint",a.includes("#print axioms "+fq+"\n"));
 ck("source single axiom request",(s.match(/#print axioms /g)||[]).length===1);
 ck("audit single axiom request",(a.match(/#print axioms /g)||[]).length===1);
 ck("no new public solver",!/\b(omega|linarith|aesop|native_decide|decide\s*\+\s*kernel)\b/.test(n.proof));
 ck("no unsound source escape",!/\b(sorry|admit|axiom|unsafe|implemented_by)\b/.test(s));
 ck("autoImplicit retained",s.includes("set_option autoImplicit false\n")&&a.includes("set_option autoImplicit false\n"));
 ck("async retained",s.includes("set_option Elab.async false\n")&&a.includes("set_option Elab.async false\n"));
 ck("heartbeat limit retained",s.includes("set_option maxHeartbeats 4000000\n")&&a.includes("set_option maxHeartbeats 4000000\n"));
 const ex=a.indexOf("example\n    "),ae=a.indexOf(" :=\n",ex);
 ck("complete direct audit type",ex>=0&&ae>ex&&a.slice(ex+"example\n    ".length,ae)===n.header+" :\n    "+n.result);
 const auditCall=a.slice(ae+" :=\n".length,a.indexOf("\n\n#print axioms",ae)).trim().split(/\s+/);
 ck("exact full audit caller",eq(auditCall,[fq,...n.args]));
 const onefq="P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZero.three_growing_zero_following_a9_v_nine_exceptional_one_zero";
 const oi=n.proof.indexOf(onefq),oe=n.proof.indexOf("\n  rcases hBranches",oi);
 ck("exact immediate63 call",oi>=0&&oe>oi&&eq(n.proof.slice(oi+onefq.length,oe).trim().split(/\s+/),n.args));
 ck("one immediate theorem call",n.proof.split(onefq).length===2);
 ck("SK9 donor theorem not invoked",!n.proof.includes("three_growing_zero_following_a9_v_nine_exceptional_matched_next"));
 ck("no invented guardJ inlet",!n.header.includes("hGuardJ")&&!n.header.includes("hJRoom"));
 ck("thirty-two copied declarations",M.copied_declarations.length===32&&([...s.matchAll(/^private (?:def|theorem) /gm)]).length===32);
 ck("zero new private helper",M.new_private_helpers===0);
 for(const x of M.copied_declarations){
  ck("donor declaration "+x.name,donor.slice(x.donor_start_utf16,x.donor_start_utf16+x.body.length)===x.body&&x.donor.computed_git_blob===I.refs.donor_source);
  ck("selected declaration "+x.name,s.slice(x.selected_start_utf16,x.selected_start_utf16+x.body.length)===x.body);
 }
 ck("three literal applicable proof spans",M.copied_proof_spans.length===3);
 for(const x of M.copied_proof_spans){
  ck("donor proof span "+x.role,d.proof.slice(x.start,x.end)===x.body);
  ck("selected proof span "+x.role,n.proof.slice(x.selected_start_utf16,x.selected_start_utf16+x.body.length)===x.body);
 }
 ck("SH1 Q reflected predecessor",n.proof.includes("have hBQKOne : backCarry q (L+3) (i+5)=1 := hBQK.trans hSHOne"));
 ck("changed Q current back one",n.proof.includes("have hBQJ : backCarry q (L+3) (i+6)=1 :="));
 ck("changed Q next back one",n.proof.includes("have hBQN : backCarry q (L+3) (i+7)=1 :="));
 ck("Q cancellation uses twenty",n.proof.includes("show s (i+6)+20=0+20"));
 ck("S reflected bit bounded before VK",n.proof.indexOf("have hBSJ")<n.proof.indexOf("have hVKZero"));
 ck("VK zero uses original parent map",n.proof.includes("simpa only [hSKZero,hBSJ] using hVKMap"));
 ck("V_K room derived from held K room",n.proof.includes("Nat.lt_trans hQKRoom (Nat.lt_succ_self (L+3))"));
 ck("V_J equals next S reflected",n.result.includes("v (i+6)=backCarry s (L+4) (i+7) ∧ v (i+6)≤1"));
 ck("free next V reflected bit",n.result.includes("backCarry v (L+4) (i+7)≤1")&&!n.result.includes("backCarry v (L+4) (i+7)="));
 ck("free next S reflected bit",n.result.includes("backCarry s (L+4) (i+7)≤1")&&!n.result.includes("backCarry s (L+4) (i+7)="));
 ck("both EA phases retained",n.result.includes("e (i+6)=7 ∧ a (i+6)=10")&&n.result.includes("e (i+6)=16 ∧ a (i+6)=9"));
 ck("F normal and special phases retained",n.result.includes("f (i+6)+5=a (i+6)")&&n.result.includes("f (i+6)=a (i+6)+4")&&n.result.includes("f (i+6)+7=a (i+6)")&&n.result.includes("f (i+6)=a (i+6)+2"));
 ck("strict next room derived",n.result.includes("i+7<L")&&n.proof.includes("scalar_after_k_strict L (i+1) hJRoom hNNe"));
 ck("creation inverse counts",V.pair_count===2&&V.stage_count===2&&V.position_count===2&&V.dependency_edits===0&&V.pairs.length===2&&V.stages.length===2);
 for(let i=0;i<2;i++){
  const pair=V.pairs[i],step=V.stages[i],before=V.pool[pair.before.computed_git_blob],after=V.pool[pair.after.computed_git_blob];
  ck("inverse pair "+i,before.body===""&&eq(id(before.body),pair.before)&&eq(id(after.body),pair.after));
  ck("forward stage "+i,step.pair===i&&step.start_utf16===0&&step.before_text===""&&step.after_text===after.body);
  ck("reverse stage "+i,after.body.slice(step.start_utf16+step.after_text.length)===""&&eq(step.after_record,pair.after)&&eq(step.before_record,pair.before));
 }
 ck("inverse selected exact",eq(V.pairs[0].after,I.selected.source)&&eq(V.pairs[1].after,I.selected.audit));
 ck("manual changed-interface topics",I.manual_argument.length===12);
 ck("all prohibited operation counts zero",Object.values(I.operations).every(x=>x===0));
 ck("native evidence remains null",I.native_result===null&&I.object===null&&I.observed_axioms===null);
 return {schema:"p196-root179-one-zero-next-source-checks-v1",status:"PASS_SOURCE_BYTE_INTERFACE_ONLY_NATIVE_UNRUN",selected:I.selected,checks,check_count:checks.length};
}
