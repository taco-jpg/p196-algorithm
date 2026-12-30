function independentlyReviewSource268(input) {
 const U=(0,eval)(input.typeUtilities+"\n({parseLean,binders,makeDefinitions,expand,canonicalAst,subst})");
 const defs=U.makeDefinitions([input.admissibleDefinition,input.source242,input.source258,input.source260,input.source261,input.parent,input.source]);
 const rows=[];const add=(id,pass,detail)=>rows.push({id,pass:Boolean(pass),detail});
 const eq=(a,b)=>JSON.stringify(U.canonicalAst(a))===JSON.stringify(U.canonicalAst(b));
 function declaration(s,name){const token="theorem "+name,start=s.indexOf(token);if(start<0||s.indexOf(token,start+token.length)>=0)throw Error("Nonunique current declaration "+name);const proof=/:=\s*by\b/.exec(s.slice(start));if(!proof)throw Error("Missing current proof "+name);const chunk=s.slice(start,start+proof.index);let depth=0,colon=-1;for(let i=token.length;i<chunk.length;i++){const c=chunk[i];if("([{".includes(c))depth++;if(")]}".includes(c))depth--;if(c===":"&&depth===0){colon=i;break;}}if(colon<0)throw Error("Current result colon "+name);return{header:chunk.slice(0,colon),result:chunk.slice(colon+1).trim(),proofStart:start+proof.index+proof[0].length};}
 const name="same_selected_base_one_five_zero_lower_four_return";
 const source=declaration(input.source,name),literal=declaration(input.audit,name+"_literal"),parent=declaration(input.parent,"same_selected_base_one_fifteen_next_ports"),parentLiteral=declaration(input.parentAudit,"literal_same_selected_base_one_fifteen_next_ports");
 const bs=U.binders(source.header),ls=U.binders(literal.header),ps=U.binders(parent.header);
 add("current22.full22",bs.length===22&&ls.length===22,"Complete current input telescope.");
 bs.forEach((b,i)=>add("current.literal.input."+i,ls[i]&&b.name===ls[i].name&&eq(U.expand(b.type,defs),ls[i].type),b.name));
 bs.forEach((b,i)=>add("original264.input."+i,ps[i]&&b.name===ps[i].name&&eq(b.type,ps[i].type),b.name));
 add("whole.current.literal.result",eq(U.expand(U.parseLean(source.result),defs),U.parseLean(literal.result)),"Every new and retained field.");
 add("all22.literal.arguments",JSON.stringify(input.audit.slice(literal.proofStart,input.audit.indexOf("\n#check",literal.proofStart)).trim().split(/\s+/))===JSON.stringify(["exact",name,...bs.map(b=>b.name)]),"Complete ordered application.");
 const root=U.parseLean(source.result);
 add("whole264.source.result",root.k==="op"&&root.op==="∧"&&eq(root.a,U.parseLean(parent.result)),"Original264 result is first conjunct.");
 add("whole264.literal.result",eq(U.expand(root.a,defs),U.parseLean(parentLiteral.result)),"No omitted earlier witness/phase fields.");
 const api242=declaration(input.source242,"same_lower_four_low010_has_finite_matched_exit"),ab242=U.binders(api242.header);
 add("accepted242.arity",ab242.length===17,"Existing finite supplier has17 inputs.");
 for(const n of ["P","U","W","L","hP","hU","hT","hR","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR"]){const x=ab242.find(b=>b.name===n),y=bs.find(b=>b.name===n);add("accepted242.shared."+n,!!x&&!!y&&eq(x.type,y.type),n);}
 add("accepted242.single.call",(input.source.match(/\bsame_lower_four_low010_has_finite_matched_exit\b/g)||[]).length===1&&input.source.includes("P U W L j hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR returnState"),"Once, at actual j, with all original premises.");
 const next=U.expand(U.parseLean("BaseOneFiveZeroLowerFourReturn P U W L finish"),defs),ex=next.b.b;
 add("new.return.exists",ex.k==="∃"&&ex.body.k==="op"&&ex.body.op==="∧","The newly supplied returnFinish is explicit.");
 const j=ex.body.b.a.b;
 const atJ=ast=>U.subst(ast,{i:j});
 const acceptedState=U.expand(atJ(ab242.find(b=>b.name==="state").type),defs);
 add("whole.return.state",eq(next.a,acceptedState),"Exact full LowerFourRunState, with no weakened ports.");
 const acceptedFinite=U.expand(atJ(U.parseLean(api242.result)),defs);
 add("same.finite.witness.all.fields",eq({...ex,body:ex.body.a},acceptedFinite),"All interval, room, states, nines and matched-exit fields use the same quantified returnFinish.");
 const api256=declaration(input.source256,"same_selected_lower_four_exit_is_immediate"),ab256=U.binders(api256.header);
 add("accepted256.arity",ab256.length===17,"Existing selected-exit refinement has17 inputs.");
 for(const n of ["P","U","W","L","hQ","hLW","hcQ","hcB","hcC","hsmall"]){const x=ab256.find(b=>b.name===n),y=bs.find(b=>b.name===n);add("accepted256.shared."+n,!!x&&!!y&&eq(x.type,y.type),n);}
 const immediate=U.subst(U.parseLean(api256.result),{start:j,finish:{k:"id",v:ex.v}});
 add("same.return.immediate.raw01",eq(ex.body.b,immediate),"The same selected returnFinish equals j and retains exactly the raw P0/1 conclusion.");
 add("accepted256.single.call",(input.source.match(/\bsame_selected_lower_four_exit_is_immediate\b/g)||[]).length===1&&input.source.includes("P U W L j returnFinish hQ hLW hcQ hcB hcC hsmall\n    after returnRoom states nines atReturn"),"Same supplied witness and all retained finite-run facts.");
 add("exact.witness.unpack",input.source.includes("obtain ⟨returnFinish,after,returnRoom,states,nines,atReturn⟩ := supplied"),"Single existential elimination.");
 add("exact.witness.return",input.source.includes("⟨after,returnRoom,states,nines,atReturn⟩,immediate.1,immediate.2"),"No replacement finish or weakened run.");
 const a242=JSON.parse(input.admission242),a256=JSON.parse(input.admission256);
 add("accepted242.source.authority",JSON.stringify(a242).includes(input.source242Git),"Actual admission body is directly bound.");
 add("accepted256.source.authority",a256.source?.git_blob_sha1===input.source256Git,"Actual admitted594963f1 source, not historical preparation.");
 const p=JSON.parse(input.parentPeer);
 add("genuine264.source.authority",p.source?.git_blob_sha1===input.parentGit&&p.status==="PASS_SOURCE_REVIEW_NATIVE_PENDING","Parent source peer is genuine; native acceptance is not inferred.");
 function blocks(s){const ms=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)/gm)];return ms.map((m,i)=>({name:m[1],text:s.slice(m.index,ms[i+1]?.index??s.indexOf("\n#check",m.index)).trimEnd()}));}
 const cs=blocks(input.source),donor=blocks(input.source263);
 for(const n of ["row_high","row_ng","inside_extended","high_zero_sum"]){add("exact.zero.credit.helper."+n,cs.find(x=>x.name===n)?.text===donor.find(x=>x.name===n)?.text,"Exact original donor body.");}
 add("source.declaration.inventory",cs.length===13,"Eleven private lemmas, one state definition, one public theorem.");
 add("two.current.imports",JSON.stringify(input.source.match(/^import .+$/gm))===JSON.stringify(["import OneEightLow111BaseOneFifteenNextPortsCore","import OneEightLow111GlobalSmallFourImmediateExitCore"]),"No new HeadTen or caller-supplier hypothesis.");
 add("six.conclusion.guards",input.source.includes("intro pOne qEleven uNine qFifteen uFive qZero"),"Specific existing branch is retained as conclusion guards.");
 add("same.physical.indices",input.source.includes("let n := (((((finish+1)+1)+1)+1)+1)\n  let j := n+1"),"n=finish+5, j=n+1.");
 add("actual.zero.reflected",input.source.includes("five_zero_reflected_bits (U n) (Q n) a b c uFive qZero selected.1"),"All three zero reflected bits derive from the actual Q balance.");
 add("actual.low010",input.source.includes("change carry U j=0 at uLow")&&input.source.includes("change carry R j=0 at rLow")&&input.source.includes("have tLow : carry T j=1 := selected.2"),"Physical low carries inherited from264.");
 add("phase.same.matched5",input.source.includes("same_matched_ancestor_phase_step P U W n 5\n    hP jRoom hGrowP hPU (by decide) matchedFive"),"Same P,U and index; no phase reset.");
 add("actual.lower4",input.source.includes("five_normal_impossible (U j) base uBound emission")&&input.source.includes("five_upper_impossible (U j) uBound upper.2")&&input.source.includes("⟨lower.1,five_lower_four (U j) lower.2⟩"),"Only the actual Lower phase remains.");
 add("exact.return.frame.constructor",input.source.includes("⟨jRoom,lower,Or.inl uFour,tNine,rNine,\n      uLow,tLow,rLow,xOne,yZero,zZero,qEighteen⟩"),"Full twelve-field LowerFourRunState.");
 add("public.no.omega",!/\bomega\b/.test(input.source.slice(source.proofStart,input.source.indexOf("\n#check",source.proofStart))),"No broad-context arithmetic in the public wrapper.");
 add("no.proof.placeholders",!/\b(?:sorry|admit|axiom|native_decide|unsafe|by_contra|repeat)\b|#eval|run_tac|Nat\.reduceEq/.test(input.source),"No placeholder, reserved identifier or known unsupported tactic.");
 add("no.new.finite.proof",!/\binduction\b|\bWellFounded\b|\bClassical\.choose\b|\bExists\.choose\b/.test(input.source),"Finite existence is entirely supplied by accepted242.");
 add("source.outputs2",(input.source.match(/^#(?:check|print axioms).+$/gm)||[]).length===2,"Two current source outputs.");
 add("audit.outputs2",(input.audit.match(/^#(?:check|print axioms).+$/gm)||[]).length===2,"Two full literal outputs.");
 add("full.predicate.expansion",!/\b(?:Admissible|Matched|LowerMismatch|UpperMismatch|LowerFourMatchedExit|LowerFourRunState|BaseOneFiveZeroLowerFourReturn|BaseOneFifteenNextPorts|BaseOneMatchedOneNextPorts|BaseOneElevenNineContinuation)\b/.test(literal.header+" "+literal.result),"All project predicates and Admissible expanded.");
 for(const r of input.currentBodyJoins)add("whole.current.body."+r.path,r.pass,"Independent carrier/index/full hash join.");
 return{schema:"source268-independent-current-comparisons-v1",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,all_pass:rows.every(x=>x.pass),rows,author101_rerun:false,old_suites_rerun:false,native_execution:false};
}
