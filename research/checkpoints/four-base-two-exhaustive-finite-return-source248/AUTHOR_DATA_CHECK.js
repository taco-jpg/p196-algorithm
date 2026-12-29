function verifySource248(ctx) {
  const rows=[],add=(name,pass,detail=null)=>rows.push({name,pass:!!pass,...(detail===null?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(canonicalAst(a))===JSON.stringify(canonicalAst(b));
  const source=ctx.source,audit=ctx.audit;
  const defs=makeDefinitions([ctx.source228,ctx.source242,ctx.source244,ctx.source246,ctx.source247,source]);
  const names=["same_base_two_lower_one_exhaustive_return","same_small_low110_four_six_eleven_base_two_exhaustive_refinement"];
  const parentNames=["same_base_two_lower_one_sixteen_seventeen_return","same_small_low110_four_six_eleven_base_two_middle_refinement"];
  const interfaces=[];
  for(let ni=0;ni<names.length;ni++){
    const name=names[ni],d=literalDeclaration(source,name),l=literalDeclaration(audit,"literal_"+name),parent=literalDeclaration(ctx.source247,parentNames[ni]);
    const bs=binders(d.header),ls=binders(l.header),ps=binders(parent.header),used=new Set();
    add(name+": public/full literal arity17",bs.length===17&&ls.length===17);
    for(let i=0;i<bs.length;i++){
      add(name+": literal binder name "+i,bs[i].name===ls[i].name);
      add(name+": full literal binder type "+bs[i].name,eq(expand(bs[i].type,defs,used),ls[i].type));
    }
    add(name+": full expanded conclusion",eq(expand(parseLean(d.result),defs,used),parseLean(l.result)));
    add(name+": exact full literal application",audit.includes("  exact "+name+" "+bs.map(x=>x.name).join(" ")));
    add(name+": same17 parent arity",ps.length===17);
    for(let i=0;i<bs.length;i++)add(name+": unchanged parent caller "+bs[i].name,bs[i].name===ps[i].name&&eq(bs[i].type,ps[i].type));
    const result=parseLean(d.result);
    add(name+": complete source247 parent first conjunct",result.k==="op"&&result.op==="∧"&&eq(result.a,parseLean(parent.result)));
    interfaces.push({name,arguments:bs.map(x=>x.name),used_definitions:[...used].sort(),expanded_result_fingerprint:fingerprint(JSON.stringify(canonicalAst(expand(parseLean(d.result),defs))))});
  }
  const main=literalDeclaration(source,names[1]),mainAst=parseLean(main.result);
  const parent244=literalDeclaration(ctx.source244,"same_small_low110_four_six_eleven_base_two_refinement");
  add("entire original244 result still retained",eq(mainAst.a.a,parseLean(parent244.result)));
  const genericBody=source.slice(source.indexOf("theorem "+names[0]),source.indexOf("theorem "+names[1]));
  const mainBody=source.slice(source.indexOf("theorem "+names[1]),source.indexOf("#check "+names[0]));
  const joinBody=source.slice(source.indexOf("private theorem existing_base_two_exhaustive_join"),source.indexOf("theorem "+names[0]));
  add("one source247 generic parent invocation",(genericBody.match(/same_base_two_lower_one_sixteen_seventeen_return P U W L j/g)||[]).length===1);
  add("one source247 original parent invocation",(mainBody.match(/same_small_low110_four_six_eleven_base_two_middle_refinement P U W L i/g)||[]).length===1);
  add("original first witness taken from same previous.2",mainBody.includes("previous.2 qFour uSix qEleven"));
  add("original first witness constructor unchanged",mainBody.includes("⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit,?_⟩"));
  add("exact selected base-two payload retained",mainBody.includes("have current := atBaseTwo uTwelve")&&mainBody.includes("exact ⟨current,joined⟩"));
  add("join consumes existing middle guard from same payload",mainBody.includes("existing_base_two_exhaustive_join P U W L (finish+1)")&&mainBody.includes("hcR current.1 current.2"));
  add("generic join consumes its exact retained parent",genericBody.includes("hcR previous.1 previous.2")&&genericBody.includes("exact ⟨previous,joined⟩"));
  add("accepted reflected-one invoked once",(joinBody.match(/same_head_ten_lower_reflected_one P U W L k/g)||[]).length===1);
  add("accepted13 exact argument order",joinBody.includes("same_head_ten_lower_reflected_one P U W L k\n      hP hU hLW hGrowP hPU hP0 inside lower"));
  add("k inside derived from existing room",joinBody.includes("have inside : k<W := Nat.lt_trans (Nat.lt_succ_self k) room"));
  add("actual reflected variable matches exact k",joinBody.includes("let k := j+1")&&joinBody.includes("let a := carry U (L-(k+1))"));
  add("Q15 branch contradicted by same actual bit",joinBody.includes("aZero.symm.trans actualOne"));
  add("Q16/Q17 accepted existing witness used directly",joinBody.includes("allFrames,allRows,endpoint,atSixteen,atSeventeen⟩ := middleGuard middle"));
  add("Q16/Q17 witness constructor retains every field",joinBody.includes("Or.inl ⟨middle,allFrames,allRows,endpoint,atSixteen,atSeventeen⟩"));
  add("Q18 invokes existing246 once",(joinBody.match(/same_base_two_lower_one_eighteen_return P U W L j/g)||[]).length===1);
  add("Q18 exact17 supplier arguments",joinBody.includes("hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR retainedState).2 qEighteen"));
  add("Q18 witness constructor retains every field",joinBody.includes("Or.inr ⟨qEighteen,allFrames,allRows,endpoint⟩"));
  add("both branches retain their exact six shared fields",(joinBody.match(/⟨finish,base,after,before,baseBound,matched,emission,run,/g)||[]).length===4);
  add("no finite existence invocation or reproving",!/same_lower_head_ten_finite_matched_return|Nat\.strongRecOn|\binduction\b/.test(source));
  add("no row transition reproving",!/folded_carry_transition|folded_emission|private theorem row_/.test(source));
  add("no omega in new composition",!/\bomega\b/.test(source));
  add("closed numeral distinction before decide",source.includes("rcases choices with rfl | rfl | rfl <;> decide"));
  add("no sorry/admit/axiom/choice substitution",!/\b(?:sorry|admit|axiom|unsafe|Classical\.choose|Exists\.choose|Nat\.find)\b/.test(source.replace(/^#print axioms.*$/gm,"")));
  const ds=definitionBlocks(source),oldMiddle=definitionBlocks(ctx.source247).find(x=>x.name==="LowerOneMiddleFiniteReturn"),oldEighteen=definitionBlocks(ctx.source246).find(x=>x.name==="LowerOneEighteenFiniteReturn");
  const combined=ds.find(x=>x.name==="BaseTwoExhaustiveFiniteReturn");
  function openTwo(a){if(a.k!=="∃"||a.body.k!=="∃")throw Error("two exact return witnesses required");return{names:[a.v,a.body.v],body:a.body.body};}
  function cs(a){return a.k==="op"&&a.op==="∧"?[a.a,...cs(a.b)]:[a];}
  const mid=openTwo(oldMiddle.ast),eigh=openTwo(oldEighteen.ast),both=openTwo(combined.ast);
  const mc=cs(mid.body),ec=cs(eigh.body),bc=cs(both.body);
  add("later exact finish/base binder names preserved",JSON.stringify(mid.names)===JSON.stringify(eigh.names)&&JSON.stringify(mid.names)===JSON.stringify(both.names));
  add("common result has original six fields plus tagged branch",mc.length===11&&ec.length===9&&bc.length===7);
  for(let i=0;i<6;i++){
    add("retained middle common field "+i,eq(bc[i],mc[i]));
    add("retained eighteen common field "+i,eq(bc[i],ec[i]));
  }
  const tagged=bc[6];add("only two existing return branches",tagged.k==="op"&&tagged.op==="∨");
  const left=cs(tagged.a),right=cs(tagged.b);
  add("middle tag preserves both Q16 and Q17",eq(left[0],parseLean("nextColumns (nextColumns (nextColumns U L) L) L k=16 ∨ nextColumns (nextColumns (nextColumns U L) L) L k=17")));
  add("eighteen tag exact actual Q18",eq(right[0],parseLean("nextColumns (nextColumns (nextColumns U L) L) L k=18")));
  add("middle payload has exactly its five original refinements",left.length===6);
  add("eighteen payload has exactly its three original refinements",right.length===4);
  for(let i=0;i<5;i++)add("complete retained middle refinement "+i,eq(left[i+1],mc[i+6]));
  for(let i=0;i<3;i++)add("complete retained eighteen refinement "+i,eq(right[i+1],ec[i+6]));
  const oldOuter=definitionBlocks(ctx.source247).find(x=>x.name==="LowerFourFirstMatchedExitWithBaseTwoMiddle").ast;
  const newOuter=ds.find(x=>x.name==="LowerFourFirstMatchedExitWithBaseTwoExhaustive").ast;
  add("same original first witness binder",oldOuter.k==="∃"&&newOuter.k==="∃"&&oldOuter.v===newOuter.v);
  const oc=cs(oldOuter.body),nc=cs(newOuter.body);
  add("same first-exit field count",oc.length===6&&nc.length===6);
  for(let i=0;i<5;i++)add("retained complete first-exit field "+i,eq(oc[i],nc[i]));
  add("unchanged first-exit U12 guard",oc[5].op==="→"&&nc[5].op==="→"&&eq(oc[5].a,nc[5].a));
  add("whole current base-two payload retained",nc[5].b.op==="∧"&&eq(oc[5].b,nc[5].b.a));
  const supplier=literalDeclaration(ctx.reflected,"same_head_ten_lower_reflected_one");
  add("accepted reflected-one exact13",binders(supplier.header).length===13);
  add("accepted reflected-one actual index conclusion",supplier.result==="carry U (L-(i+1))=1");
  add("accepted reflected-one needs only i<W",supplier.header.includes("(hi : i<W)")&&!supplier.header.includes("(hi : i+1<W)"));
  const admission=JSON.parse(ctx.reflectedAdmission);
  add("selected accepted consumer actual three-pass receipt",admission.status==="THREE_PASS_COMPONENT"&&admission.module==="HeadTenTransientReflectedCarries");
  add("accepted receipt exactly binds whole source",admission.source_binding.git_blob_sha1===fingerprint(ctx.reflected).git_blob_sha1&&admission.source_binding.sha256===fingerprint(ctx.reflected).sha256);
  for(const [tag,peerText,parentSource]of [["246",ctx.peer246,ctx.source246],["247",ctx.peer247,ctx.source247]]){
    const peer=JSON.parse(peerText);
    add("current genuine source"+tag+" peer exact source",peer.source.git_blob_sha1===fingerprint(parentSource).git_blob_sha1&&peer.source.sha256===fingerprint(parentSource).sha256);
    add("current genuine source"+tag+" status remains source-only",peer.status==="PASS_CURRENT_SOURCE_ONLY_NATIVE_REQUIRED");
  }
  const expected=names.flatMap(x=>["#check "+x,"#print axioms "+x]),queries=s=>s.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
  add("four ordered source outputs",JSON.stringify(queries(source))===JSON.stringify(expected));
  add("four ordered full-audit outputs",JSON.stringify(queries(audit))===JSON.stringify(expected.map(x=>x.replace(/(#check |#print axioms )/,"$1literal_"))));
  add("only exact three source imports",JSON.stringify(source.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import OneEightLow111FourBaseTwoEighteenReturn","import OneEightLow111FourBaseTwoMiddleReturn","import HeadTenTransientReflectedCarries"]));
  add("literal imports only selected current source",audit.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import OneEightLow111FourBaseTwoExhaustiveReturn");
  for(const[name,s]of [["source",source],["audit",audit]]){
    let depth=0,min=0;for(const ch of s.replace(/\/-[\s\S]*?-\//g,"")){if(ch==="(")depth++;if(ch===")")depth--;min=Math.min(min,depth);}
    add(name+": balanced parentheses",depth===0&&min===0);
    add(name+": strict options retained",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 2048","set_option maxHeartbeats 8000000"].every(x=>s.includes(x)));
  }
  return{schema:"p196-source248-current-author-comparisons-v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",comparison_count:rows.length,rows,interfaces,independent_review:false,native_execution:0,old_suites_repeated:0};
}
