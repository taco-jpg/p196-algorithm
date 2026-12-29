function verifySource247(ctx){
  const rows=[];
  const add=(name,pass,detail=null)=>rows.push({name,pass:!!pass,...(detail===null?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(canonicalAst(a))===JSON.stringify(canonicalAst(b));
  const source=ctx.source,audit=ctx.audit;
  const defs=makeDefinitions([ctx.source228,ctx.source242,ctx.source244,source]);
  const names=["same_base_two_lower_one_sixteen_seventeen_return","same_small_low110_four_six_eleven_base_two_middle_refinement"];
  const interfaces=[];
  for(const name of names){
    const d=literalDeclaration(source,name),l=literalDeclaration(audit,"literal_"+name);
    const bs=binders(d.header),ls=binders(l.header),used=new Set();
    add(name+": public and literal arities17",bs.length===17&&ls.length===17);
    for(let i=0;i<bs.length;i++){
      add(name+": binder name "+i,bs[i].name===ls[i].name);
      add(name+": full binder type "+bs[i].name,eq(expand(bs[i].type,defs,used),ls[i].type));
    }
    add(name+": complete expanded conclusion",eq(expand(parseLean(d.result),defs,used),parseLean(l.result)));
    add(name+": exact full literal application",audit.includes("  exact "+name+" "+bs.map(x=>x.name).join(" ")));
    interfaces.push({name,arguments:bs.map(x=>x.name),used_definitions:[...used].sort()});
  }
  const parent=literalDeclaration(ctx.source244,"same_small_low110_four_six_eleven_base_two_refinement");
  const current=literalDeclaration(source,names[1]),pb=binders(parent.header),cb=binders(current.header);
  add("original17 parent arity retained",pb.length===17&&cb.length===17);
  for(let i=0;i<pb.length;i++)add("original17 unchanged caller "+pb[i].name,pb[i].name===cb[i].name&&eq(pb[i].type,cb[i].type));
  const result=parseLean(current.result);
  add("whole244 parent exact first conjunct",result.k==="op"&&result.op==="∧"&&eq(result.a,parseLean(parent.result)));
  const generic=literalDeclaration(source,names[0]),gbs=binders(generic.header);
  const parentGeneric=literalDeclaration(ctx.source246,"same_base_two_lower_one_eighteen_return"),oldg=binders(parentGeneric.header);
  add("generic17 reuses existing244-supported caller telescope",gbs.length===oldg.length&&gbs.every((b,i)=>b.name===oldg[i].name&&eq(b.type,oldg[i].type)));
  add("Q16/Q17 remain conclusion guards",generic.result.includes("L (j+1)=16 ∨")&&generic.result.includes("L (j+1)=17) →"));
  const genBody=source.slice(source.indexOf("theorem "+names[0]),source.indexOf("theorem "+names[1]));
  const mainBody=source.slice(source.indexOf("theorem "+names[1]),source.indexOf("#check "+names[0]));
  add("one accepted finite-existence invocation",(genBody.match(/same_lower_head_ten_finite_matched_return P U W k/g)||[]).length===1);
  add("accepted10 exact argument order",genBody.includes("same_lower_head_ten_finite_matched_return P U W k\n      hP hGrowP hPU hP0 inside lower"));
  add("later SAME witness retained in final constructor",genBody.includes("⟨finish,base,after,before,baseBound,matched,emission,run,\n    allFrames,allRows,endpoint,atSixteen,atSeventeen⟩"));
  add("source244 invoked once",(mainBody.match(/same_small_low110_four_six_eleven_base_two_refinement P U W L i/g)||[]).length===1);
  add("original first witness taken from exact parent",mainBody.includes("previous.2 qFour uSix qEleven"));
  add("original first finish and run retained",mainBody.includes("⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit,?_⟩"));
  add("new attachment uses original finish+1",mainBody.includes("same_base_two_lower_one_sixteen_seventeen_return P U W L (finish+1)"));
  add("same base-two hypothesis supplied",mainBody.includes("(atBaseTwo uTwelve)"));
  add("public generic has no omega",!/\bomega\b/.test(genBody));
  add("public original wrapper has no omega",!/\bomega\b/.test(mainBody));
  add("no unsupported proof or replacement choice",!/\b(?:Classical\.choose|Exists\.choose|Nat\.find|sorry|admit|axiom|unsafe)\b/.test(source.replace(/^#print axioms.*$/gm,"")));
  const query=s=>s.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
  const expected=names.flatMap(x=>["#check "+x,"#print axioms "+x]);
  add("four ordered source commands",JSON.stringify(query(source))===JSON.stringify(expected));
  add("four ordered literal commands",JSON.stringify(query(audit))===JSON.stringify(expected.map(x=>x.replace(/(#check |#print axioms )/,"$1literal_"))));
  add("exact two direct imports",JSON.stringify(source.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import OneEightLow111FourBaseTwoLowerOne","import OneEightLow111LowerReturn"]));
  add("audit imports only current module",audit.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import OneEightLow111FourBaseTwoMiddleReturn");
  function block(s,name){
    const marker="private theorem "+name,st=s.indexOf(marker);if(st<0)return null;
    const nx=s.slice(st+1).search(/\n(?:private theorem|theorem|def) /);
    return s.slice(st,nx<0?s.length:st+1+nx).trimEnd();
  }
  for(const name of ["row_bit","row_high","row_low","row_ng","room_after_nonhead","inside_extended","inside_of_room","offset_after_start","previous_before_finish","interval_reconstruction"])
    add("exact reused private helper "+name,block(source,name)===block(ctx.source246,name));
  const lower=literalDeclaration(ctx.lowerReturn,"same_lower_head_ten_finite_matched_return");
  add("accepted finite supplier arity10",binders(lower.header).length===10);
  function openTwo(ast){if(ast.k!=="∃"||ast.body.k!=="∃")throw Error("two witnesses required");return{vars:[ast.v,ast.body.v],body:ast.body.body};}
  function conjunctions(ast){return ast.k==="op"&&ast.op==="∧"?[ast.a,...conjunctions(ast.b)]:[ast];}
  const oldDef=definitionBlocks(ctx.lowerReturn).find(x=>x.name==="LowerHeadTenReturn");
  const newDef=definitionBlocks(source).find(x=>x.name==="LowerOneMiddleFiniteReturn");
  const oo=openTwo(oldDef.ast),nn=openTwo(newDef.ast),oc=conjunctions(oo.body),nc=conjunctions(nn.body);
  add("original later witnesses unchanged",JSON.stringify(oo.vars)===JSON.stringify(nn.vars));
  add("six original fields plus five refinements",oc.length===6&&nc.length===11);
  for(let i=0;i<oc.length;i++)add("retained accepted finite field "+i,eq(oc[i],nc[i]));
  add("all-frame interval includes same endpoint",source.includes("∀ s,k<s → s≤finish → MiddleZeroZeroFrame U L k s"));
  add("Lower row interval excludes matched endpoint",source.includes("∀ s,k<s → s<finish → MiddleLowerNineRow U L s"));
  add("Q16 conclusion permits only immediate accepted finish",source.includes("finish=k+1 ∧ base≤2 ∧ carry R finish=0 ∧ carry R (L-finish)=0"));
  add("Q16 contradiction uses same first Lower row",genBody.includes("allRows (k+1) (Nat.lt_succ_self k) later")&&genBody.includes("rHighOne.symm.trans rHighZero"));
  add("Q17 immediate and delayed alternatives retained",source.includes("(finish=k+1 ∧ carry R finish=0 ∧ carry R (L-finish)=1 ∧ 2≤base) ∨\n    (k+1<finish ∧ carry R finish=1)"));
  add("first low-R0 later low-R1 retained",source.includes("((s=k+1 ∧ carry R s=0) ∨ (k+1<s ∧ carry R s=1))"));
  add("Lower Q polynomial preserves actual low-R and after-R bit",source.includes("Q s=16+rho+z"));
  add("matched endpoint preserves all free bits",source.includes("rho≤1 ∧ d≤1 ∧ x≤1 ∧ y≤1 ∧ z≤1"));
  add("matched exact T/R and division balances retained",source.includes("T finish=2*base+x ∧ R finish=4*base+2*x+y ∧ T finish+y<10")&&source.includes("(R finish+z)/10=d"));
  add("both reflected endpoint cases retained",source.includes("(d=0 → base≤2 ∧ R finish+z<10) ∧ (d=1 → 2≤base)"));
  add("endpoint P ports derived from retained predecessor",source.includes("run (finish-1) fromStart previousBefore")&&source.includes("same_lower_ancestor_phase_step P U W (finish-1)"));
  add("retained matched endpoint P value and carry ports explicit",source.includes("Matched P W finish base ∧ P finish=base ∧\n    carry P (finish+1)=0 ∧ carry P (W-finish)=0"));
  add("no new endpoint chosen by phase alternatives",block(source,"retained_lower_endpoint_ports").includes("hP previousRoom hGrowP hPU previousLower).1")&&!block(source,"retained_lower_endpoint_ports").includes("phase.2"));
  add("endpoint room derived with actual P/base bound",source.includes("small_actual_p_not_head (P s) base pValue smallBase")&&source.includes("room_after_nonhead P W s hP inside hP0 nonhead"));
  add("Q13/Q18 entry or source imports absent",!source.split("\n").filter(x=>x.startsWith("import ")).some(x=>/Thirteen|Eighteen/.test(x)));
  const admission=JSON.parse(ctx.lowerAdmission),queue=JSON.parse(ctx.sourceQueue),node=queue.nodes.find(x=>x.module==="OneEightLow111LowerReturn");
  add("actual selected Lower supplier admitted three-pass",admission.modules.some(x=>x.module==="OneEightLow111LowerReturn"&&x.status==="THREE_PASS_COMPONENT"));
  add("accepted exact source bound by original queue",node.source.binding.git_blob_sha1===fingerprint(ctx.lowerReturn).git_blob_sha1&&node.source.binding.sha256===fingerprint(ctx.lowerReturn).sha256);
  add("actual admission consumes original source queue",admission.source_commit==="ac91e75f3e4bfe5593ab54a0ecf382ff6f80cbe7");
  const phase=literalDeclaration(ctx.phase,"same_lower_ancestor_phase_step");
  add("accepted phase arity9 exact",binders(phase.header).length===9);
  add("accepted phase gives required predecessor reflected cut",phase.result.startsWith("carry A (V - (i + 1)) = 0 ∧"));
  const endpoint=[],repeats=[],starts=[];
  for(let rho=0;rho<=1;rho++)for(let base=0;base<=8;base++)for(let x=0;x<=1;x++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++){
    const u=base+10,t=u%10+(u+x)%10,r=t%10+(t+y)%10,q=(r+rho)%10+(r+z)%10,d=Math.floor((r+z)/10);
    if(Math.floor((u+x)/10)!==1||Math.floor((t+y)/10)!==0)continue;
    const pass=base<=4&&t===2*base+x&&r===4*base+2*x+y&&t+y<10&&Math.floor(u/10)===1&&Math.floor(t/10)===0&&Math.floor((r+rho)/10)<=1&&
      (d!==0||(base<=2&&r+z<10))&&(d!==1||2<=base)&&
      (rho!==0||d!==0||(q===2*r+z&&Math.floor((r+rho)/10)===0));
    endpoint.push({rho,d,base,u,t,r,q,x,y,z,lowAfter:[Math.floor(u/10),Math.floor(t/10),Math.floor((r+rho)/10)],pass});
  }
  for(let rho=0;rho<=1;rho++)for(let x=0;x<=1;x++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++){
    const u=9,t=u%10+(u+x)%10,r=t%10+(t+y)%10,q=(r+rho)%10+(r+z)%10,d=Math.floor((r+z)/10);
    if(Math.floor((u+x)/10)===1&&Math.floor((t+y)/10)===0)repeats.push({rho,d,u,t,r,q,x,y,z,pass:t===9&&r===18&&q===16+rho+z&&x===1&&y===0&&d===1&&Math.floor((r+rho)/10)===1});
  }
  for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){const q=12+4*a+2*b+c;if(q===16||q===17)starts.push({a,b,c,q});}
  add("all76 new matched rows satisfy current scalar endpoint",endpoint.length===76&&endpoint.every(x=>x.pass),{tested_bit_rows:144,compatible_rows:76});
  for(const rho of [0,1])for(const d of [0,1]){
    const selected=endpoint.filter(x=>x.rho===rho&&x.d===d),bases=[...new Set(selected.map(x=>x.base))];
    add("endpoint rho"+rho+"/d"+d+" exact compatible bases",selected.length===19&&JSON.stringify(bases)===JSON.stringify(d===0?[0,1,2]:[2,3,4]));
  }
  add("all4 new Lower rows preserve exact transition",repeats.length===4&&repeats.every(x=>x.pass),{tested_bit_rows:16,compatible_rows:4});
  add("only actual100/101 inlet bits select Q16/Q17",JSON.stringify(starts)===JSON.stringify([{a:1,b:0,c:0,q:16},{a:1,b:0,c:1,q:17}]));
  for(const [name,text] of [["source",source],["literal",audit]]){
    let depth=0,min=0;for(const ch of text.replace(/\/-[\s\S]*?-\//g,"")){if(ch==="(")depth++;if(ch===")")depth--;min=Math.min(min,depth);}
    add(name+": balanced parentheses",depth===0&&min===0);
    add(name+": strict options retained",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 8000000"].every(x=>text.includes(x)));
  }
  return{schema:"p196-source247-current-author-comparisons-v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",comparison_count:rows.length,rows,interfaces,new_scalar_rows:{endpoint,repeats,starts},native:false,old_suites_repeated:0};
}
