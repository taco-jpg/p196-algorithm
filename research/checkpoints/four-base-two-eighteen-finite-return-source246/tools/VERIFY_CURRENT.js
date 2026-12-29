function verifySource246(ctx){
  const rows=[];
  const add=(name,pass,detail=null)=>rows.push({name,pass:!!pass,...(detail===null?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(canonicalAst(a))===JSON.stringify(canonicalAst(b));
  const source=ctx.source,audit=ctx.audit;
  const defs=makeDefinitions([ctx.source228,ctx.source242,ctx.source244,ctx.lowerReturn,source]);
  const names=["same_base_two_lower_one_eighteen_return","same_small_low110_four_six_eleven_base_two_eighteen_refinement"];
  const interfaces=[];
  for(const name of names){
    const d=literalDeclaration(source,name),l=literalDeclaration(audit,"literal_"+name);
    const bs=binders(d.header),ls=binders(l.header),used=new Set();
    add(name+": public and literal arities17",bs.length===17&&ls.length===17);
    for(let i=0;i<bs.length;i++){
      add(name+": binder name "+i,bs[i].name===ls[i].name);
      add(name+": full binder type "+bs[i].name,eq(expand(bs[i].type,defs,used),ls[i].type));
    }
    const expanded=expand(parseLean(d.result),defs,used);
    add(name+": complete expanded conclusion",eq(expanded,parseLean(l.result)));
    const application="  exact "+name+" "+bs.map(x=>x.name).join(" ");
    add(name+": exact full literal application",audit.includes(application));
    interfaces.push({name,arguments:bs.map(x=>x.name),used_definitions:[...used].sort()});
  }
  const parent=literalDeclaration(ctx.source244,"same_small_low110_four_six_eleven_base_two_refinement");
  const current=literalDeclaration(source,names[1]),pb=binders(parent.header),cb=binders(current.header);
  add("original17 parent arity retained",pb.length===17&&cb.length===17);
  for(let i=0;i<pb.length;i++)add("original17 unchanged caller "+pb[i].name,pb[i].name===cb[i].name&&eq(pb[i].type,cb[i].type));
  const result=parseLean(current.result);
  add("whole244 parent is exact first conjunct",result.k==="op"&&result.op==="∧"&&eq(result.a,parseLean(parent.result)));
  const generic=literalDeclaration(source,names[0]),gbs=binders(generic.header);
  add("Q18 is not an added generic binder",gbs.length===17&&!gbs.some(x=>/Eighteen|qValue|qEighteen|room/.test(x.name)));
  add("Q18 is retained as conclusion guard",generic.result.includes("L (j+1)=18 →"));
  const genBody=source.slice(source.indexOf("theorem "+names[0]),source.indexOf("theorem "+names[1]));
  const mainBody=source.slice(source.indexOf("theorem "+names[1]),source.indexOf("#check "+names[0]));
  add("one accepted finite-existence invocation",(genBody.match(/same_lower_head_ten_finite_matched_return P U W k/g)||[]).length===1);
  add("accepted10 supplier argument order",genBody.includes("same_lower_head_ten_finite_matched_return P U W k\n      hP hGrowP hPU hP0 inside lower"));
  add("later existing witness fields retained exactly",genBody.includes("⟨finish,base,after,before,baseBound,matched,emission,run,allFrames,allRows,endpoint⟩"));
  add("original244 supplier invoked once",(mainBody.match(/same_small_low110_four_six_eleven_base_two_refinement P U W L i/g)||[]).length===1);
  add("original first witness extracted from same parent",mainBody.includes("previous.2 qFour uSix qEleven"));
  add("original first witness finish/run unchanged",mainBody.includes("⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit,?_⟩"));
  add("lower-one input uses same first finish",mainBody.includes("same_base_two_lower_one_eighteen_return P U W L (finish+1)"));
  add("same retained base-two conclusion supplies input",mainBody.includes("(atBaseTwo uTwelve)"));
  add("public generic contains no omega",!/\bomega\b/.test(genBody));
  add("public original wrapper contains no omega",!/\bomega\b/.test(mainBody));
  add("no finite witness choice substitution",!/\b(?:Classical\.choose|Exists\.choose|Nat\.find|sorry|admit|axiom|unsafe)\b/.test(source.replace(/^#print axioms.*$/gm,"")));
  const query=s=>s.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
  const expected=names.flatMap(x=>["#check "+x,"#print axioms "+x]);
  add("four exact ordered source commands",JSON.stringify(query(source))===JSON.stringify(expected));
  add("four exact ordered literal commands",JSON.stringify(query(audit))===JSON.stringify(expected.map(x=>x.replace(/(#check |#print axioms )/,"$1literal_"))));
  add("only two intended direct imports",JSON.stringify(source.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import OneEightLow111FourBaseTwoLowerOne","import OneEightLow111LowerReturn"]));
  add("literal imports only current module",audit.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import OneEightLow111FourBaseTwoEighteenReturn");
  function privateBlock(s,name){
    const marker="private theorem "+name,st=s.indexOf(marker);
    if(st<0)return null;
    const nx=s.slice(st+1).search(/\n(?:private theorem|theorem|def) /);
    return s.slice(st,nx<0?s.length:st+1+nx).trimEnd();
  }
  for(const name of ["row_bit","row_high","row_low","row_ng","room_after_nonhead"])
    add("byte-exact reused helper "+name,privateBlock(source,name)===privateBlock(ctx.source244,name));
  const lower=literalDeclaration(ctx.lowerReturn,"same_lower_head_ten_finite_matched_return");
  add("accepted finite supplier exactly10 arguments",binders(lower.header).length===10);
  const oldDef=definitionBlocks(ctx.lowerReturn).find(x=>x.name==="LowerHeadTenReturn");
  const newDef=definitionBlocks(source).find(x=>x.name==="LowerOneEighteenFiniteReturn");
  function openTwo(ast){if(ast.k!=="∃"||ast.body.k!=="∃")throw Error("two witnesses required");return{vars:[ast.v,ast.body.v],body:ast.body.body};}
  function conjuncts(ast){if(ast.k==="op"&&ast.op==="∧")return[ast.a,...conjuncts(ast.b)];return[ast];}
  const oo=openTwo(oldDef.ast),nn=openTwo(newDef.ast),oc=conjuncts(oo.body),nc=conjuncts(nn.body);
  add("later witness has original finite contract plus three refinements",oc.length===6&&nc.length===9&&JSON.stringify(oo.vars)===JSON.stringify(nn.vars));
  for(let i=0;i<oc.length;i++)add("retained accepted finite field "+i,eq(oc[i],nc[i]));
  add("finite run frame carries every intermediate actual index",source.includes("∀ s,k<s → s≤finish → ZeroLowReflected110 U L s"));
  add("repeated row interval excludes matched endpoint",source.includes("∀ s,k<s → s<finish → EighteenNineRow U L s"));
  add("empty repeated interval remains permitted",!source.includes("k+1<finish"));
  add("endpoint room derived internally",source.includes("room_after_nonhead P W s hP inside hP0 nonhead"));
  add("endpoint same matched-base room proof",source.includes("choices pBit matched.1"));
  add("only new endpoints4/5/6/7",source.includes("(base=4 ∨ base=5 ∨ base=6 ∨ base=7)"));
  add("actual free x/y/z retained",source.includes("x≤1 ∧ y≤1 ∧ z≤1 ∧ T finish=2*base+x"));
  add("base4 outgoing100 retained",source.includes("Q finish=18 ∧ carry T (finish+1)=0"));
  add("base5/6/7 outgoing110 retained",source.includes("R finish+20=4*base+2*x+y ∧ carry T (finish+1)=1"));
  add("base7 exact actual-bit correlation retained",source.includes("Q finish=16+2*y+z ∧ (y=1 → z=0)"));
  add("no source245 import or port transplant",!source.split("\n").some(x=>/^import .*SmallBaseFuture/.test(x)));
  const admission=JSON.parse(ctx.lowerAdmission),queue=JSON.parse(ctx.sourceQueue),node=queue.nodes.find(x=>x.module==="OneEightLow111LowerReturn");
  add("accepted supplier is actual three-pass component",admission.modules.some(x=>x.module==="OneEightLow111LowerReturn"&&x.status==="THREE_PASS_COMPONENT"));
  add("source queue whole binding matches exact lower source",node.source.binding.git_blob_sha1===fingerprint(ctx.lowerReturn).git_blob_sha1&&node.source.binding.sha256===fingerprint(ctx.lowerReturn).sha256);
  add("admission consumes original published source queue",admission.source_commit==="ac91e75f3e4bfe5593ab54a0ecf382ff6f80cbe7");
  const endpoint=[];
  for(let base=0;base<=8;base++)for(let x=0;x<=1;x++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++){
    const u=base+10,t=u%10+(u+x)%10,r=t%10+(t+y)%10,q=r%10+(r+z)%10;
    if(Math.floor((u+x)/10)!==1||Math.floor((t+y)/10)!==1||Math.floor((r+z)/10)!==0)continue;
    const pass=[4,5,6,7].includes(base)&&t===2*base+x&&r+z<10&&q===2*r+z&&Math.floor(u/10)===1&&Math.floor(r/10)===0&&
      (base!==4||(x===1&&y===1&&z===0&&t===9&&r===9&&q===18&&Math.floor(t/10)===0))&&
      (base===4||(r+20===4*base+2*x+y&&Math.floor(t/10)===1))&&
      (base!==7||(x===0&&t===14&&r===8+y&&q===16+2*y+z&&(y!==1||z===0)));
    endpoint.push({base,u,t,r,q,x,y,z,pass});
  }
  add("all20 newly enumerated endpoint rows satisfy scalar conclusion",endpoint.length===20&&endpoint.every(x=>x.pass),{tested_bit_rows:72,compatible_rows:20});
  const repeats=[],starts=[];
  for(let x=0;x<=1;x++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++){
    const t=9%10+(9+x)%10,r=t%10+(t+y)%10,q=r%10+(r+z)%10;
    if(Math.floor((9+x)/10)===1&&Math.floor((t+y)/10)===1&&Math.floor((r+z)/10)===0)repeats.push({t,r,q,x,y,z});
    if(12+4*x+2*y+z===18)starts.push({x,y,z});
  }
  add("new repeated-row calculation is unique110",JSON.stringify(repeats)===JSON.stringify([{t:9,r:9,q:18,x:1,y:1,z:0}]));
  add("Q18 selects exactly original110 bits",JSON.stringify(starts)===JSON.stringify([{x:1,y:1,z:0}]));
  for(const [name,text] of [["source",source],["literal",audit]]){
    let depth=0,min=0;for(const ch of text.replace(/\/-[\s\S]*?-\//g,"")){if(ch==="(")depth++;if(ch===")")depth--;min=Math.min(min,depth);}
    add(name+": balanced literal parentheses",depth===0&&min===0);
    add(name+": strict options retained",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 8000000"].every(x=>text.includes(x)));
  }
  return{schema:"p196-source246-current-author-comparisons-v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",comparison_count:rows.length,rows,interfaces,new_scalar_rows:{endpoint,repeats,starts},native:false,old_suites_repeated:0};
}