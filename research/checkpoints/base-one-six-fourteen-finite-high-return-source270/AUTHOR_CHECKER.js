function verifySource270(input) {
 const U=(0,eval)(input.typeUtilities+"\n({parseLean,binders,makeDefinitions,expand,canonicalAst,literalDeclaration})");
 const defs=U.makeDefinitions([input.admissibleDefinition,input.source242,input.source258,input.source260,input.source261,input.parent,input.source231,input.source]);
 const rows=[];const add=(id,pass,detail)=>rows.push({id,pass:Boolean(pass),detail});
 const eq=(a,b)=>JSON.stringify(U.canonicalAst(a))===JSON.stringify(U.canonicalAst(b));
 function decl(s,name){const token="theorem "+name,start=s.indexOf(token);if(start<0||s.indexOf(token,start+token.length)>=0)throw Error("Nonunique "+name);const p=/:=\s*by\b/.exec(s.slice(start));if(!p)throw Error("Proof delimiter "+name);const chunk=s.slice(start,start+p.index);let dep=0,colon=-1;for(let i=token.length;i<chunk.length;i++){if("([{".includes(chunk[i]))dep++;if(")]}".includes(chunk[i]))dep--;if(chunk[i]===":"&&dep===0){colon=i;break;}}if(colon<0)throw Error("Result "+name);return{header:chunk.slice(0,colon),result:chunk.slice(colon+1).trim(),proofStart:start+p.index+p[0].length};}
 function body(s,name){const token="private theorem "+name,start=s.indexOf(token);if(start<0)throw Error("Missing helper "+name);const next=/\n(?:private theorem|def|theorem) /.exec(s.slice(start+1));if(!next)throw Error("Missing helper end "+name);return s.slice(start,start+1+next.index).trimEnd();}
 const name="same_selected_base_one_six_fourteen_finite_high_return";
 const d=decl(input.source,name),literal=decl(input.audit,name+"_literal"),parent=decl(input.parent,"same_selected_base_one_fifteen_next_ports");
 const bs=U.binders(d.header),ls=U.binders(literal.header),ps=U.binders(parent.header);
 add("public.arity",bs.length===22&&ls.length===22&&ps.length===22,"Current original22, full literal22, exact parent22.");
 bs.forEach((b,i)=>{
  add("parent.input."+i,ps[i]&&b.name===ps[i].name&&eq(b.type,ps[i].type),"Entire original parent input type and label.");
  add("literal.input."+i,ls[i]&&b.name===ls[i].name&&eq(U.expand(b.type,defs),ls[i].type),"Complete expanded literal input.");
 });
 const result=U.parseLean(d.result),expanded=U.expand(result,defs),literalResult=U.parseLean(literal.result);
 add("literal.complete.result",eq(expanded,literalResult),"Entire current result, all selected finite-return fields included.");
 add("parent.whole.source.result",result.k==="op"&&result.op==="∧"&&eq(result.a,U.parseLean(parent.result)),"The whole264 original result is exactly the first conjunct.");
 const parentLiteralName=[...input.parentAudit.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 add("parent.literal.single",parentLiteralName.length===1,"Whole held parent literal has one endpoint.");
 const parentLiteral=decl(input.parentAudit,parentLiteralName[0]);
 add("parent.whole.literal.result",eq(U.expand(result.a,defs),U.parseLean(parentLiteral.result)),"Independent whole parent literal result join.");
 let branch=result.b,guards=0;while(branch.k==="op"&&branch.op==="→"){guards++;branch=branch.b;}
 add("conclusion.guards",guards===6,"Six actual conclusion guards; no public extra inputs.");
 const args=["P","U","W","L","finish","hP","hU","hT","hR","hQ","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR","hcQ","hcB","hcC","hsmall","atExit"];
 const literalProof=input.audit.slice(literal.proofStart,input.audit.indexOf("\n#check",literal.proofStart)).trim().split(/\s+/);
 add("literal.exact.application",JSON.stringify(literalProof)===JSON.stringify(["exact",name,...args]),"Only exact public theorem application with all22 inputs in order.");
 const publicProof=input.source.slice(d.proofStart,input.source.indexOf("\n#check",d.proofStart));
 add("public.parent.call.once",(publicProof.match(/same_selected_base_one_fifteen_next_ports/g)||[]).length===1,"One unchanged parent call.");
 add("public.parent.call.arguments",publicProof.includes("P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0\n    hcU hcT hcR hcQ hcB hcC hsmall atExit"),"All22 parent arguments exact.");
 add("public.finite.supplier.once",(publicProof.match(/same_small_pair_low010_finite_high_exit/g)||[]).length===1,"One accepted231 finite supplier call.");
 add("public.finite.supplier.arguments",publicProof.includes("P U W L j 3 hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR frame"),"All18 accepted supplier arguments, SAME j and small3.");
 const supplier=decl(input.source231,"same_small_pair_low010_finite_high_exit"),sb=U.binders(supplier.header),byName=Object.fromEntries(bs.map(x=>[x.name,x]));
 add("supplier.arity",sb.length===18,"Exact18-input generic supplier.");
 sb.filter(x=>byName[x.name]).forEach(x=>add("supplier.shared."+x.name,eq(x.type,byName[x.name].type),"Whole corresponding original type."));
 add("supplier.frame",supplier.result==="SmallPairFirstHighExit P U W L i small","Exact retained finite result predicate.");
 for(const c of input.helperCopies)add("helper.exact."+c.name,body(input.source,c.name)===c.body&&body(input.source231,c.name)===c.body,"Exact accepted231 helper copy; zero new credit.");
 const patterns={
  "same.n.index":"let n := (((((finish+1)+1)+1)+1)+1)",
  "same.j.index":"let j := n+1",
  "same.return.unpack":"obtain ⟨returnFinish,after,returnRoom,states,edges,atHigh,qLink⟩ := finite",
  "same.return.return":"⟨after,returnRoom,states,edges,atHigh,qLink⟩",
  "initial.frame.small3":"have frame : SmallPairNineFrame P U W L j 3 :=",
  "initial.frame.matched3":"⟨jRoom,Or.inr rfl,⟨3,Or.inl rfl,matchedThree⟩,",
  "all.zero.endpoint":"bit_not_one_zero (Q returnFinish)",
  "all.zero.interior":"(edges s startBound (le_ne_lt s returnFinish endBound last)).2",
  "strict.actual.bases":"matchedThree.1 sixHere.1",
  "final.current.clause":"three_ne_two (oneForces one).1",
  "same.final.match":"Matched P W returnFinish 6",
  "same.final.port":"SixFourteenHighPort P U W L (returnFinish+1)",
  "source.current.row":"T n=13 ∧ R n=7 ∧",
  "high.port.room":"k+1<W ∧",
  "high.port.low":"carry U k=0 ∧ carry T k=1 ∧ carry R k=0 ∧",
  "high.port.reflected":"carry U (L-k)=1 ∧ carry T (L-k)=1 ∧ carry R (L-k)=0 ∧",
  "high.port.exact.rows":"(U k+a)/10=1 ∧ (T k+b)/10=1 ∧ (R k+c)/10=0 ∧",
  "high.port.matched8":"(Matched P W k 8 ∧ U k=14)",
  "high.port.matched9":"(Matched P W k 9 ∧ U k=15)",
  "high.port.upper16":"(UpperMismatch P W k ∧ U k=16)",
  "same.finite.frames":"(∀ s,j≤s → s≤returnFinish → SmallPairNineFrame P U W L s 3)",
  "same.finite.edges":"(∀ s,j≤s → s<returnFinish → SmallPairNineEdge P W s 3 ∧ Q s=0)",
  "same.finite.high":"SmallPairHighExit P U W L returnFinish 3",
  "same.finite.qlink":"Q returnFinish=\n              (R (returnFinish+1)+carry R (L-((returnFinish+1)+1)))/10",
  "refine.alias.rhigh":"change carry R (L-j)=(R j+c)/10 at rHigh"
 };
 Object.entries(patterns).forEach(([id,text])=>add(id,input.source.includes(text),"Exact current source structure."));
 add("public.no.omega",!/\bomega\b/.test(publicProof),"Current public composition has no broad-context arithmetic tactic.");
 add("no.new.induction",!/\binduction\b|\bstrongRecOn\b/.test(input.source),"Existing finite proof reused; no new finite induction.");
 add("no.extra.headten",!input.source.includes("HeadTenTransientReflectedCarries"),"No new HeadTen provider or premise.");
 add("imports.exact",JSON.stringify(input.source.match(/^import .+$/gm))===JSON.stringify(["import OneEightLow111BaseOneFifteenNextPortsCore","import OneEightLow111SmallFourFiniteExit"]),"Only current parent plus existing accepted finite supplier.");
 add("strict.settings",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 8000000"].every(x=>input.source.includes(x)),"Original strict source settings.");
 add("no.proof.placeholder",!/\bsorry\b|\badmit\b|\bnative_decide\b|\baxiom\b|\bby_contra\b/.test(input.source),"No placeholder, new axiom, native proof tactic, or unsupported by_contra.");
 add("source.queries",(input.source.match(/^#(?:check|print axioms) /gm)||[]).length===2,"One source check plus one axioms query.");
 add("audit.queries",(input.audit.match(/^#(?:check|print axioms) /gm)||[]).length===2,"One full literal check plus one axioms query.");
 const used=new Set();bs.forEach(x=>U.expand(x.type,defs,used));U.expand(result,defs,used);
 add("literal.fully.expanded",[...used].every(x=>!new RegExp("\\b"+x+"\\b").test(literal.header+"\n"+literal.result)),"Every reached project Prop definition expanded.");
 add("current.local.scope",input.localRows.visited===152&&input.localRows.rows.length===20,"One new bounded necessary-row DATA scan retained, never represented as histories.");
 add("current.local.u.support",JSON.stringify([...new Set(input.localRows.rows.map(x=>x.u))])===JSON.stringify([9,14,15,16]),"All current local compatible next U values.");
 add("current.prefreeze.inverse",input.prefreezeDelta.whole_forward&&input.prefreezeDelta.whole_inverse&&input.prefreezeDelta.public_types_changed===false,"Exact preserved private prefreeze edits.");
 return{schema:"source270-author-current-comparisons-v1",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,all_pass:rows.every(x=>x.pass),rows,public_inputs:22,literal_inputs:22,existing_supplier_inputs:18,expanded_definitions:[...used].sort(),native_execution:0,old_suite_execution:0,source_only:true};
}
