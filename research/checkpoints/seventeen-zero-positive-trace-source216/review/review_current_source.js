function review216(files,H,lowerSource,parentReviewRaw){
 const root="source/OneEightLow111SeventeenZeroPositiveTrace";
 const source=files[root+".lean"],audit=files[root+"Audit.lean"];
 const U=new Function(files["review_tools/FULL_TYPE_UTILITIES.js"]+"\nreturn {decls,telescope,eraseScopedLiteralLets,leanTypeAST};")();
 const checks=[];const add=(name,pass,detail={})=>checks.push({name,pass:!!pass,...detail});
 const plain=s=>s.replace(/\s+/g,"").trim();
 const ds=U.decls(source),da=U.decls(audit),parent=U.decls(files["reference/OneEightLow111SeventeenImmediateZero.lean"]);
 const pick=(xs,n)=>{const d=xs.find(x=>x.name===n);if(!d)throw Error("Missing declaration "+n);return d;};
 const refs=[
 ["reference/NineMatchedAncestorPorts.lean",["Matched"]],
 ["reference/ActualAncestorPhaseClosure.lean",["LowerMismatch","UpperMismatch"]],
 ["reference/HeadTenTransientPositiveReturn.lean",["HeadTenTransient","HeadTenTransientStep","HeadTenPositiveExit","HeadTenPositiveFirstExit"]],
 ["reference/OneEightLow111SeventeenMatchedSuccessor.lean",["SeventeenZeroEntry","SeventeenZeroSuccessor"]],
 ["reference/OneEightLow111SeventeenImmediateZero.lean",["MatchedZeroSevenPorts","SeventeenImmediateZeroPorts"]],
 [root+".lean",["ZeroUpperLowCarryState","MatchedZeroPositiveTrace"]]
 ];
 const defs={},bindings=[];
 for(const [path,names] of refs)for(const name of names){
  const d=pick(U.decls(files[path]),name),t=U.telescope(d.header);
  defs[name]={args:t.args,ast:U.leanTypeAST(U.eraseScopedLiteralLets(d.body))};
  bindings.push({name,path,definition:d.block,fingerprint:H.fingerprint(d.block)});
  add("source-bound definition "+name,d.kind==="def"&&t.result==="Prop");
 }
 const lower=pick(U.decls(lowerSource),"LowerHeadTenReturn"),lt=U.telescope(lower.header);
 defs.LowerHeadTenReturn={args:lt.args,ast:U.leanTypeAST(U.eraseScopedLiteralLets(lower.body))};
 bindings.push({name:"LowerHeadTenReturn",blob:H.fingerprint(lowerSource).git_blob_sha1,definition:lower.block,fingerprint:H.fingerprint(lower.block)});
 add("source-bound lower return predicate",lt.args.join(" ")==="P U W k");
 let fresh=0;
 function expand(node,env={},stack=[]){
  if(node.atom!==undefined)return env[node.atom]??node;
  if(node.op==="∀"||node.op==="∃"){
   const inner={...env},bind=node.bind.map(n=>{const v="@review216_"+fresh++;inner[n]={atom:v};return v;});
   return {op:node.op,bind,body:expand(node.body,inner,stack)};
  }
  if(node.op==="app"){
   const head=expand(node.head,env,stack),args=node.args.map(x=>expand(x,env,stack));
   if(head.atom&&defs[head.atom]){
    const key=head.atom,d=defs[key];if(args.length!==d.args.length)throw Error("Alias arity "+key);
    if(stack.includes(key))throw Error("Recursive type alias "+key);
    return expand(d.ast,Object.fromEntries(d.args.map((n,i)=>[n,args[i]])),[...stack,key]);
   }
   if(head.op==="app")return{op:"app",head:head.head,args:[...head.args,...args]};
   return{op:"app",head,args};
  }
  if(node.arg)return{op:node.op,arg:expand(node.arg,env,stack)};
  return{op:node.op,left:expand(node.left,env,stack),right:expand(node.right,env,stack)};
 }
 function alpha(node,env={},depth=0){
  if(node.atom!==undefined)return{atom:env[node.atom]??node.atom};
  if(node.op==="∀"||node.op==="∃"){
   const inner={...env},bind=node.bind.map((n,i)=>{const v="$"+depth+"_"+i;inner[n]=v;return v;});
   return{op:node.op,bind,body:alpha(node.body,inner,depth+1)};
  }
  if(node.op==="app"){
   const head=alpha(node.head,env,depth),args=node.args.map(x=>alpha(x,env,depth));
   return head.op==="app"?{op:"app",head:head.head,args:[...head.args,...args]}:{op:"app",head,args};
  }
  if(node.arg)return{op:node.op,arg:alpha(node.arg,env,depth)};
  return{op:node.op,left:alpha(node.left,env,depth),right:alpha(node.right,env,depth)};
 }
 const ast=s=>alpha(expand(U.leanTypeAST(U.eraseScopedLiteralLets(s))));
 const equal=(a,b)=>JSON.stringify(ast(a))===JSON.stringify(ast(b));
 const results=[],publicNames=["same_matched_zero_seven_positive_trace","same_seventeen_zero_positive_trace"];
 const parentNames=["same_matched_zero_seven_successor_ports","same_seventeen_immediate_zero_ports"];
 add("only two public source endpoints",ds.filter(x=>x.kind==="theorem"&&!x.private).map(x=>x.name).join("|")===publicNames.join("|"));
 add("only two full literal endpoints",da.filter(x=>x.kind==="theorem").map(x=>x.name).join("|")===publicNames.map(x=>"literal_"+x).join("|"));
 for(let n=0;n<2;n++){
  const s=pick(ds,publicNames[n]),a=pick(da,"literal_"+publicNames[n]),p=pick(parent,parentNames[n]);
  const st=U.telescope(s.header),at=U.telescope(a.header),pt=U.telescope(p.header);
  add("source original telescope exact "+n,plain(st.telescope)===plain(pt.telescope),{arguments:st.args.length});
  add("source and literal arity "+n,st.args.length===[22,18][n]&&at.args.length===st.args.length);
  add("ordered literal binder names "+n,at.args.join("|")===st.args.join("|"));
  for(let i=0;i<st.groups.length;i++){
   const body=g=>g.slice(1,-1).slice(g.slice(1,-1).indexOf(":")+1);
   add("expanded literal input "+n+"/"+i,equal(body(st.groups[i]),body(at.groups[i])));
  }
  add("complete expanded conclusion "+n,equal(st.result,at.result));
  add("all exact literal application arguments "+n,plain(a.body)===plain("by\n  exact P196.Research.OneEightLow111SeventeenZeroPositiveTrace."+publicNames[n]+"\n"+st.args.join(" ")));
  const retained=n===0?"MatchedZeroSevenPorts P U W L j ∧ MatchedZeroPositiveTrace P U W j":"SeventeenZeroSuccessor P U W L k ∧ (Matched P W (k+1) 0 → SeventeenImmediateZeroPorts P U W L k ∧ MatchedZeroPositiveTrace P U W (k+1))";
  add("whole parent and appended trace shape "+n,equal(st.result,retained));
  results.push({name:s.name,arity:st.args.length,source_header:s.header,literal_header:a.header,expanded_ast_sha256:H.fingerprint(JSON.stringify(ast(st.result))).sha256,literal_ast_sha256:H.fingerprint(JSON.stringify(ast(at.result))).sha256});
 }
 const queries=s=>[...s.matchAll(/^#(check|print axioms)\s+(\S+)/gm)].map(m=>({kind:m[1],name:m[2]}));
 const expected=publicNames.flatMap(name=>[{kind:"check",name},{kind:"print axioms",name}]);
 add("four exact source queries",JSON.stringify(queries(source))===JSON.stringify(expected));
 add("four exact literal queries",JSON.stringify(queries(audit))===JSON.stringify(expected.map(x=>({...x,name:"literal_"+x.name}))));
 add("sole pending214 project import",source.match(/^import .+$/gm).join("\n")==="import OneEightLow111SeventeenImmediateZero");
 add("sole candidate audit import",audit.match(/^import .+$/gm).join("\n")==="import OneEightLow111SeventeenZeroPositiveTrace");
 add("no proof escape or new axiom",![source,audit].some(s=>/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s)));
 add("no linter disabling",![source,audit].some(s=>/set_option\s+linter/.test(s)));
 add("implicit inference disabled",[source,audit].every(s=>s.includes("set_option autoImplicit false")));
 add("candidate uses no new finite-existence invocation",!source.includes("same_head_ten_transient_finite_positive_exit")&&!source.includes("same_lower_head_ten_finite_matched_return"));
 add("exact original saved finite witness consumed once",source.split(":= returned").length-1===1&&source.includes("⟨finishIndex,initialBound,room,exit,states,steps⟩ := returned"));
 add("endpoint retains saved finish/base/all states/all edges",source.includes("⟨finishIndex,base,initialBound,room,basePositive,baseBound,finalMatched,\n    states,steps,trace,refined,balance,small,reset⟩"));
 add("whole previous parent retained in original18",source.includes("refine ⟨parent.1,?_⟩")&&source.includes("exact ⟨immediate,trace_from_seven_ports P U W L (k+1) matchedZero ports⟩"));
 const run=pick(ds,"supplied_zero_upper_low_run").body;
 add("row transport induction only on supplied steps",run.includes("induction n with")&&run.includes("steps (start+n)")&&!run.includes("strongRecOn"));
 const step=pick(ds,"zero_upper_low_step").body;
 add("five exact supplied edge cases inspected",step.includes("⟨lower,_nextLower,_uNine⟩")&&step.includes("⟨lower,_nextMatched,_uTen⟩")&&step.includes("⟨matched,nextMatched,uZero⟩")&&step.includes("⟨matched,nextUpper,uTen⟩")&&step.includes("⟨upper,nextUpper,uNine⟩"));
 add("two lower-source edges rejected by phase incompatibility",step.split("False.elim (zero_upper_not_lower").length-1===2);
 add("all three carry recurrences share exact target index",step.split("using row_low U (i+1)").length-1===3);
 const rr=pick(ds,"refine_supplied_positive_exit").body;
 add("endpoint balance drives quotient-zero reset",rr.includes("rw [balance] at transition")&&rr.includes("Nat.div_eq_of_lt belowTen"));
 add("parent ports local extraction is inside nested have",source.includes("have ports : MatchedZeroSevenPorts P U W L (k+1) := by\n    obtain"));
 const peer=JSON.parse(parentReviewRaw);
 add("existing genuine parent214 authority exact current source",peer.current_source.git_blob_sha1===H.fingerprint(files["reference/OneEightLow111SeventeenImmediateZero.lean"]).git_blob_sha1);
 add("existing genuine parent214 audit exact",peer.full_literal_audit.git_blob_sha1===H.fingerprint(files["reference/OneEightLow111SeventeenImmediateZeroAudit.lean"]).git_blob_sha1);
 return{checks,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,results,source_bound_definitions:bindings,queries:{source:queries(source),audit:queries(audit)},scope:"NEW_CURRENT_SOURCE_REVIEW_ONLY_NO_AUTHOR_SUITE_OR_NATIVE"};
}
