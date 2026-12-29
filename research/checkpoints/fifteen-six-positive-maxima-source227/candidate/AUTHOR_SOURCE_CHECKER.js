function verifyPositiveSixCurrent(files,syntax,expansion,H) {
 const U=new Function(syntax+"\nreturn {decls,telescope,eraseScopedLiteralLets,leanTypeAST};")(),checks=[];
 const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const canon=x=>JSON.stringify(x===null||typeof x!=="object"?x:Array.isArray(x)?x.map(y=>JSON.parse(canon(y))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(canon(x[k]))])));
 const eq=(a,b)=>canon(a)===canon(b),ast=s=>U.leanTypeAST(U.eraseScopedLiteralLets(s)),decl=(s,n)=>{const d=U.decls(s).find(x=>x.name===n);if(!d)throw Error("Missing "+n);return d;};
 const core=files["draft/OneEightLow111FifteenSixPositiveMaxima.lean"],audit=files["draft/OneEightLow111FifteenSixPositiveMaximaAudit.lean"],wrapper=files["draft/OneEightLow111Q4FifteenSixPositiveFilter.lean"],wa=files["draft/OneEightLow111Q4FifteenSixPositiveFilterAudit.lean"];
 const old=files["reference/OneEightLow111FifteenSixReduction.lean"],oa=files["reference/OneEightLow111FifteenSixReductionAudit.lean"],oldw=files["reference/OneEightLow111Q4FifteenSixFutureFilter.lean"],owa=files["reference/OneEightLow111Q4FifteenSixFutureFilterAudit.lean"];
 const cn="same_matched_six_fifteen_current_six_excludes_positive_maxima",wn="same_low111_one_q_four_fifteen_six_positive_filter",on="same_matched_six_fifteen_current_six_reduction",own="same_low111_one_q_four_fifteen_six_future_filter";
 const c=decl(core,cn),a=decl(audit,"literal_"+cn),w=decl(wrapper,wn),l=decl(wa,"literal_"+wn),o=decl(old,on),ol=decl(oa,"literal_"+on),ow=decl(oldw,own),owl=decl(owa,"literal_"+own);
 const ct=U.telescope(c.header),at=U.telescope(a.header),wt=U.telescope(w.header),lt=U.telescope(l.header),ot=U.telescope(o.header),olt=U.telescope(ol.header),owt=U.telescope(ow.header),owlt=U.telescope(owl.header);
 for(const [label,current,base,count]of[["core",ct,ot,18],["core literal",at,olt,18],["wrapper",wt,owt,26],["wrapper literal",lt,owlt,26]]){
  ck(label+" exact original arity",current.args.length===count&&eq(current.args,base.args));
  ck(label+" complete telescope byte-exact",current.telescope===base.telescope);
  current.groups.forEach((g,i)=>ck(label+" original binder group "+i,eq(g,base.groups[i])));
 }
 ck("core entire221 parent conclusion retained",ast(ct.result).op==="∧"&&eq(ast(ct.result).left,ast(ot.result)));
 ck("core literal entire accepted221 expansion retained",ast(at.result).op==="∧"&&eq(ast(at.result).left,ast(olt.result)));
 ck("core appended exclusions match literal exactly",eq(ast(ct.result).right,ast(at.result).right));
 ck("wrapper entire26 parent conclusion retained",ast(wt.result).op==="∧"&&eq(ast(wt.result).left,ast(owt.result)));
 ck("wrapper full literal entire previous result retained",ast(lt.result).op==="∧"&&eq(ast(lt.result).left,ast(owlt.result)));
 const nd=ast(decl(wrapper,"Q4FifteenSixPositiveFirstReturn").body),od=ast(decl(oldw,"Q4FifteenSixFutureFirstReturn").body);
 ck("same selected finish/base existential binders",nd.op==="∃"&&eq(nd.bind,od.bind)&&eq(nd.bind,["finish","base"]));
 ck("same complete selected parent body retained",nd.body.op==="∧"&&eq(nd.body.left,od.body));
 ck("same original base9/U15/currentQ6 guards",nd.body.right.op==="→"&&eq(nd.body.right.left,ast("base=9"))&&nd.body.right.right.op==="→"&&eq(nd.body.right.right.left,ast("U (finish+2)=15"))&&eq(nd.body.right.right.right.left,ast("nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=6")));
 ck("new selected literal old whole body retained",wa.includes(expansion.oldInner)&&wa.includes(expansion.appendix));
 ck("new selected literal exactly reconstructed",lt.result===expansion.result&&wa.includes(expansion.newSelected));
 for(const [name,body]of Object.entries(expansion.raw)){
   const src=name==="FifteenSixPositiveFutureFilter"?wrapper:name==="FifteenSixFutureFilter"?oldw:files["reference/SixElevenFutureSupport.lean"];
   ck("literal definition bound "+name,decl(src,name).body.trim()===body);
   ck("literal definition expanded "+name,typeof expansion.expanded[name]==="string"&&!/\b(?:FifteenSixPositiveFutureFilter|FifteenSixFutureFilter|SixElevenFutureSuccessorPorts)\b/.test(expansion.expanded[name]));
 }
 ck("positive filter preserves all current future ports",ast(decl(wrapper,"FifteenSixPositiveFutureFilter").body).op==="∧"&&eq(ast(decl(wrapper,"FifteenSixPositiveFutureFilter").body).left,ast("FifteenSixFutureFilter U L i")));
 ck("current narrowed U7 support exactly3/4/5/8",wrapper.includes("(U j=7 → Q j=3 ∨ Q j=4 ∨ Q j=5 ∨ Q j=8)"));
 ck("current narrowed U8 support exactly12/13/14",wrapper.includes("(U j=8 → Q j=12 ∨ Q j=13 ∨ Q j=14)"));
 const imports=s=>s.split("\n").filter(x=>/^import /.test(x)).map(x=>x.slice(7));
 ck("sole core accepted221 import",eq(imports(core),["OneEightLow111FifteenSixReduction"]));
 ck("wrapper exact previous plus new core imports",eq(imports(wrapper),["OneEightLow111Q4FifteenSixFutureFilter","OneEightLow111FifteenSixPositiveMaxima"]));
 ck("audit exact module imports",eq(imports(audit),["OneEightLow111FifteenSixPositiveMaxima"])&&eq(imports(wa),["OneEightLow111Q4FifteenSixPositiveFilter"]));
 const commands=s=>s.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
 for(const [label,s,name]of[["core",core,cn],["core literal",audit,"literal_"+cn],["wrapper",wrapper,wn],["wrapper literal",wa,"literal_"+wn]]){
   ck(label+" exact two query commands",eq(commands(s),["#check "+name,"#print axioms "+name]));
   ck(label+" no new axiom or escape",!/\b(?:sorry|admit|native_decide|unsafe)\b|\naxiom\s/.test(s));
   ck(label+" fixed options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&!/linter|warningAsError false/.test(s));
 }
 for(const name of ["row_bit","row_high","row_low","row_ng"])ck("exact accepted221 private copy "+name,decl(core,name).block===decl(old,name).block);
 const foundation=files["reference/LychrelDigitSums.lean"],binding=JSON.parse(files["reference/Foundation_SOURCE_BINDING.json"]);
 ck("exact defining Foundation whole source binding",H.fingerprint(foundation).git_blob_sha1==="8a865176625283648a8a20dd2411ed77670eb0a2"&&binding.git_blob_sha1===H.fingerprint(foundation).git_blob_sha1);
 ck("head argument uses actual Foundation equation",foundation.includes("nextColumns q L 0 + 10 * carry q 1 = q 0 + 1")&&core.includes("next_column_overflow_outer P W hP.1 hGrowP")&&core.includes("have actual := hPU 0 (by omega)")&&core.includes("have uOne : U 0=1 := by omega"));
 ck("width derived internally from actual U carry1",core.includes("have room : j+1<W := by")&&core.includes("have index : L-(j+1)=1 := by omega")&&core.includes("exact headLow"));
 ck("same ancestor transfer explicit11 arguments",core.includes("same_matched_ancestor_phase_step P U W j nextBase\n      hP room hGrowP hPU (by omega) matched"));
 ck("all three next-phase alternatives retain actual bound",core.includes("change U k=nextBase+bNext at emission")&&core.includes("change U k+1=nextBase at emission")&&core.includes("change U k=nextBase+10 at emission"));
 ck("current rows use explicit actual local aliases",core.includes("change a=(U k+nextA)/10 at step")&&core.includes("change b=(T k+nextB)/10 at step")&&core.includes("change c=(R k+nextC)/10 at step"));
 ck("no reflected bit fixed before maximum hypothesis",c.body.indexOf("intro maximum")<c.body.indexOf("⟨aOne,bOne,cOne")&&c.header.includes("(entry : FifteenLow011SixEntry P U W L i)")&&!c.header.includes("j+1<W"));
 ck("core parent called once",c.body.split("same_matched_six_fifteen_current_six_reduction").length-1===1);
 ck("wrapper parent called once with all26 actual arguments",w.body.split(own).length-1===1&&w.body.includes("P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC\n    hsmall hFuture hExit hOne hHigh"));
 ck("wrapper consumes same selected witness once",w.body.includes("obtain ⟨finish,base,data⟩ := previous.2 qFour")&&w.body.includes("refine ⟨finish,base,data,?_⟩")&&w.body.includes("have retained := data.1"));
 ck("wrapper derives original18 entry without new premise",w.body.includes("have baseSix : nextBase=6 := by omega")&&w.body.includes("have inlet : FifteenLow011SixEntry P U W L m")&&w.body.includes("P U W L m hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet qSix"));
 ck("all original base0 branches inherited unchanged",eq(nd.body.left,od.body)&&!w.body.includes("TripleNineFirstExit"));
 const cleanup=JSON.parse(files["history/PREFREEZE_LOCAL_PORT_CLEANUP.json"]);let s=files["history/INITIAL_CORE_UNUSED_PORT.lean"];
 for(const op of cleanup.operations){ck("prefreeze cleanup exact preimage "+op.label,s.slice(op.offset_before,op.offset_before+op.before.length)===op.before);s=s.slice(0,op.offset_before)+op.after+s.slice(op.offset_before+op.before.length);}
 ck("prefreeze cleanup full forward",s===core);
 for(const op of [...cleanup.operations].reverse())s=s.slice(0,op.offset_before)+op.before+s.slice(op.offset_before+op.after.length);
 ck("prefreeze cleanup full inverse",s===files["history/INITIAL_CORE_UNUSED_PORT.lean"]);
 ck("prefreeze cleanup public header unchanged",decl(files["history/INITIAL_CORE_UNUSED_PORT.lean"],cn).header===c.header);
 const peer=JSON.parse(files["reference/parent226/INDEPENDENT_SOURCE_REVIEW.json"]);
 ck("genuine226 parent authority exact whole body",H.fingerprint(files["reference/parent226/INDEPENDENT_SOURCE_REVIEW.json"]).git_blob_sha1==="7f76357b9be5ae932b059065a20f5b8b8aed4b3d");
 ck("actual221 admission exact whole body",H.fingerprint(files["reference/accepted221/ROOT_COMPONENT_ADMISSION.json"]).git_blob_sha1==="11ba739b66d273f31272d9dc966af0ba9bb15923");
 return {schema:"p196-positive-maxima-current-author-data-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,public_types:{core:c.header,core_literal:a.header,wrapper:w.header,wrapper_literal:l.header},author_only:true,native_executions:0,old_suite_executions:0,independent_review:false};
}
return verifyPositiveSixCurrent;
