function verifySixElevenFutureFilter(files,H) {
 const U=new Function(files["tools/TYPE_UTILITIES.js"]+"\nreturn {decls,telescope,balanced,compact,eraseScopedLiteralLets,leanTypeAST};")();
 const checks=[],publicTypes={},check=(label,pass,detail={})=>checks.push({label,pass:!!pass,...detail}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ast=s=>U.leanTypeAST(U.eraseScopedLiteralLets(s));
 const declaration=(s,n)=>{const d=U.decls(s).find(x=>x.name===n);if(!d)throw Error("Missing declaration "+n);return d;},type=(s,n)=>U.telescope(declaration(s,n).header),def=(s,n)=>declaration(s,n).body.trim();
 const query=s=>[...s.matchAll(/^#(check|print axioms) ([^\r\n]+)$/gm)].map(m=>[m[1],m[2]]);
 const core=files["draft/SixElevenFutureSupport.lean"],audit=files["draft/SixElevenFutureSupportAudit.lean"],wrapper=files["draft/OneEightLow111Q4FifteenSixFutureFilter.lean"],wrapperAudit=files["draft/OneEightLow111Q4FifteenSixFutureFilterAudit.lean"];
 const parent=files["reference/OneEightLow111Q4FifteenCurrentSixReturn.lean"],parentAudit=files["reference/OneEightLow111Q4FifteenCurrentSixReturnAudit.lean"],priorCore=files["history/PRE_CARRY_CORRECTION_SixElevenFutureSupport.lean"];
 const cn="same_six_eleven_future_successor_support",wn="same_low111_one_q_four_fifteen_six_future_filter",pn="same_low111_one_q_four_fifteen_current_six_return";
 const all=[["core",core,cn,14],["audit",audit,"literal_"+cn,14],["wrapper",wrapper,wn,26],["wrapper_audit",wrapperAudit,"literal_"+wn,26]],pins=JSON.parse(files["CURRENT_SOURCE_BINDINGS.json"]);
 for(const [path,pin] of Object.entries(pins)){const got=H.fingerprint(files[path]);for(const key of ["bytes","sha256","git_blob_sha1"])check("current pin "+path+" "+key,got[key]===pin[key]);}
 for(const [label,text,name,arity] of all){
  const ds=U.decls(text),d=declaration(text,name),t=type(text,name);publicTypes[label]={name,arity:t.args.length,header:d.header,result:t.result,args:t.args,groups:t.groups};
  check(label+" arity",t.args.length===arity);check(label+" complete balanced telescope/result",U.balanced(t.telescope)&&U.balanced(t.result));check(label+" single public theorem",ds.filter(x=>x.kind==="theorem"&&!x.private).length===1);
  for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 2048","set_option maxHeartbeats 8000000"])check(label+" "+option,text.includes(option));
  check(label+" no proof escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(text.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,"")));check(label+" no linter relaxation",!/\blinter\b/.test(text));
 }
 check("core Foundation-only import",same([...core.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 check("wrapper exact two imports",same([...wrapper.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["OneEightLow111Q4FifteenCurrentSixReturn","SixElevenFutureSupport"]));
 check("core audit only new core import",audit.startsWith("import SixElevenFutureSupport\n"));check("wrapper audit only new wrapper import",wrapperAudit.startsWith("import OneEightLow111Q4FifteenSixFutureFilter\n"));
 for(const [label,text,name] of [["core",core,cn],["wrapper",wrapper,wn]])check(label+" two source queries",same(query(text),[["check",name],["print axioms",name]]));
 for(const [label,text,name] of [["audit",audit,cn],["wrapper_audit",wrapperAudit,wn]])check(label+" four ordered complete queries",same(query(text),[["check",name],["print axioms",name],["check","literal_"+name],["print axioms","literal_"+name]]));

 const ct=type(core,cn),at=type(audit,"literal_"+cn),wt=type(wrapper,wn),wlt=type(wrapperAudit,"literal_"+wn),pt=type(parent,pn),plt=type(parentAudit,"literal_"+pn);
 check("core full input telescope unchanged by carry correction",ct.telescope===type(priorCore,cn).telescope);check("core literal exact source args",same(ct.args,at.args));
 for(let i=0;i<ct.groups.length;i++)check("core literal binder group "+i,ct.groups[i]===at.groups[i]);
 check("original26 source telescope whole exact",wt.telescope===pt.telescope);check("original26 literal telescope whole exact",wlt.telescope===plt.telescope);check("original26 source/literal names exact",same(wt.args,wlt.args));
 for(let i=0;i<wt.groups.length;i++)check("source original26 group "+i,wt.groups[i]===pt.groups[i]);
 for(let i=0;i<wlt.groups.length;i++)check("literal original26 group "+i,wlt.groups[i]===plt.groups[i]);
 check("generic audit exact14 direct application",U.compact(declaration(audit,"literal_"+cn).body)==="by exact "+cn+" "+ct.args.join(" "));
 check("wrapper audit exact26 direct application",U.compact(declaration(wrapperAudit,"literal_"+wn).body)==="by exact "+wn+" "+wt.args.join(" "));
 const parser={defbody:def},ce=new Function(files["tools/CORE_LITERAL_BUILDER.js"])()(core,files["tools/TYPE_UTILITIES.js"],parser);
 check("current generic full literal expansion",same(ast(at.result),ast(ce.literal(ct.result))));check("current core template exact",ce.raw.SixElevenFutureSuccessorPorts===def(core,"SixElevenFutureSuccessorPorts"));
 check("generic literal has no named new predicate",!/\bSixElevenFutureSuccessorPorts\b/.test(at.result));check("generic literal no unexpanded let",!/\blet\b/.test(at.result));
 const we=new Function(files["tools/WRAPPER_LITERAL_BUILDER.js"])()(wrapper,core,files["tools/TYPE_UTILITIES.js"],parser);
 const sourceResult=ast(wt.result),oldSourceResult=ast(pt.result),literalResult=ast(wlt.result),oldLiteralResult=ast(plt.result);
 check("source whole old conclusion is exact left conjunct",sourceResult.op==="∧"&&same(sourceResult.left,oldSourceResult));
 check("literal whole old conclusion is exact left conjunct",literalResult.op==="∧"&&same(literalResult.left,oldLiteralResult));
 const oldDef=ast(def(parent,"Q4FifteenCurrentSixFirstReturn")),newDef=ast(def(wrapper,"Q4FifteenSixFutureFirstReturn"));
 check("selected same finish/base binders",oldDef.op==="∃"&&newDef.op==="∃"&&same(oldDef.bind,newDef.bind)&&same(newDef.bind,["finish","base"]));
 check("selected whole prior inner body exact",newDef.body.op==="∧"&&same(newDef.body.left,oldDef.body));
 const guard="base=9 → U (finish+2)=15 → nextColumns (nextColumns (nextColumns U L) L) L (finish+2)=6 → FifteenSixFutureFilter U L (finish+2)";
 check("selected new guard only original base9/U15/currentQ6",same(newDef.body.right,ast(guard)));
 const oldLiteralSelected=oldLiteralResult.right.right,newLiteralSelected=literalResult.right.right;
 check("literal appended guard remains original Q4",same(oldLiteralResult.right.left,literalResult.right.left));
 check("literal selected SAME bound names",oldLiteralSelected.op==="∃"&&newLiteralSelected.op==="∃"&&same(oldLiteralSelected.bind,newLiteralSelected.bind));
 check("literal complete old selected body exact",newLiteralSelected.body.op==="∧"&&same(newLiteralSelected.body.left,oldLiteralSelected.body));
 check("literal new selected appendix full source expansion",same(newLiteralSelected.body.right,ast(we.literal(guard))));
 check("new literal appendix has no named predicates or let",!/\b(?:FifteenSixFutureFilter|SixElevenFutureSuccessorPorts|let)\b/.test(we.literal(guard)));

 const proof=declaration(wrapper,wn).body,previous="same_low111_one_q_four_fifteen_current_six_return "+wt.args.join(" ");
 check("whole parent exact26 application",U.compact(proof).includes(previous));check("one SAME witness selection",proof.split("obtain ⟨finish,base,data⟩ := previous.2 qFour").length===2);
 check("SAME existing witness and oldData returned",proof.includes("refine ⟨finish,base,data,?_⟩"));
 check("copy retained before local destructuring",proof.includes("have retained := data")&&proof.indexOf("have retained := data")<proof.indexOf("⟩ := retained"));
 check("new proof no second finite-exit supplier",!/same_(?:head_ten|lower_head_ten|zero_nine)/.test(proof));
 for(const s of ["intro nine uFifteen qSix","have reduction := sixReduction nine uFifteen qSix","change Q m=6 at qSix","change carry Q m=1 at ql","change carry B m=0 at bl","change 17≤U m at lower","have bEleven : B m=11","same_six_eleven_future_successor_support Q L m hQ hB","attach_six_future_filter P U W L m reduction future","simpa only [indexM] using filtered"])check("wrapper current proof port "+s,proof.includes(s));
 check("no incoming C-low premise in generic14",!ct.telescope.includes("carry C i")&&!ct.args.includes("cLow"));
 const futureBody=def(core,"SixElevenFutureSuccessorPorts");
 for(const s of ["q j≠1","q j≠2","q j≠6","q j≠7","q j≠10","q j≠11","q j≠15","q j≠16","B j≠7","B j≠8","B j≠12","B j≠13","C j=9 ∧ carry C ((L+1)-(j+1))=1"])check("future retained alternative "+s,futureBody.includes(s));
 const filterBody=def(wrapper,"FifteenSixFutureFilter");
 check("base1 U7 exact five remaining Q values",filterBody.includes("U j=7 → Q j=3 ∨ Q j=4 ∨ Q j=5 ∨ Q j=8 ∨ Q j=9"));
 check("base2 U8 exact four remaining Q values",filterBody.includes("U j=8 → Q j=12 ∨ Q j=13 ∨ Q j=14 ∨ Q j=17"));
 check("new filter no existential replacement",!filterBody.includes("∃"));
 const supplier=files["reference/NineSevenNineFutureExclusion.lean"];
 for(const n of ["row_bit","row_high","row_low","row_ng","row_grow"]){const a=declaration(core,n),b=declaration(supplier,n);check("accepted205 private header "+n,a.header===b.header);check("accepted205 private whole proof "+n,a.body===b.body);}
 const correction=JSON.parse(files["history/CARRY_ALTERNATIVE_CORRECTION.json"]);
 let forward=priorCore,inverse=core;
 for(const [i,op] of correction.operations.entries()){check("carry delta unique forward "+i,forward.split(op.before).length===2);forward=forward.replace(op.before,op.after);}
 for(const [i,op] of [...correction.operations].reverse().entries()){check("carry delta unique inverse "+i,inverse.split(op.after).length===2);inverse=inverse.replace(op.after,op.before);}
 check("carry delta complete forward",forward===core);check("carry delta complete inverse",inverse===priorCore);
 check("carry correction source fingerprint bound",same(H.fingerprint(core),correction.source_after)&&same(H.fingerprint(priorCore),correction.source_before));
 check("corrected scalar retains e0 actual branch",type(core,"low_one_zero_future_support").result.includes("e=1 ∨ (c=9 ∧ f=1)"));
 check("old overclaim concrete scalar witness retained",correction.finding.includes("b=9,e=0,f=1,c=9,d=9"));
 const peer=JSON.parse(files["reference/parent_peer/INDEPENDENT_SOURCE_REVIEW.json"]);
 check("parent genuine source peer reused",peer.reviewer==="/root/uniform_gluing"&&peer.author==="/root/cap_continuation"&&peer.status==="PASS_GENUINE_INDEPENDENT_SOURCE_REVIEW");
 for(const [refPath,candidatePath] of [["reference/OneEightLow111FifteenSixReduction.lean","draft/OneEightLow111FifteenSixReduction.lean"],["reference/OneEightLow111FifteenSixReductionAudit.lean","draft/OneEightLow111FifteenSixReductionAudit.lean"],["reference/OneEightLow111Q4FifteenCurrentSixReturn.lean","draft/OneEightLow111Q4FifteenCurrentSixReturn.lean"],["reference/OneEightLow111Q4FifteenCurrentSixReturnAudit.lean","draft/OneEightLow111Q4FifteenCurrentSixReturnAudit.lean"]])check("whole parent source peer binding "+refPath,same(H.fingerprint(files[refPath]),peer.candidate.approved_current_sources[candidatePath]));
 check("accepted205 exact held source",H.fingerprint(supplier).git_blob_sha1==="d7a3e762b6b0d19446800c5b7102a02f3f549fcd");
 check("accepted205 receipt preserved raw",H.fingerprint(files["reference/accepted205/ROOT_COMPONENT_ADMISSION.json"]).git_blob_sha1==="7a286369db1f246cfeda16fc4b65c5816f68fdd5");
 check("accepted221 receipt preserved raw",H.fingerprint(files["reference/accepted221/ROOT_COMPONENT_ADMISSION.json"]).git_blob_sha1==="11ba739b66d273f31272d9dc966af0ba9bb15923");
 return {schema:"p196-six-eleven-future-filter-current-author-data-v1",scope:"Fresh current structural/type/delta checks only. No Lean, old author suites, native, controller, provider or environment execution.",native:0,checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,publicTypes};
}
return verifySixElevenFutureFilter;