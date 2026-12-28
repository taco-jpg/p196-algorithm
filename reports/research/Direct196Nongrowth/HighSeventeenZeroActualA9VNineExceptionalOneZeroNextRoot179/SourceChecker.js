function checkActualOneZeroNextSource(I,U){
 const C=[],ok=(n,p)=>{C.push({name:n,pass:!!p});if(!p)throw Error(n);},id=b=>U.rawIdentity(U.utf8Encode(b,16777216)),same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),P=I.pool,get=r=>P[I.refs[r]].body;
 for(const[g,w]of Object.entries(P))ok("whole "+g,same(id(w.body),w.record)&&w.record.computed_git_blob===g);
 for(const[r,g]of Object.entries(I.refs))ok("role "+r,!!P[g]);
 const D=Function("return ("+get("declaration_parser")+")")(),T=Function("return ("+I.literal_transport_source+");")(),terms=Function("return ("+I.argument_tokenizer_source+")")();
 const s=get("source"),a=get("audit"),ds=get("donor_source"),da=get("donor_audit"),n=D(s,I.endpoint),d=D(ds,I.donor_endpoint),raw=D(get("raw_source"),I.raw_endpoint),M=JSON.parse(get("map"));
 ok("selected source",I.refs.source==="f4e4e8f922727f0b3ce82eeac27e1ab31b186812");ok("selected audit",I.refs.audit==="41a579d896d0b37961fb987e407fca9c944acf90");
 ok("literal named7",n.header===d.header&&eq(n.args,["t","W","f","ht","hf","hRoom","hPrefix"]));
 const prefix="    v 11=9 → q 14=9 →\n    ",np=n.result.indexOf(prefix),dp=d.result.indexOf(prefix),mark="(s 14=1 → s 15=0 →\n    ",omark="(s 14=0 → s 15=9 →\n    ",ni=n.result.indexOf(mark),di=d.result.indexOf(omark);
 ok("original6 arrows and SAME lets",np>0&&dp>0&&n.result.slice(0,np)===d.result.slice(0,dp));
 ok("whole raw61 retained",ni>np&&di>dp&&n.result.slice(0,ni)===d.result.slice(0,di));
 ok("whole raw879d result",n.result.slice(ni+mark.length,-1)===T(raw.result)&&n.result.endsWith(")"));
 ok("full map result",M.exact_instantiated_raw63===T(raw.result)&&M.raw_result===raw.result&&M.raw_header===raw.header);
 const rawFQ=I.raw_module+"."+I.raw_endpoint,oldRawFQ=I.donor_raw_module+"."+I.donor_raw_endpoint;
 ok("only changed application in full proof",d.proof.replace(oldRawFQ,rawFQ).replaceAll("hSHZero","hSHOne").replaceAll("hSKNine","hSKZero")===n.proof);
 ok("one raw63 call",n.proof.split(rawFQ).length===2);
 const ra=terms(n.proof.slice(n.proof.indexOf(rawFQ)+rawFQ.length).trim());
 ok("full63 operands",ra.length===63&&raw.args.length===63&&eq(ra,M.raw_operands.map(x=>x.actual_operand)));
 ok("last7",eq(ra.slice(-7),["hVNine","hFollowingGuard","hGuardH","hQExceptional","hGuardI","hSHOne","hSKZero"]));
 ok("ff W10",eq(ra.slice(0,6),["ff","a","e","d","W","10"]));
 for(let i=0;i<63;i++)ok("slot "+(i+1)+" "+raw.args[i],M.raw_operands[i].position===i+1&&M.raw_operands[i].parameter===raw.args[i]);
 const fq61=I.raw61_module+"."+I.raw61_endpoint,ri=n.proof.indexOf(fq61),re=n.proof.indexOf("\n  refine ⟨hPrior, ?_⟩",ri),raw61=D(get("raw61_source"),I.raw61_endpoint),r61=terms(n.proof.slice(ri+fq61.length,re).trim());
 ok("one retained raw61 call",n.proof.split(fq61).length===2&&ri>=0&&re>ri);
 ok("full61 operands",r61.length===61&&raw61.args.length===61&&eq(r61,M.retained_raw61.operands.map(x=>x.actual_operand)));
 ok("raw61 exact header/result",M.retained_raw61.header===raw61.header&&M.retained_raw61.result===raw61.result);
 const priv=[...s.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);ok("six literal helpers",priv.length===6&&eq(priv,M.copied_private_helpers));
 for(const name of priv){const x=D(s,name),y=D(ds,name);ok("helper "+name,x.header===y.header&&x.result===y.result&&x.proof===y.proof);}
 ok("one public",(s.match(/^theorem /gm)||[]).length===1);ok("public solver0",!/\b(omega|linarith|aesop|native_decide)\b/.test(n.proof));ok("no escape",!/\b(sorry|admit|axiom|unsafe|implemented_by)\b/.test(s));
 ok("imports literal adaptation",s.slice(0,s.indexOf("\n\n/-!"))===ds.slice(0,ds.indexOf("\n\n/-!")).replace(I.donor_raw_module,I.raw_module));
 const ex=[...a.matchAll(/^example\n    /gm)].map(x=>x.index),ae=ex.map(x=>a.indexOf(" := by\n",x));ok("two full audits",ex.length===2);
 const ty=ex.map((x,i)=>a.slice(x+"example\n    ".length,ae[i]));
 ok("full original13 audit",ty[0]===n.header+" :\n    "+n.result);
 ok("full conditional audit",ty[1]===n.header+" :\n    "+n.result.slice(0,np+prefix.length)+"s 14=1 → s 15=0 →\n    "+T(raw.result));
 const full=I.module+"."+I.endpoint,original=["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","hF11"];
 ok("audit import",a.startsWith("import "+I.module+"\n"));
 ok("audit13 application",a.includes("  exact "+full+"\n    "+original.join(" ")));
 ok("audit17 conditional projection",a.includes("    "+original.join(" ")+" hVNine hQExceptional).2 hSHOne hSKZero"));
 ok("axiom requests",(s.match(/#print axioms /g)||[]).length===1&&(a.match(/#print axioms /g)||[]).length===1);
 ok("same actual time",n.proof.includes("t W f s ht hf hSameActual hSNG hVNG hNextVNG hPal"));ok("carry12 before residue12",n.proof.indexOf("have hSLow12")<n.proof.indexOf("have hNextResidue"));
 for(const[k,name]of [[13,"hFollowingGuard"],[14,"hGuardH"],[15,"hGuardI"]])ok("internal guard"+k,n.proof.includes("have "+name+" := hGuards "+k+" hGuardRoom"+k)&&n.proof.includes("backCarry s (N+1) "+(k+1)));
 for(const fragment of ["e 16=7 ∧ a 16=10","e 16=16 ∧ a 16=9","v 16=backCarry s (N+1) 17","backCarry s (N+1) 17≤1 ∧ backCarry v (N+1) 17≤1","backCarry q N 17=1","s 16=0","17<W","ff 16≤14"])ok("result "+fragment,n.result.includes(fragment));
 for(const role of ["creation_inverse","donor_inverse"]){
  const V=JSON.parse(get(role));ok(role+" shape",V.pair_count===2&&V.pairs.length===2&&V.stage_count===V.stages.length&&V.position_count===V.stages.length);
  for(const[g,w]of Object.entries(V.pool))ok(role+" body "+g,same(id(w.body),w.record)&&g===w.record.computed_git_blob);
  const cur=V.pairs.map(x=>V.pool[x.before.computed_git_blob].body);
  for(const x of V.stages){ok(role+" before "+x.ordinal,same(id(cur[x.pair]),x.before_record)&&cur[x.pair].slice(x.start_utf16,x.start_utf16+x.before_text.length)===x.before_text);cur[x.pair]=cur[x.pair].slice(0,x.start_utf16)+x.after_text+cur[x.pair].slice(x.start_utf16+x.before_text.length);ok(role+" after "+x.ordinal,same(id(cur[x.pair]),x.after_record));}
  ok(role+" selected",cur[0]===s&&cur[1]===a);
  for(const x of [...V.stages].reverse()){ok(role+" reverse after "+x.ordinal,cur[x.pair].slice(x.start_utf16,x.start_utf16+x.after_text.length)===x.after_text);cur[x.pair]=cur[x.pair].slice(0,x.start_utf16)+x.before_text+cur[x.pair].slice(x.start_utf16+x.after_text.length);ok(role+" reverse before "+x.ordinal,same(id(cur[x.pair]),x.before_record));}
  ok(role+" whole predecessor",role==="creation_inverse"?cur.every(x=>x===""):cur[0]===ds&&cur[1]===da);
 }
 ok("creation2 donor29",JSON.parse(get("creation_inverse")).stage_count===2&&JSON.parse(get("donor_inverse")).stage_count===29);
 ok("closed template peer",get("donor_peer_review").includes(I.refs.donor_source)&&get("donor_peer_review").includes(I.refs.donor_audit));
 ok("closed aa9 peer",get("aa9_peer_review").includes("aa9c4d3b8eca6f929062d2d906190ff5820c3208"));
 ok("pending raw peer",I.dependency_status.raw879d==="PENDING_AT_SOURCE_FREEZE");
 ok("native slots null",I.native_result===null&&I.object===null&&I.observed_axioms===null);ok("operations0",Object.values(I.operations).every(x=>x===0));
 return{schema:"p196-actual13-one-zero-next-author-checks-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",selected:I.selected,checks:C,check_count:C.length};
}
