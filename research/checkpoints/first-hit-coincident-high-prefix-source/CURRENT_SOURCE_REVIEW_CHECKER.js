function reviewCoincidentHigh(x,H,makeTypeReader){
 const R=makeTypeReader(),rows=[],ws=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass)=>rows.push({name,pass:!!pass}),s=x.source.raw,a=x.audit.raw,defs={...x.oldDefinitions};
 const inline=t=>Array.isArray(t)?(t[0]==="id"&&t[1]==="Decimal196Conjecture"?["app",["id","IsLychrel"],["num","196"]]:t.map(v=>Array.isArray(v)?inline(v):v)):t;
 for(const [name,old] of Object.entries(x.oldDefinitions)){
  check("inherited "+name+" parameters",eq(x.types.definitions[name].params,old.params));
  check("inherited "+name+" complete AST",eq(x.types.definitions[name].ast,old.ast));
 }
 for(const name of ["CoincidentHighPrefix","FullCoincidentHighJoin"]){
  const d=R.defFrom(s,name);defs[name]=d;
  check("new "+name+" parameters",eq(x.types.definitions[name].params,d.params));
  check("new "+name+" whole definition",eq(x.types.definitions[name].ast,d.ast));
 }
 const norm=t=>R.normalizer(defs)(inline(t)),same=(u,v)=>eq(norm(u),norm(v));
 const names=["same_coincident_first_high_prefix","original_first_hit_complete31_coincident_high_join"],ds=[];
 for(let i=0;i<names.length;i++){
  const d=R.declaration(s,names[i]),l=R.declaration(a,names[i]+"_literal");ds.push(d);
  check(names[i]+" complete source arity",d.groups.length===[10,1][i]);
  check(names[i]+" complete literal arity",l.groups.length===[10,1][i]);
  for(let j=0;j<d.groups.length;j++)check(names[i]+" input "+j+" whole type",d.groups[j].name===l.groups[j].name&&same(d.groups[j].ast,l.groups[j].ast));
  check(names[i]+" complete alpha-safe result",same(d.resultAst,l.resultAst));
  check(names[i]+" exact full application",ws(l.body)===ws("by exact P196.Research.OneEightLow111FirstHitCoincidentHighPrefix."+names[i]+" "+d.groups.map(g=>g.name).join(" ")));
 }
 const previousDirect=R.declaration(x.parentSource.raw,"same_leading_fourteen_nine_corridor");
 for(let j=0;j<10;j++)check("unchanged original direct caller input "+j,same(ds[0].groups[j].ast,previousDirect.groups[j].ast));
 const previousGlobal=R.declaration(x.parentSource.raw,"original_first_hit_complete31_fourteen_nine_join");
 let changed=0;
 function project(t){if(t[0]==="id"&&t[1]==="FullCoincidentHighJoin"){changed++;return["id","FullFourteenNineJoin"];}return t.map(v=>Array.isArray(v)?project(v):v);}
 const projected=project(ds[1].resultAst);
 check("whole original global telescope and parent result",changed===1&&same(projected,previousGlobal.resultAst));
 check("same one original global premise",same(ds[1].groups[0].ast,previousGlobal.groups[0].ast));
 for(const f of [x.source,x.audit,x.typeFile]){const p=H.fingerprint(f.raw);check("whole current body "+f.pin.git_blob_sha1,p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256&&p.git_blob_sha1===f.pin.git_blob_sha1);}
 check("source pin",x.source.pin.git_blob_sha1==="220843642ce4147f0351bdcf4761dbc2d2c80e26");
 check("full literal pin",x.audit.pin.git_blob_sha1==="b87d476afafaff1057ca05d87db6eb496e7b4408");
 check("all24 template inventory",Object.keys(x.types.definitions).length===24&&Object.keys(defs).length===24);
 check("sole parent import",eq(s.match(/^import .+$/gm),["import OneEightLow111FirstHitFourteenNineCorridorCore"]));
 check("exact audit import",eq(a.match(/^import .+$/gm),["import OneEightLow111FirstHitCoincidentHighPrefixCore"]));
 check("two public source declarations",eq([...R.strip(s).matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),names));
 check("two public full literals",eq([...R.strip(a).matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),names.map(n=>n+"_literal")));
 check("ordered four source outputs",eq(s.match(/^#.*$/gm),names.flatMap(n=>["#check "+n,"#print axioms "+n])));
 check("ordered four literal outputs",eq(a.match(/^#.*$/gm),names.flatMap(n=>["#check "+n+"_literal","#print axioms "+n+"_literal"])));
 check("all original execution options",["autoImplicit false","Elab.async false","maxRecDepth 2048","maxHeartbeats 8000000"].every(v=>s.includes("set_option "+v)&&a.includes("set_option "+v)));
 check("NormalizationBridge scope",s.includes("open DecimalDigits FoldedDecimal Lychrel196 NormalizationBridge"));
 check("no holes, custom axioms or native decision",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(R.strip(s+a)));
 check("no lint or kernel bypass",!/set_option\s+(?:linter\.\S+|debug\.skipKernelTC)\s+(?:false|true)/.test(R.strip(s+a)));
 for(const copy of x.types.utility_copies){
  const cur=R.declaration(s,copy.name),old=R.declaration(x.copySources[copy.origin.git_blob_sha1].raw,copy.name);
  check("exact zero-credit "+copy.name+" header",cur.header===old.header);
  check("exact zero-credit "+copy.name+" body",cur.body===old.body);
 }
 const predicate=R.declaration(s,"CoincidentHighPrefix").body,body=ds[0].body,global=ds[1].body;
 const facts=[
 ["output-only equal-index guard",predicate,"b=c →"],
 ["same first-index substitution",body,"intro same\n  subst c"],
 ["same C-high witness",body,"change FirstHigh C N b at firstC"],
 ["separate B-prefix zero carry",body,"carry_zero_of_low_prefix B b firstB.2.2"],
 ["separate C-prefix zero carry",body,"carry_zero_of_low_prefix C b firstC.2.2"],
 ["simultaneous high values",body,"simultaneous_high_scalar (B b)"],
 ["actual D-small common row",body,"(by rw [←cAt,←dAt]; exact smallD b firstB.1)"],
 ["positive common index from flat contradiction",body,"rw [zero,Nat.sub_zero,flatB] at bOutside"],
 ["internal extra room",body,"have room : b+1<N := by omega"],
 ["prefix support uses both original minima",body,"(by rw [←cRow]; exact firstC.2.2 k kb)"],
 ["prefix support same D-small column",body,"(by rw [←cRow,←dRow]; exact smallD k kN)"],
 ["both selected reflected carries retained",body,"let State := fun s : Nat => carry B (N-s)=1 ∧ carry C (N-s)=1"],
 ["B nine forced by exact reflection",body,"(bReflected.symm.trans state.1)"],
 ["C nine forced by exact reflection",body,"(cReflected.symm.trans state.2)"],
 ["D nine from shared actual row",body,"simpa only [cNine.1,cNine.2,Nat.reduceAdd,Nat.reduceMod] using row"],
 ["all-width distance induction",body,"induction distance with"],
 ["empty suffix allowed",predicate,"∀ s,k<s → s<b →"],
 ["same suffix witness restored",body,"have sameState : State s := index ▸ state"],
 ["whole parent selected first-hit retained",global,"have joined := attach origin A P U V W L i dP sameTime data canonical row"],
 ["both high indices remain arbitrary selected witnesses",global,"intro b c firstB firstC"],
 ["original31 data controls all physical hypotheses",global,"hcB,hcC,smallD,_hPhase,_hBoundary,_hFuture"],
 ["same physical B image",global,"(nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L)"],
 ["no caller guard inserted",global,"(L+1) b c hB hcB hcC smallD firstB firstC"]
 ];
 for(const [name,text,fragment] of facts)check(name,ws(text).includes(ws(fragment)));
 check("parent call once",(global.match(/original_first_hit_complete31_fourteen_nine_join/g)||[]).length===1);
 const peer=JSON.parse(x.parentPeer.raw);
 check("actual parent source binding",peer.candidate.git_blob_sha1===x.parentSource.pin.git_blob_sha1);
 check("actual parent full literal binding",(peer.full_audit||peer.full_literal_audit).git_blob_sha1===x.parentAudit.pin.git_blob_sha1);
 check("current parent genuine source status",peer.status==="PASS_SOURCE_ONLY_NATIVE_PENDING");
 return{schema:"p196-coincident-high-current-peer-comparisons-v1",comparison_count:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),rows,author_finite_tables_rerun:0,old_suite_rerun:0,native:0};
}
