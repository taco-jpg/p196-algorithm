function reviewHeadElevenSmallPrefix(x,H,readerCode){
 const R=new Function(readerCode+";return{makeTypeReader,incomingSyntax,normalizeDefinitionalNot};")(),T=R.makeTypeReader(),ti=JSON.parse(x.types),pt=JSON.parse(x.parent_types),api=JSON.parse(x.apis),delta=JSON.parse(x.delta),peer=JSON.parse(x.parent_math_peer),nominal=JSON.parse(x.nominal),checks=[],C=(name,p)=>{checks.push({name,pass:!!p});if(!p)throw Error(name);},fp=s=>H.fingerprint(s),eq=(a,b)=>H.canon(a)===H.canon(b),clean=s=>T.strip(s).replace(/\s+/g," ").trim();
 C("whole corrected source exact delta",eq(fp(x.source),delta.successor));
 C("original whole source bound to retained type inputs",eq(fp(x.original),delta.baseline)&&eq(fp(x.original),ti.source));
 C("complete literal unchanged",eq(fp(x.audit),delta.full_literal_unchanged)&&eq(fp(x.audit),ti.audit));
 C("one exact local seed repair with full inverse",delta.edits.length===1&&x.original.split(delta.edits[0].before).length===2&&x.original.replace(delta.edits[0].before,delta.edits[0].after)===x.source&&x.source.split(delta.edits[0].after).length===2&&x.source.replace(delta.edits[0].after,delta.edits[0].before)===x.original);
 C("exact original Foundation proof source",eq(fp(x.foundation),delta.copy_origin.source)&&x.foundation.includes(delta.copy_origin.original_exact_text));
 const seed=T.declaration(x.source,"seed_canonical"),oldseed=T.declaration(x.foundation,"canonical196");
 C("local private seed proof copied with zero mathematical credit",seed.header.replace("seed_canonical","canonical196")===oldseed.header&&seed.body===oldseed.body&&delta.copy_origin.copy_credit===0);
 C("unavailable imported private name fully removed",!/\bcanonical196\b/.test(T.strip(x.source))&&(T.declaration(x.source,"canonical_seed_head").body.match(/\bseed_canonical\b/g)||[]).length===3);
 C("whole original parent type authority",eq(fp(x.parent_types),ti.parent_type_origin)&&eq(fp(x.parent_source),pt.source)&&eq(fp(x.parent_source),peer.source)&&peer.current_evidence.comparisons===112);
 C("whole nominal structure origin",eq(fp(x.nominal),ti.nominal_structures)&&eq(fp(x.nominal),pt.nominal_structures));
 const own=new Set(["HeadElevenSmallBoundary","HeadElevenProfiledSmallPrefix","FullHeadElevenSmallPrefixCases"]),defs={};
 for(const[name,d]of Object.entries(ti.definitions)){
  const a=own.has(name)?T.defFrom(R.incomingSyntax(x.source),name):pt.definitions[name];
  C(name+" exact complete reached definition",!!a&&eq(a.params,d.params)&&eq(a.ast,d.ast));
  defs[name]={params:a.params,ast:a.ast};
 }
 for(const n of["GrowingSmallPrefix","GrowingProfiledSmallPrefix","FullGrowingSmallPrefixCases"]){
  const a=T.defFrom(R.incomingSyntax(x.parent_source),n),b=pt.definitions[n];
  C(n+" complete original parent definition",eq(a.params,b.params)&&eq(a.ast,b.ast));
 }
 defs.Decimal196Conjecture={params:[],ast:["app",["id","IsLychrel"],["num","196"]]};
 const namespaceAliases=a=>!Array.isArray(a)?a:a[0]==="id"&&a[1]==="DecimalDigits.carry"?["id","carry"]:a.map(namespaceAliases);
 for(const d of Object.values(defs))d.ast=namespaceAliases(d.ast);
 const norm=a=>R.normalizeDefinitionalNot(T.normalizer(defs)(a)),tele=d=>d.groups.reduceRight((z,g)=>["bind","∀",g.name,g.ast,z],d.resultAst),interfaces=[];
 for(const it of ti.interfaces){
  const s=T.declaration(R.incomingSyntax(x.source),it.name),a=T.declaration(R.incomingSyntax(x.audit),it.name+"_literal"),sn=norm(tele(s)),an=norm(tele(a)),old=T.declaration(x.original,it.name);
  C(it.name+" complete source literal telescope",eq(sn,an));
  C(it.name+" exact public input count",s.groups.length===it.arity&&a.groups.length===it.arity);
  C(it.name+" original public proof unchanged",clean(T.declaration(x.source,it.name).header)===clean(old.header)&&clean(T.declaration(x.source,it.name).body)===clean(old.body));
  interfaces.push({name:it.name,inputs:it.arity,whole_type_sha256:fp(JSON.stringify(sn)).sha256});
 }
 const sources={"8a865176625283648a8a20dd2411ed77670eb0a2":x.foundation,"0627fd8413ed702cf77112898a4be969d1be6e7b":x.previous_source,"e087b1524fc2dc341f435a0ddb6c13c393cfa694":x.parent_source,"0551f3f099748949f28cbc45284078fb1386d64c":x.first_hit_source};
 for(const a of api.apis){const s=sources[a.source.git_blob_sha1];C(a.qualified+" exact original API header",!!s&&eq(fp(s),a.source)&&clean(T.declaration(R.incomingSyntax(s),a.name).header)===clean(R.incomingSyntax(a.header)));}
 for(const[name,d]of Object.entries(nominal.structures)){const s=x.nominal_sources[d.origin.git_blob_sha1];C(name+" complete retained nominal fields",!!s&&eq(fp(s),d.origin)&&s.includes(d.raw));}
 for(const name of["flat_head_preimages","growing_head_preimages"]){const a=T.declaration(x.source,name),b=T.declaration(x.old_head_source,name);C(name+" exact old private proof zero new credit",clean(a.header)===clean(b.header)&&clean(a.body)===clean(b.body));}
 const ss=T.strip(x.source),aa=T.strip(x.audit),names=ti.interfaces.map(i=>i.name);
 for(const[role,s]of[["source",ss],["audit",aa]]){
  C(role+" no holes custom axioms native_decide or unsafe",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(s));
  C(role+" all ten ordered outputs",eq([...s.matchAll(/^#(check|print axioms) (.+)$/gm)].map(m=>m[1]+" "+m[2]),names.flatMap(n=>["check "+n+(role==="audit"?"_literal":""),"print axioms "+n+(role==="audit"?"_literal":"")]))); 
 }
 C("exact two direct imports",eq([...ss.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["OneEightLow111FirstHitGrowingSmallPrefixCore","P196.Direct196Overflow.ZeroGapASecondActual"]));
 C("full audit opens original iterPairs namespace",aa.includes("open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization"));
 C("actual predecessor uses same canonical row and exact output width",ss.includes("previous_columns t W d positive canonical")&&ss.includes("change nextWidth q K=W at width")&&ss.includes("have previousRoom : 2<K := by omega"));
 C("width three is explicitly excluded by original symmetry",ss.includes("have symmetric := admissible.2.2.2.1 0 admissible.1")&&ss.includes("rw [index,head,third] at symmetric"));
 C("five-ten-zero split covers flat two and growing fourteen",ss.includes("⟨qTwo,flat,highOne⟩ | ⟨qFourteen,growing⟩")&&ss.includes("exact growing_five_ten_zero"));
 C("eleven-zero-small predecessor is actual five-ten-zero",ss.includes("exact actual_five_ten_zero_impossible (t-1) K e previous previousRoom qFive qTen qZero"));
 C("b2 and Q1-zero arms both remain",ss.includes("(Q 1=0 ∨ Q 1=9)")&&ss.includes("(b=2 →")&&ss.includes("(Q 1=0 →")&&ss.includes("(Q 2=10 ∨ Q 2=11)"));
 C("same full profiled row and complete earlier frontier retained",ss.includes("GrowingProfiledSmallPrefix t L W d e g ∧")&&ss.includes("FullGrowingSmallPrefixCases t L d ∧")&&ss.includes("profile : FullProfiledRun t L 3 d e"));
 C("all-time impossibility supplies boundary without new caller premise",ss.includes("exact actual_eleven_zero_small_impossible (t-3) W g incoming room head second small"));
 C("conjecture frontier retains original first hit and all other alternatives",ss.includes("110≤t ∧ Canonical (orbit 196 t) d L")&&ss.includes("first_hit_full_growing_small_prefix_cases t L d ht canonical first palindrome")&&ss.includes("exact conjecture (t+1) palindrome"));
 return{schema:"p196-root-head-eleven-small-prefix-source-review-v1",status:"PASS_GENUINE_CURRENT_SOURCE_FULL_LITERAL_NATIVE_PENDING",checks,current_comparisons:checks.length,source:fp(x.source),full_literal_audit:fp(x.audit),interfaces,reached_templates:Object.keys(defs).length-1,nominal_structure_count:Object.keys(nominal.structures).length,source_change:"EXACT_LOCAL_PRIVATE_SEED_COPY_ONLY",old_author_scalar_suites_repeated:false,native_execution:0,provider_execution:0};
}