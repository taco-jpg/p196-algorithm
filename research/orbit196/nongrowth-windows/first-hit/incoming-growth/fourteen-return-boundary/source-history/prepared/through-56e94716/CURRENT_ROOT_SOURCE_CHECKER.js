function reviewFourteenBoundary(d,H){
 const checks=[],check=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g," ").trim();
 const x=JSON.parse(d.types),z=JSON.parse(d.zero),f=JSON.parse(d.fourteen),nom=JSON.parse(d.nominal),api=JSON.parse(d.api),author=JSON.parse(d.author);
 const reader=new Function(x.reader.text+";return makeTypeReader();")(),nat=new Function(x.explicit_nat_binders.text+";return nat;")(),aliases=new Function(x.zero_argument_alias.text+";return aliases;")();
 const N=a=>reader.normalizer(x.definitions)(nat(aliases(a))),ns="Direct196Nongrowth.FirstHitFourteenReturnBoundary",auditNs=ns+"LiteralAudit";
 function pin(name,text,p){check(name,same(H.fingerprint(text),p));}
 pin("current source",d.source,x.source);pin("complete literal audit",d.audit,x.audit);
 for(const [name,part] of [["reader",x.reader],["explicit Nat annotations",x.explicit_nat_binders],["original conjecture alias",x.zero_argument_alias]])pin(name,part.text,part.pin);
 check("conjecture is original actual orbit",/def Decimal196Conjecture : Prop := IsLychrel 196/.test(d.foundation));
 const pinText=new Map([d.zero,d.fourteen,d.nominal,d.source].map(t=>[H.fingerprint(t).git_blob_sha1,t]));
 const newNames=["NineNineFirstHighBoundary","FourteenSelectedData","FourteenFirstHighData","FourteenProfiledBoundary","FullFourteenProfiledBoundaryCases"];
 check("all current Prop definitions listed",same(x.new_definition_names,newNames));
 check("complete template count",Object.keys(x.definitions).length===45&&Object.keys(x.definition_origins).length===45);
 for(const [name,v] of Object.entries(x.definitions)){
  const origin=x.definition_origins[name],text=pinText.get(origin.pin.git_blob_sha1);check("template origin bytes "+name,!!text&&same(H.fingerprint(text),origin.pin));
  let expected;
  if(origin.selector){
   const base=origin.pin.git_blob_sha1===H.fingerprint(d.zero).git_blob_sha1?z:f;
   check("complete inherited selector "+name,origin.selector==="definitions."+name&&!!base.definitions[name]);
   expected=base.definitions[name];
  }else if(newNames.includes(name)){
   const r=reader.defFrom(d.source,name);expected={params:r.params,ast:r.ast};
   check("current defining text "+name,ws(reader.declaration(d.source,name).header+":= "+reader.declaration(d.source,name).body)===ws(origin.raw));
  }else{
   const q={FullProfiledRun:"Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun",ProfiledRun:"Direct196Nongrowth.ProfiledFrontier.ProfiledRun",TerminalGuard:"Direct196Nongrowth.FullProfiledFrontier.TerminalGuard"}[name];
   check("original nominal identity "+name,!!q&&!!nom.structures[name]);
   expected={params:[],ast:["id",q]};
  }
  check("complete template equality "+name,same(v.params,expected.params)&&same(nat(v.ast),nat(expected.ast)));
 }
 const names=["same_profiled_fourteen_return_boundary","first_hit_full_fourteen_profiled_boundary_cases","not_conjecture_iff_full_fourteen_profiled_boundary_frontier"],arities=[9,7,0],c=reader.strip(d.source),a=reader.strip(d.audit);
 check("only intended public source exports",same([...c.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),names));
 check("only intended literal exports",same([...a.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),names.map(n=>n+"_literal")));
 check("source exact direct imports",same([...c.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["Actual196FirstHitElevenFourteenThirdCore","OneEightLow111FirstHitHeadElevenSmallPrefixCore"]));
 check("audit imports target only",same([...a.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["Actual196FirstHitFourteenReturnBoundaryCore"]));
 const reached=new Set();function reach(ast){if(!Array.isArray(ast))return;if(ast[0]==="id"&&x.definitions[ast[1]]&&!reached.has(ast[1])){reached.add(ast[1]);reach(x.definitions[ast[1]].ast);}for(const t of ast)if(Array.isArray(t))reach(t);}
 for(let i=0;i<names.length;i++){
  const name=names[i],s=reader.declaration(d.source,name),l=reader.declaration(d.audit,name+"_literal"),p=x.interfaces[i];
  check("full caller arity "+name,s.groups.length===arities[i]&&l.groups.length===arities[i]&&p.arity===arities[i]);
  check("current header provenance "+name,p.name===name&&p.literal===name+"_literal"&&ws(s.header)===ws(p.header));
  for(let j=0;j<s.groups.length;j++){check("complete binder "+name+"/"+j,s.groups[j].name===l.groups[j].name&&same(N(s.groups[j].ast),N(l.groups[j].ast)));reach(aliases(s.groups[j].ast));}
  check("complete expanded result "+name,same(N(s.resultAst),N(l.resultAst)));reach(aliases(s.resultAst));
  check("literal direct actual theorem application "+name,ws(l.body)===ws("by exact "+ns+"."+name+" "+s.groups.map(g=>g.name).join(" ")));
 }
 check("complete reached template set",reached.size===42&&same([...reached].sort(),[...x.reached].sort()));
 check("unused templates disclosed",same(Object.keys(x.definitions).filter(k=>!reached.has(k)).sort(),["NongrowthRun","ProfiledRun","TerminalGuard"].sort()));
 for(const [tag,body,namespace,literal] of [["source",c,ns,false],["literal",a,auditNs,true]]){
  const expected=names.flatMap(n=>["#check "+namespace+"."+n+(literal?"_literal":""),"#print axioms "+namespace+"."+n+(literal?"_literal":"")]);
  check("ordered six outputs "+tag,same(body.split("\n").map(s=>s.trim()).filter(s=>s.startsWith("#")),expected));
  check("fixed compiler options "+tag,same([...body.matchAll(/^set_option[^\n]+/gm)].map(m=>ws(m[0])),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 8000000"]));
  check("no proof bypass "+tag,!/\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b|#eval|#reduce|set_option\s+(?:debug|compiler|trustLevel)/.test(body));
 }
 pin("original Foundation API source",d.foundation,api.foundation);
 for(const h of api.headers)check("original API header "+h.name,ws(reader.declaration(d.foundation,h.name).header)===ws(h.header));
 check("five actual APIs consumed",api.headers.length===5&&api.headers.every(h=>c.includes(h.name)));
 const selected=reader.declaration(d.source,names[0]).body,global=reader.declaration(d.source,names[1]).body,equiv=reader.declaration(d.source,names[2]).body,physical=reader.declaration(d.source,"physical_nine_nine_first_high").body;
 check("same original FullProfiledRun to spatial parent",selected.includes("t L W d e g incoming grow profile"));
 check("same actual run to temporal parent",selected.includes("t L 3 W d e g profile.profiled.run incoming grow"));
 check("same r/count witness selected once",selected.includes("have chosen := temporal.2 rfl head")&&selected.includes("obtain ⟨r,count,time,entry,heads,edges,width,atMostOne,first,\n      oneResult,nineResult,thirdResult⟩ := chosen")&&selected.includes("⟨r,count,time,entry,heads,edges,width,atMostOne,first,\n    oneResult,nineResult,thirdResult,?_⟩"));
 check("boundary uses same first-high indices",selected.includes("(forIndices b c firstB firstC).2 before bCases")&&selected.includes("headBoundary b c firstB firstC before bCases"));
 check("actual Q1/Q2 from same temporal guards",selected.includes("(oneResult one).2.1")&&selected.includes("(thirdResult one fourteen).2"));
 check("b2 exclusion consumes Q2 nine",physical.includes("boundary.2.2.1 equal")&&physical.includes("rw [third] at thirdCases"));
 check("high carries use original symmetry recurrence",physical.includes("folded_carry_transition Q W 1")&&physical.includes("folded_carry_transition Q W 2")&&physical.includes("(alignment 1 (by omega)).symm.trans lowTwo"));
 check("three growing emissions used",physical.includes("folded_emission_overflow Q W 1")&&physical.includes("folded_emission_overflow Q W 2")&&physical.includes("folded_emission_overflow Q W 3"));
 check("b3 high contradiction preserves survivors",physical.includes("simpa only [equal] using bCases")&&physical.includes("rcases alternatives with ten | eleven | twelve <;> omega")&&physical.includes("⟨fourBefore,bOne,bTwo,highOne,highTwo,highThree,bThree⟩"));
 check("full actual column map transports same B",selected.includes("(fullMap 1 roomOneL).symm.trans bOne")&&selected.includes("(fullMap 2 roomTwoL).symm.trans bTwo")&&selected.includes("rw [←fullMap 3 roomL]"));
 check("global complete parent retained",global.includes("⟨first_hit_full_head_eleven_small_prefix_cases")&&global.includes("same_profiled_fourteen_return_boundary t L W d e g incoming grow profile"));
 check("original first-hit equivalence retained",equiv.includes("exists_first_hit_canonical_of_not_conjecture notConjecture")&&equiv.includes("exact conjecture (t+1) palindrome"));
 check("source parent interfaces stable",reader.declaration(d.headEleven,names[0].replace("fourteen_return_boundary","head_eleven_small_prefix")).groups.length===9&&reader.declaration(d.fourteenSource,"same_selected_fourteen_return_third_nine").groups.length===10);
 check("author counts not credited as peer",author.author==="/root/audit_existing"&&author.current_comparisons.total===72);
 return {schema:"p196-root-genuine-fourteen-boundary-source-evidence-v1",status:"PASS_CURRENT_EXACT_SOURCE_AND_COMPLETE_LITERAL_INTERFACES",checks,current_comparisons:checks.length,source:H.fingerprint(d.source),full_literal_audit:H.fingerprint(d.audit),interfaces:names.map((name,i)=>({name,arity:arities[i]})),source_query_count:6,full_query_count:6,reached_templates:42,old_suites_repeated:0,native_execution:0,provider_execution:0};
}