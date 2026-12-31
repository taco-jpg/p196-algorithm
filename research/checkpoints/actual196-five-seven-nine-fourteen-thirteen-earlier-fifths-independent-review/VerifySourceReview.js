function reviewEarlierFifths(input,H) {
  const checks=[];const ck=(name,pass)=>checks.push({name,pass:Boolean(pass)});
  const {source,audit,api,parentSource,closure,acceptedManifest,parentResult}=input;
  ck("source authored identity",JSON.stringify(H(source))===JSON.stringify(api.source));
  ck("audit authored identity",JSON.stringify(H(audit))===JSON.stringify(api.audit));
  ck("source adc01fe3",H(source).git_blob==="adc01fe3fbe7420beef654c93cbb02b9c04ff793");
  ck("audit 2be166e1",H(audit).git_blob==="2be166e1996ee72b3d115d43ff91b8066380e2cb");
  const declarations=[...source.matchAll(/^theorem\s+(\w+)([\s\S]*?) := by/gm)];
  ck("five public declarations",declarations.length===5);ck("five API endpoints",api.public_endpoints.length===5);let count=0;
  for(const x of api.public_endpoints){const f=declarations.find(m=>m[1]===x.name);count+=x.arguments.length;
    ck(x.name+" full type",f?.[2]===x.raw_type);
    ck(x.name+" full header",x.full_header==="theorem "+x.name+x.raw_type);
    ck(x.name+" type identity",JSON.stringify(H(x.raw_type))===JSON.stringify(x.raw_type_identity));
    ck(x.name+" imported full type",audit.includes("example"+x.raw_type+" := by"));
    ck(x.name+" all caller arguments",audit.includes("exact "+x.qualified_name+" "+x.arguments.join(" ")));
    ck(x.name+" source axiom query",source.includes("#print axioms "+x.name));
    ck(x.name+" imported axiom query",audit.includes("#print axioms "+x.qualified_name));
  }
  ck("33 arguments",count===33);ck("eight definitions",api.definitions.length===8);
  for(const d of api.definitions){ck(d.name+" literal body",source.includes(d.body));ck(d.name+" body identity",JSON.stringify(H(d.body))===JSON.stringify(d.identity));ck(d.name+" imported resolution",audit.includes("#check "+d.qualified_name));}
  ck("one original parent import",source.startsWith("import "+api.retained_parent.module+"\n")&&[...source.matchAll(/^import /gm)].length===1);
  ck("exact parent source",H(parentSource).git_blob===api.retained_parent.source.git_blob);
  ck("parent native accepted",parentResult.accepted&&parentResult.status==="COMPILE_REPLAY_FULL_AUDIT_PASS");
  ck("parent native source",parentResult.source.git_blob===api.retained_parent.source.git_blob);
  ck("parent native audit",parentResult.audit.git_blob===api.retained_parent.audit.git_blob);
  ck("parent all3 native stages",parentResult.stages.length===3&&parentResult.stages.every(x=>x.status==="PASS"&&x.returncode===0&&x.only_permitted_axioms&&x.providers_unchanged));
  ck("parent SAME object",parentResult.stages.filter(x=>x.kind!=="compile").every(x=>JSON.stringify(x.object_before)===JSON.stringify(parentResult.object)&&JSON.stringify(x.object_after)===JSON.stringify(parentResult.object)));
  const oldBody=api.retained_parent.full_api.predicate.full_definition.split(": Prop :=")[1],newBody=api.definitions.find(x=>x.name==="PropagatedFifthHistory").body.split(": Prop :=")[1];
  ck("complete original history prefix",newBody.startsWith(oldBody+" ∧"));
  ck("exact SAME witness appended",newBody===oldBody+" ∧\n        EarlierFifthWitness (t-1) K p z r n e");
  const known=new Map(acceptedManifest.providers.map(x=>[x.module,x]));
  ck("114 accepted providers",known.size===114&&closure.accepted_count===114&&closure.accepted_providers.length===114);
  ck("one author-time pending parent",closure.pending_count===1&&closure.pending_providers.length===1);
  ck("no holes cycles conflicts",["holes","cycles","conflicts"].every(k=>Array.isArray(closure[k])&&closure[k].length===0));
  for(const x of closure.accepted_providers){const y=known.get(x.module);for(const k of ["source","object","imports"])ck(x.module+" exact "+k,y&&JSON.stringify(x[k])===JSON.stringify(y[k]));}
  const q=closure.pending_providers[0];ck("pending parent name",q.module===parentResult.module);ck("pending parent source",q.source.git_blob===parentResult.source.git_blob);ck("pending parent audit",q.audit.git_blob===parentResult.audit.git_blob);
  for(const re of [/\bsorry\b/,/\badmit\b/,/\bnative_decide\b/,/^\s*axiom\s/m,/\bunsafe\b/,/set_option\s+debug\.skipKernelTC/])ck("no disallowed "+re,!re.test(source));
  for(const s of ["have olderCopy := older","have ePortCopy := ePorts","have fPortCopy := fPorts","refine ⟨history,?_⟩","(eMap 4 fourthL).trans fifth","(fMap 4 fourthK).trans eFifth","wideK,wideJ,selected","(refine_supplied_fifth_propagation t L d history.2).2"])ck("SAME history "+s,source.includes(s));
  const arithmetic=[];for(let p=0;p<2;p++)for(let z=0;z<2;z++)for(let r=0;r<2;r++)for(let n=0;n<2;n++){const A=p===0?1-r:r,B=(1-p)*r,F=10*A+(n===0?2+z:7),S=10*B+5*A+1+2*n,sub=(x,y)=>Math.max(0,x-y),ok=10*A+Math.floor(sub(6+9*n,1-z)/2)===F&&sub(6+9*n,1-z)%2===(n===0?1-z:z)&&10*B+Math.floor(sub(F,z)/2)===S&&sub(F,z)%2===n*(1-z)&&1<=F&&F<=17&&F!==9;arithmetic.push({p,z,r,n,A,B,first:F,second:S,pass:ok});ck("bit arithmetic "+[p,z,r,n].join(""),ok);}
  ck("selector contradiction low fifth",source.includes("change 9 ≤ 1+2*n at bound"));
  ck("accepted inverse reuse",source.includes("obtain ⟨value,upper5,lower5⟩ := nongrowing_inverse_unique"));
  ck("actual original own-width inputs",api.public_endpoints.at(-1).arguments.join(",")==="t,L,d,hL,can,word");
  return {schema:"p196-root95-earlier-fifths-independent-source-review-v1",status:"SOURCE_REVIEW_PASS_NATIVE_PENDING",source:H(source),audit:H(audit),checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,arithmetic_crosscheck:arithmetic,scope:"Source/API/dependency review only; candidate is not native accepted. Parent now accepted by run52912086341. Every supplied e/K, f/J, clock, pointwise map, width equality and growing history is retained. Actual entry adds no terminal carry or selected-bit premise. Eight full bodies were read in source/API; audit resolves them with #check, not expansion equalities. All five full public theorem types are imported and applied with all33 arguments."};
}
