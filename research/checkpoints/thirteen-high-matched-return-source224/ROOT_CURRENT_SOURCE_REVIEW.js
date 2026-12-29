function review224(input,U,H){
 const {carrier,descriptor,readback,carrier_raw,readback_raw,accepted222source,accepted222audit,accepted222admission,accepted222peer,accepted207source,accepted207admission}=input;
 const f=carrier.files, checks=[], literalRecords=[],templates={},templateBindings=[];
 const pin=(a,b)=>["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 function check(name,pass,detail){checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(name);}
 check("complete32 carrier custody",pin(H.fingerprint(carrier_raw),descriptor.complete32_body_carrier)&&Object.keys(f).length===32);
 check("complete32 whole-readback custody",pin(H.fingerprint(readback_raw),descriptor.whole_readback)&&readback.member_count===32);
 for(const [p,s] of Object.entries(f)){const fp=H.fingerprint(s),rr=readback.member_readbacks[p];check("whole current body "+p,pin(fp,carrier.manifest[p])&&pin(fp,descriptor.manifest[p])&&rr?.whole_remote_body_equal===true&&pin(fp,rr));}
 const source=f["source/OneEightLow111ThirteenHighMatchedReturn.lean.txt"],audit=f["source/OneEightLow111ThirteenHighMatchedReturnAudit.lean.txt"];
 check("current source pin",pin(H.fingerprint(source),descriptor.source));
 check("current full audit pin",pin(H.fingerprint(audit),descriptor.audit));
 for(const [p,s] of [["reference/OneEightLow111FifteenThirteenMatchedAdvance.lean.txt",accepted222source],["reference/OneEightLow111FifteenThirteenMatchedAdvanceAudit.lean.txt",accepted222audit],["reference/ROOT_COMPONENT_ADMISSION_222.json",accepted222admission],["reference/GENUINE_SOURCE_PEER_222.json",accepted222peer],["reference/OneEightLow111FifteenNineRepeatLower.lean.txt",accepted207source],["reference/ROOT_COMPONENT_ADMISSION_207.json",accepted207admission]])check("exact accepted supplier "+p,f[p]===s);
 const sourcePaths=["source/OneEightLow111ThirteenHighMatchedReturn.lean.txt","reference/OneEightLow111FifteenThirteenMatchedAdvance.lean.txt","reference/OneEightLow111FifteenNineRepeatLower.lean.txt","reference/HeadTenTransientPositiveReturn.lean.txt","reference/NineMatchedAncestorPorts.lean.txt","reference/ActualAncestorPhaseClosure.lean.txt"];
 const ds=sourcePaths.flatMap(path=>U.decls(f[path]).map(d=>({...d,path})));
 const names=["HighMatchedLowElevenFrame","HighMatchedFirstExitRows","HighMatchedLowElevenFirstExit","HighMatchedPositiveContinuation","HighMatchedLowElevenReturn","HighMatchedSelectedPhysicalRows","HighMatchedLowElevenPhysicalReturn","FifteenThirteenMatchedAdvance","FifteenNineEntry","HeadTenTransient","HeadTenTransientStep","HeadTenPositiveExit","HeadTenPositiveFirstExit","Matched","LowerMismatch","UpperMismatch"];
 for(const name of names){const matches=ds.filter(d=>d.kind==="def"&&d.name===name);check("unique exact source definition "+name,matches.length===1);const d=matches[0],t=U.telescope(d.header);templates[name]={args:t.args,body:d.body};templateBindings.push({name,path:d.path,source:H.fingerprint(f[d.path]),declaration:H.fingerprint(d.block),args:t.args});}
 const sd=U.decls(source),ad=U.decls(audit);
 const publicTheorems=sd.filter(d=>d.kind==="theorem"&&!d.private),literals=ad.filter(d=>d.kind==="theorem"&&!d.private);
 check("exact two public theorems and two full literals",publicTheorems.length===2&&literals.length===2);
 const binderList=t=>t.groups.flatMap(g=>{const s=g.slice(1,-1),at=s.indexOf(":");return s.slice(0,at).trim().split(/\s+/).map(name=>({name,type:s.slice(at+1).trim()}));});
 for(const [idx,s] of publicTheorems.entries()){
  const a=literals.find(d=>d.name==="literal_"+s.name),st=U.telescope(s.header),at=U.telescope(a.header),arity=[13,18][idx];
  check(s.name+" complete original arity",st.args.length===arity&&at.args.length===arity&&JSON.stringify(st.args)===JSON.stringify(at.args));
  const sb=binderList(st),ab=binderList(at),bs=[];
  for(let j=0;j<sb.length;j++){const comparison=U.exactScopedTypeEqual(sb[j].type,ab[j].type,templates,U.expandAliases,U.leanTypeAST,U.canonicalTypeAST);check(s.name+" binder "+sb[j].name,sb[j].name===ab[j].name&&comparison.pass);bs.push({name:sb[j].name,...comparison});}
  const result=U.exactScopedTypeEqual(st.result,at.result,templates,U.expandAliases,U.leanTypeAST,U.canonicalTypeAST);check(s.name+" full result AST including entire same-witness trace",result.pass);
  check(s.name+" literal exact fully-applied source export",U.compact(a.body)===s.name+" "+st.args.join(" "));
  literalRecords.push({name:s.name,arity,source_header:s.header,audit_header:a.header,binders:bs,result,application:U.compact(a.body)});
 }
 const parent=ds.find(d=>d.path.includes("FifteenThirteenMatchedAdvance.lean")&&d.name==="same_fifteen_nine_next_thirteen_matched_advance");
 const adapter=publicTheorems[1],parentT=U.telescope(parent.header),adapterT=U.telescope(adapter.header);
 check("original18 caller telescope unchanged from actual222",U.compact(parentT.telescope)===U.compact(adapterT.telescope));
 check("entire accepted222 conclusion retained as first conjunct",U.compact(adapterT.result)==="FifteenThirteenMatchedAdvance P U W L i ∧ HighMatchedLowElevenPhysicalReturn P U W L (i+2)");
 check("exact source sole import222",JSON.stringify([...source.matchAll(/^import ([^\n]+)/gm)].map(m=>m[1].trim()))===JSON.stringify(["OneEightLow111FifteenThirteenMatchedAdvance"]));
 check("exact audit sole import224",JSON.stringify([...audit.matchAll(/^import ([^\n]+)/gm)].map(m=>m[1].trim()))===JSON.stringify(["OneEightLow111ThirteenHighMatchedReturn"]));
 for(const [p,s,qs] of [["source",source,publicTheorems.map(d=>d.name)],["audit",audit,literals.map(d=>d.name)]]){const actual=[...s.matchAll(/^#(?:check|print axioms) .+$/gm)].map(m=>m[0]);const expected=qs.flatMap(n=>["#check "+n,"#print axioms "+n]);check(p+" exactly four ordered outputs",JSON.stringify(actual)===JSON.stringify(expected));check(p+" no untrusted declarations or bypasses",!/\b(?:sorry|admit|axiom|unsafe|implemented_by|native_decide)\b/.test(s));check(p+" complete delimiter balance",U.balanced(s));}
 return {checks,literalRecords,templates,templateBindings,passed:checks.length};
}
