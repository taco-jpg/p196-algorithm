function ninthNineBindings(contract, targetPlan, index, apis, actualPrefix, contractInputIdentity, H) {
  const checks=[];
  const check=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const imports=s=>[...s.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
  const prints=(s,ns)=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1].includes(".")?m[1]:ns+"."+m[1]);
  const inputs=header=>{const start=header.indexOf("\n");const s=header.slice(start);let d=0;for(let i=0;i<s.length;i++){if("({[".includes(s[i]))d++;else if(")}]".includes(s[i]))d--;else if(s[i]===":"&&d===0)return s.slice(0,i);}throw Error("no result separator");};
  check("source-count",contract.sources.length===2,"Two current source files.");
  check("declaration-count",contract.sources.reduce((n,s)=>n+s.declarations.length,0)===4,"Four complete declarations.");
  check("export-count",targetPlan.targets.flatMap(t=>t.endpoints).length===2,"Two public endpoints.");
  check("index-target-counts",same(index.counts,targetPlan.counts),"Frozen index/target counts.");
  check("index-contract",same(index.contract,contractInputIdentity),"Exact raw fetched contract identity, without a formatting assumption or fallback.");
  for (const [i,s] of contract.sources.entries()) {
    const t=targetPlan.targets[i];
    check("source-"+i,same(H(s.body),s.source),"Whole UTF8 source identity.");
    check("imports-"+i,same(imports(s.body),s.imports)&&same(t.imports,s.imports),"Literal direct import order.");
    check("target-source-"+i,same(t.source,s.source)&&t.module===s.module,"Current target/source/module.");
    check("target-prints-"+i,same(prints(s.body,s.namespace),t.ordered_public_endpoints)&&same(t.ordered_public_endpoints,t.ordered_audit_endpoints),"Source print order and both endpoint arrays.");
    check("native-zero-"+i,t.native_status==="NEVER_STARTED"&&t.current_source_invocations===0&&t.expected_object===null,"No source admission invented.");
    check("no-forbidden-"+i,!/\bsorry\b|\badmit\b|\baxiom\b|native_decide/.test(s.body.replace(/\/\*[^]*?\*\//g,"")),"No added proof placeholder or shortcut token.");
    for(const [j,d] of s.declarations.entries()){
      check("declaration-"+i+"-"+j,s.body.includes(d.complete_declaration)&&d.complete_declaration.startsWith(d.header+" := by"),"Whole declaration and exact header inclusion.");
      check("declaration-pin-"+i+"-"+j,same(H(d.complete_declaration),d.complete_declaration_pin),"Whole declaration identity.");
      check("header-pin-"+i+"-"+j,same(H(d.header),d.header_pin),"Complete header identity.");
    }
    const pubs=s.declarations.filter(d=>!d.private);
    for(const [j,d] of pubs.entries())check("public-header-"+i+"-"+j,same(t.ordered_endpoint_headers[j].header_pin,d.header_pin)&&t.ordered_endpoint_headers[j].header===d.header,"Target literal public header.");
  }
  for(const [i,p] of contract.parents.entries()){
    check("parent-source-"+i,same(H(p.body),p.source),"Complete defining document identity.");
    check("parent-status-"+i,i===0?(p.status==="ACCEPTED_PROVIDER_REUSE"&&p.object!==null):(p.status==="SOURCE_QUALIFIED_FROZEN097_NATIVE_PENDING"&&p.object===null),"Accepted Foundation versus pending097 parents.");
  }
  check("actual-prefix-source",same(H(actualPrefix.complete_source),actualPrefix.source),"Cached complete defining source added for wordPrefix/getD reduction.");
  const documents=new Map(contract.parents.map(p=>[p.module,p.body]));documents.set(actualPrefix.module,actualPrefix.complete_source);
  for(const [i,a] of apis.entries()){
    check("api-contains-"+i,documents.get(a.provider)?.includes(a.complete_text),"Complete selected interface appears literally in its defining document.");
    check("api-pin-"+i,same(H(a.complete_text),a.complete_pin),"Exact selected interface identity.");
  }
  const parent=contract.parents[2].declarations.find(d=>d.name.endsWith(".source_nine_selected_ninth_same_maps"));
  const wrapper=contract.sources[1].declarations[0];
  check("wrapper-inputs-verbatim",inputs(parent.header)===inputs(wrapper.header),"All original selected-chain parameters and hypotheses are byte-identical before the conclusion.");
  check("pending-direct-core",contract.sources[0].imports[0]===contract.parents[1].module,"Core uses exact frozen097 continuation.");
  check("pending-direct-wrapper",contract.sources[1].imports[0]===contract.parents[2].module&&contract.sources[1].imports[1]===contract.sources[0].module,"Wrapper uses exact frozen097 coupling then this earlier current source.");
  return {checks,total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass)};
}