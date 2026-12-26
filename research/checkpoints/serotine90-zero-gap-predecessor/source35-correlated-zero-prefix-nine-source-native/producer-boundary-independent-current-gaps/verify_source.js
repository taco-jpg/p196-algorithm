"use strict";
function verifyNext9ProducerBoundary(I){
 const U=Function(I.byte_utility.raw+"\nreturn P196RawDataBytes;")(),checks=[],cache=new Map();
 const check=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const id=s=>{if(!cache.has(s))cache.set(s,U.rawIdentity(U.utf8Encode(s)));return cache.get(s);};
 const pin=(s,p)=>{const r=id(s);return r.computed_git_blob===(p.git_blob||p.computed_git_blob)&&(p.bytes===undefined||r.bytes===p.bytes)&&(p.sha256===undefined||r.sha256===p.sha256);};
 const count=(s,x)=>s.split(x).length-1;
 function data(s){const m="_DATA = json.loads(r'''",a=s.indexOf(m),b=s.indexOf("''')",a+m.length);if(a<0||count(s,m)!==1||b<0)throw Error("literal data boundary");return JSON.parse(s.slice(a+m.length,b));}
function topDictKeys(code){
 const start=code.indexOf("{");let brace=0,paren=0,square=0,keys=[];
 for(let i=start;i<code.length;i++){
  const c=code[i];
  if(c==='"'||c==="'"){
    const quote=c,at=i;let j=i+1;
    for(;j<code.length;j++){if(code[j]==="\\"){j++;continue;}if(code[j]===quote)break;}
    let k=j+1;while(/\s/.test(code[k]||"")&&k<code.length)k++;
    if(brace===1&&paren===0&&square===0&&code[k]===":")keys.push(code.slice(at+1,j));
    i=j;continue;
  }
  if(c==="{")brace++;else if(c==="}"){brace--;if(brace===0)break;}
  else if(c==="(")paren++;else if(c===")")paren--;else if(c==="[")square++;else if(c==="]")square--;
 }return keys;
}
 const F=JSON.parse(I.fixture.raw),S=JSON.parse(I.spec.raw),T=data(I.constants.raw),P=data(F.producer_constants);
 check("bounded review schema",I.schema==="p196-next9-producer-boundary-independent-input-v1"&&I.reviewer==="/root/current_gaps");
 const fixed={fixture:"d1e1b247c4b3e57202761af788c3c1e70741ed7d",shapes:"6cbd1bfd38973c0e924b277ed0c8bba630f3de32",guard:"ab1ccca7761bca6e00290c5a6f5f831dd2e5c3dd",spec:"10464b7ab31c31e256188b1e6b043b4cbefb9d80",constants:"3bb430cdb7e663421da741247bdf694b163f7bea"};
 for(const [k,p]of Object.entries(fixed))check("exact selected "+k,pin(I[k].raw,I[k])&&id(I[k].raw).computed_git_blob===p);
 check("exact utility",id(I.byte_utility.raw).computed_git_blob===I.byte_utility.git_blob);
 check("held producer13c exact",id(F.producer_core).computed_git_blob==="13c72a90d46f987b8653aa9e043eca76b231b31b");
 check("producer constants exact",id(F.producer_constants).computed_git_blob==="c870d40938435d18cebd60da59de5ccb1a3f77a4");
 check("primitives exact",id(F.primitives).computed_git_blob==="8c6d600ce30f54608c1a2b3af48bc13d39bec432");
 check("prior handoff exact",id(F.handoff).computed_git_blob==="19498f86ae12c584545149e3699b7ba6e76d1886");
 check("constructor full source fixture",F.source===I.shapes.raw&&F.correspondence.source==="13c72a90d46f987b8653aa9e043eca76b231b31b");
 const roles=["preparation","after","acceptance"],counts=[18,49,50];
 for(let i=0;i<3;i++){
  const p=F.correspondence.pieces[i],norm=p.before.split("\n").map(x=>x.slice(p.dedent)).join("\n"),role=roles[i];
  check("literal whole original constructor "+role,count(F.producer_core,p.before)===1);
  check("literal whole derived constructor "+role,count(I.shapes.raw,p.after)===1);
  check("only source-context substitution "+role,same(p.context_substitution,['os.environ["GITHUB_SHA"]',"source_commit"])&&count(norm,p.context_substitution[0])===1&&norm.indexOf(p.context_substitution[0])===p.context_offset_utf16&&norm.replace(...p.context_substitution)===p.after);
  check("complete field order "+role,same(topDictKeys(p.before),topDictKeys(p.after))&&same(topDictKeys(p.after),S.expected_receipt_shapes[role].keys));
  check("exact field count "+role,topDictKeys(p.after).length===counts[i]);
 }
 check("only three receipt constructors",F.correspondence.pieces.length===3);
 for(const k of ["APPLICATION_MODULES","APPLICATION_BLOBS","APPLICATION_EXPLICIT_ARGUMENT_COUNTS","APPLICATION_PUBLIC_TYPES","APPLICATION_RESULT_TYPES","APPLICATION_FRESH_PRODUCT_PATHS","APPLICATION_NEW_BUILD_PRODUCT_PATHS","NATIVE2_RETAINED_KEYS"])
  check("producer export present "+k,Object.hasOwn(P,k));
 const guard=I.guard.raw;
 for(const k of new Set([...guard.matchAll(/\bt\.([A-Z][A-Z0-9_]*)/g)].map(x=>x[1])))check("guard constant alias "+k,Object.hasOwn(T,k));
 for(const k of new Set([...guard.matchAll(/\bSPEC\["([^"]+)"\]/g)].map(x=>x[1])))check("guard direct spec field "+k,Object.hasOwn(S,k));
 for(const k of new Set([...guard.matchAll(/\bp\["([^"]+)"\]/g)].map(x=>x[1])))check("guard parent field "+k,Object.hasOwn(S.parent,k));
 for(const k of new Set([...guard.matchAll(/\bmeasured\["([^"]+)"\]/g)].map(x=>x[1])))check("guard optional measured field "+k,Object.hasOwn(S.measured_parent_authority,k));
 check("unbound status remains",S.status==="INACTIVE_UNBOUND_NO_PARENT_ACCEPTANCE"&&Object.values(S.parent).every(x=>x===null));
 check("all measured authority NULL",Object.values(S.measured_parent_authority).every(x=>x===null));
 check("strict pre-intake binding status",guard.includes('SPEC["status"] == "BOUND_SUCCESSFUL_RECOVERY_PARENT"')&&guard.includes('p["conclusion"] == "success"'));
 check("all20 fixed raw roles",Object.keys(S.raw_members).length===20&&S.raw_members.ledger.member===T.LEDGER);
 check("raw identities not invented",Object.values(S.raw_members).every(x=>x.record===null));
 check("exact259 parent path order",T.EXPECTED_PARENT_PRODUCTS.length===259&&new Set(T.EXPECTED_PARENT_PRODUCTS).size===259&&same(T.EXPECTED_PARENT_PRODUCTS,S.expected_producer.all259_product_paths));
 check("exact37 parent module order",T.EXPECTED_PARENT_MODULES.length===37&&same(T.EXPECTED_PARENT_MODULES,[...P.APPLICATION_ACCEPTED_MODULES,...P.APPLICATION_MODULES])&&same(T.EXPECTED_PARENT_MODULES,S.expected_producer.all37_modules));
 check("exact15 inherited keys",Object.keys(T.HISTORICAL_ACCEPTED15_KEYS).length===15&&same(T.HISTORICAL_ACCEPTED15_KEYS,P.APPLICATION_ACCEPTED_KEYS));
 check("exact22 producer targets",same(S.expected_producer.target_modules,P.APPLICATION_MODULES)&&P.APPLICATION_MODULES.length===22);
 check("producer252 protected split",P.APPLICATION_PROTECTED_PRODUCT_PATHS.length===252&&same(P.APPLICATION_PROTECTED_PRODUCT_PATHS,[...P.APPLICATION_RETAINED_PRODUCT_PATHS,...P.APPLICATION_COMPILE_CACHE_PRODUCT_PATHS]));
 check("baseline11937 exact",same(S.expected_producer.original279_pre_first_ledger,{bytes:11937,computed_git_blob:"d1401645fbccca16fdcdcf471bc17ab906fa9c43",sha256:"e8580bc815c70f07d9a616686e68c52aa3fdf2b217c8c8b695bab443ff08ee77"}));

 const obligations=[
 ['whole binding product records','binding["files"].get(name) == pin'],
 ['259 actual bytes','and len(products) == 259 and all(isinstance(raw, bytes) for raw in products.values())'],
 ['37 actual object keys','require(len(keys) == 37'],
 ['known15 keys','all(keys.get(m) == key for m, key in t.HISTORICAL_ACCEPTED15_KEYS.items())'],
 ['complete baseline disjoint','not set(baseline) & set(producer_modules)'],
 ['exact current22 addition','ledger == {**baseline, **current_keys}'],
 ['Foundation absent','t.FOUNDATION not in baseline and t.FOUNDATION not in ledger'],
 ['new9 absent','not set(ledger) & set(t.APPLICATION_MODULES)'],
 ['all selected nonFoundation retained','if module != t.FOUNDATION'],
 ['all baseline key strings','for key in ledger.values())'],
 ['whole actual ledger identity','record(ledger_raw) == bound_role_record(binding, "ledger")'],
 ['whole original baseline identity','record(baseline_raw) == baseline_pin'],
 ['byte record exact set','set(value) == BYTE_KEYS'],
 ['fingerprint exact set','set(row) == FINGERPRINT_KEYS'],
 ['historical252 distinct','intake["installed_dependency_fingerprints"], before_products, "Producer before252"'],
 ['historical259 distinct','acceptance["all259_product_fingerprints"], products, "Producer final259"'],
 ['252 unchanged','== after["all252_product_fingerprints_after"] == before'],
 ['retained original epoch projection','{name: final[name] for name in before} == before'],
 ['final/imported equality','== full["all259_product_fingerprints_before"]'],
 ['imported after equality','== full["all259_product_fingerprints_after"] == final'],
 ['bound role bytes','require(record(raw) == expected'],
 ['module key toolchain','hashlib.sha256(t.TOOLCHAIN.encode("utf-8"))'],
 ['module key olean','digest.update(products[stem + ".olean"])'],
 ['module key trace','digest.update(products[stem + ".trace"])']
 ];
 for(const [n,s]of obligations)check("guard "+n,guard.includes(s));
 check("comparison-only constructors",I.shapes.raw.includes("comparison only")&&I.shapes.raw.includes('raise RuntimeError("Receipt comparison library only'));
 check("no token granted",guard.includes("never grants a live admission token")&&!/def (?:install|restore|grant|mint)_/.test(guard));
 check("no archive/provider/native calls in these components",!/(?:subprocess|urlopen|requests\.|zipfile\.|create_subprocess|write_bytes|write_text)/.test(guard+I.shapes.raw));
 check("source draft no inferred success",F.parent_success_observed===false&&F.python_executed===false&&F.provider_acquisitions===0&&F.ref_mutations===0);
 check("review scope limited",I.scope.includes("No archive reader, CORE or full-host verdict"));
 check("operations zero",Object.values(I.manual_findings.operations).every(x=>x===0));
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-next9-producer-boundary-independent-checks-v1",status:failed.length?"FAIL":"PASS_BOUNDED_SOURCE_ONLY",check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,constructor_fields:[18,49,50],scope:"Literal constructors and guard interfaces only; no complete host or actual parent acceptance verdict.",checks};
}

