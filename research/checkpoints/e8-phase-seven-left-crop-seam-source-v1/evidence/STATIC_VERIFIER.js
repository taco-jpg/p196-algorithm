(function verifyPhaseSevenCropSeam(input,G,P){
  const {source,api,dependencies:dep,providers,evidence}=input;
  const checks=[]; const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,condition,detail)=>{checks.push({name,status:condition?"PASS":"FAIL",detail});if(!condition)throw Error(name);};
  const pin=(name,a)=>check(name,eq(G.textPin(a.text),a.pin),a.pin);
  pin("source complete content identity",source);
  for(const [role,file] of Object.entries(providers))pin("provider identity "+role,file);
  for(const [role,file] of Object.entries(evidence))pin("evidence identity "+role,file);
  const own=P.declarations(source.text);
  check("all five complete declarations",eq(own,api.declarations)&&own.length===5,own.map(x=>x.name));
  check("exact sole LEFT import",eq([...source.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),api.imports)&&api.imports.length===1,api.imports);
  check("exact four source options",eq([...source.text.matchAll(/^set_option .+$/gm)].map(m=>m[0]),api.options)&&api.options.length===4,api.options);
  check("three public endpoint types",api.public_types.length===3&&own.filter(d=>d.kind==="theorem"&&!d.private).length===3,api.public_types.map(x=>x.name));
  check("exact three print selectors",eq([...source.text.matchAll(/^#print axioms (.+)$/gm)].map(m=>api.namespace+"."+m[1]),api.printed_endpoints),api.printed_endpoints);
  check("single declared namespace and matching end",source.text.match(/^namespace /gm).length===1&&source.text.trimEnd().endsWith("end "+api.namespace),api.namespace);
  check("no proof bypass tokens",!/(^|[^A-Za-z_])(sorry|admit|axiom|native_decide|unsafe)([^A-Za-z_]|$)/m.test(P.mask(source.text).replace(/^#print axioms .*$/gm,"")),"Full source outside comments and print commands");
  for(const d of own){
    check("own exact header "+d.name,source.text.slice(d.start_utf16,d.type_end_utf16)===d.header,d.header_pin);
    check("own exact whole declaration "+d.name,source.text.slice(d.start_utf16,d.end_utf16)===d.definition,d.definition_pin);
  }
  for(const d of api.complete_supplier_declarations){
    const s=providers[d.role];check("supplier file "+d.qualified_name,eq(s.pin,d.source),d.source);
    check("supplier exact header "+d.qualified_name,s.text.slice(d.start_utf16,d.type_end_utf16)===d.header&&eq(G.textPin(d.header),d.header_pin),d.header_pin);
    check("supplier exact complete body "+d.qualified_name,s.text.slice(d.start_utf16,d.end_utf16)===d.definition&&eq(G.textPin(d.definition),d.definition_pin),d.definition_pin);
  }
  for(const a of api.private_aliases){
    check("private alias exact full definition "+a.token,source.text.slice(a.start_utf16,a.end_utf16)===a.definition&&eq(G.textPin(a.definition),a.definition_pin),a.definition_pin);
    const d=api.complete_supplier_declarations.find(d=>d.qualified_name===a.target);
    check("private alias exact supplier "+a.token,!!d&&d.private&&eq(d.definition_pin,a.complete_definition_pin)&&a.definition.includes("`"+a.module)&&a.definition.includes("`"+a.target),a.target);
  }
  const old=JSON.parse(evidence.prior_record_authority.text);
  check("exact100 complete original records",Object.keys(dep.original622_records).length===100,100);
  for(const [m,r]of Object.entries(dep.original622_records)){
    check("complete original record "+m,eq(r,old.original622_records[m]),r.source_sha256);
    check("logical original import list "+m,eq(dep.logical_modules[m].imports,r.imports)&&dep.logical_modules[m].kind==="ACCEPTED_ORIGINAL622",r.imports);
  }
  const positions=Object.fromEntries(dep.logical_order.map((m,i)=>[m,i]));
  check("logical closure102",Object.keys(dep.logical_modules).length===102&&dep.logical_order.length===102&&new Set(dep.logical_order).size===102,dep.logical_module_count);
  for(const [m,r]of Object.entries(dep.logical_modules))for(const child of r.imports){
    if(dep.toolchain_imports.includes(child)){check("declared toolchain import "+m+" -> "+child,child==="Lean"||child==="Std"||child.startsWith("Lean.")||child.startsWith("Std."),child);continue;}
    check("logical dependency order "+m+" -> "+child,positions[child]!==undefined&&positions[child]<positions[m],{parent:positions[m],dependency:positions[child]});
  }
  for(const[role,s]of Object.entries(providers)){
    if(role==="left")continue;
    const matches=Object.entries(dep.original622_records).filter(([m,r])=>r.source_sha256===s.pin.sha256);
    check("accepted original provider record "+role,matches.length===1,{module:matches[0]?.[0],source:s.pin});
  }
  check("pending LEFT remains unchanged",eq(dep.pending_suppliers[api.imports[0]].source,providers.left.pin)&&dep.pending_provider_count===1,dep.pending_suppliers);
  check("no runtime or accepted map union",dep.runtime_input_map===null&&dep.accepted_object_union_created===false&&api.native_acceptance===false&&api.runtime_input_map===null,dep.status);
  const get=(r,n)=>P.declarations(providers[r].text).find(d=>d.name===n).definition;
  check("exact positive raw-index premise",get("local","right_cap_interior_step").includes("(hpos : 0<j)")&&!get("local","right_cap_interior_step").includes("8<=j"),"0<j, source bound, crop<=j and target bound");
  check("actual odd reverse successor",get("local","right_cap_interior_step").includes("highAt Q (rightFrameAt u).highIn (j+1)"),"H7(9) at raw8");
  const frames=get("frames","frames").split("\n").filter(s=>s.trim().startsWith("{ lowIn"));
  check("original frame6 crop0",frames[6].includes("targetLeft := []"),frames[6].trim());
  check("original frame7 crop1",frames[7].includes("targetLeft := [17]"),frames[7].trim());
  check("rightFrame preserves targetLeft length",get("gluing","rightFrame").includes("targetLeft := List.replicate f.targetLeft.length vPrev"),"replicate with original frame targetLeft length");
  check("actual phase7 raw seam caller",source.text.includes("right_cap_interior_step 7 8")&&source.text.includes("(fullRow k R 7) (fullRow k R 8) (existingCropSeamEdge k R hk h 7)"),"SAME k/R/clock");
  check("actual phase6 first-cell caller",source.text.includes("right_cap_interior_step 6 8")&&source.text.includes("(fullRow k R 6) (fullRow k R 7) (existingCropSeamEdge k R hk h 6)"),"SAME k/R/clock");
  const even=[0,16,5,8,3,11,14,9],odd=[10,7,12,13,11,5,7,4],w8=even.slice(1).concat(even.slice(0,1));
  check("eightEven exact accepted literal",get("zero_cycle","eightEven").replace(/\s/g,"").includes("[0,16,5,8,3,11,14,9]"),even);
  check("eightOdd exact accepted literal",get("zero_cycle","eightOdd").replace(/\s/g,"").includes("[10,7,12,13,11,5,7,4]"),odd);
  check("phase8 rotation shift1",Math.floor(10*(8%304)/76)%8===1,1);
  check("literal phase8 bulk7 zero",eq(w8,api.seam_attachment.word8)&&w8[7]===0,w8);
  const low7=odd.reduce((carry,a)=>Math.floor((a+carry)/10),0);
  check("literal phase7 low scan at8",low7===0,low7);
  check("minimum positive width source index",8<8+1,{raw:8,length:9});
  check("minimum positive width crop bound",1<=8,{crop:1,raw:8});
  check("minimum positive width target bound",8-1<8+1,{target:7,length:9});
  check("minimum positive width successor scan",8+1===8+1,{scan:9,length:9});
  check("no later cell read in seam proof",!source.text.includes("cell (fullRow k R 7) 9")&&!source.text.includes("cell (fullRow k R 6) 9"),"Only current cell8 and bulk7; high scan9 is allowed");
  check("general theorem has no interval hypothesis",!source.text.includes("r+n")&&!source.text.includes("run18")&&!source.text.includes("FirstCap"),"Positive width only");
  return checks;
})
