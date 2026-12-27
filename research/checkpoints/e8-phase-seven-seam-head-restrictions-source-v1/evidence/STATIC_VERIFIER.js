(function verifyPhaseSevenSeamHeadRestrictions(input,G,P){
  const {source,api,dependencies:dep,providers,evidence}=input;
  const checks=[]; const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,condition,detail)=>{checks.push({name,status:condition?"PASS":"FAIL",detail});if(!condition)throw Error(name);};
  const pin=(name,a)=>check(name,eq(G.textPin(a.text),a.pin),a.pin);
  pin("source complete content identity",source);
  for(const [role,file] of Object.entries(providers))pin("provider identity "+role,file);
  for(const [role,file] of Object.entries(evidence))pin("evidence identity "+role,file);
  const own=P.declarations(source.text);
  check("all seven complete declarations",eq(own,api.declarations)&&own.length===7,own.map(x=>x.name));
  check("exact sole crop-seam import",eq([...source.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),api.imports)&&api.imports.length===1,api.imports);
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
  check("logical closure103",Object.keys(dep.logical_modules).length===103&&dep.logical_order.length===103&&new Set(dep.logical_order).size===103,dep.logical_module_count);
  for(const [m,r]of Object.entries(dep.logical_modules))for(const child of r.imports){
    if(dep.toolchain_imports.includes(child)){check("declared toolchain import "+m+" -> "+child,child==="Lean"||child==="Std"||child.startsWith("Lean.")||child.startsWith("Std."),child);continue;}
    check("logical dependency order "+m+" -> "+child,positions[child]!==undefined&&positions[child]<positions[m],{parent:positions[m],dependency:positions[child]});
  }
  for(const[role,s]of Object.entries(providers)){
    if(role==="left"||role==="seam")continue;
    const matches=Object.entries(dep.original622_records).filter(([m,r])=>r.source_sha256===s.pin.sha256);
    check("accepted original provider record "+role,matches.length===1,{module:matches[0]?.[0],source:s.pin});
  }
  check("both pending suppliers remain exact",dep.pending_provider_count===2&&Object.values(dep.pending_suppliers).some(p=>eq(p.source,providers.left.pin))&&Object.values(dep.pending_suppliers).some(p=>eq(p.source,providers.seam.pin)),dep.pending_suppliers);
  check("no runtime or accepted map union",dep.runtime_input_map===null&&dep.accepted_object_union_created===false&&api.native_acceptance===false&&api.runtime_input_map===null,dep.status);
  const get=(r,n)=>P.declarations(providers[r].text).find(d=>d.name===n).definition;
  check("unchanged general seam endpoint consumed",source.text.includes("returning_phase_six_zero_first_cap")&&source.text.includes("returning_phase_two_seven_first_cap_zero_profile"),providers.seam.pin);
  check("actual early second-cell edge",source.text.includes("right_cap_interior_step u 9")&&source.text.includes("(fullRow k R u) (fullRow k R (u+1))"),"Same clock, row and cell9");
  check("only phases3 through6 uncropped",source.text.includes("u=3 ∨ u=4 ∨ u=5 ∨ u=6")&&source.text.includes("(rightFrameAt u).targetLeft.length=0"),"Exact literal crop0 cases");
  check("actual phase7 cropped edge",source.text.includes("right_cap_interior_step 7 j")&&source.text.includes("(rightFrameAt 7).targetLeft.length=1"),"Same odd7 source and target; raw j maps to j-1");
  check("same source low recurrence",get("local","low_succ").includes("(hj : j<Q.length)")&&source.text.includes("existingSeamHeadLowSucc (fullRow k R u)"),"Current index remains strictly below row length");
  check("same source reverse recurrence",get("local","high_succ").includes("(hj : j<Q.length)")&&source.text.includes("existingSeamHeadHighSucc (fullRow k R u)"),"Actual reverse scan at j and j+1");
  check("width2 valid current9",9<8+2,{width:2,current:9,length:10});
  check("width2 allowed terminal successor10",9+1===8+2,{width:2,scan:10,length:10});
  check("width4 valid current11",11<8+4,{width:4,current:11,length:12});
  check("width4 allowed terminal successor12",11+1===8+4,{width:4,scan:12,length:12});
  const early=own.find(d=>d.name==="returning_phase_six_second_cap_lower_bound"),head=own.find(d=>d.name==="returning_phase_eight_first_cap_lower_bound"),odd=own.find(d=>d.name==="returning_phase_eight_first_cap_odd_of_nine_entry");
  check("early lower bound retains width2",early.header.includes("(hw : 2≤(R 0).length)")&&early.header.includes("3≤cell (fullRow k R 6) 9"),early.header_pin);
  check("phase8 lower bound retains width2",head.header.includes("(hw : 2≤(R 0).length)")&&head.header.includes("3≤cell (fullRow k R 8) 8"),head.header_pin);
  check("odd head retains exact nine-entry premises",odd.header.includes("(hw : 4≤(R 0).length)")&&odd.header.includes("(hnine : cell (fullRow k R 7) 11=9)")&&odd.header.includes("(hlow : lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11=0)")&&odd.header.includes("(hnext : cell (fullRow k R 8) 10=18)"),odd.header_pin);
  check("no interval or residue premise",!source.text.includes("r+n")&&!source.text.includes("hanchor")&&!source.text.includes("hrun")&&!source.text.includes("d≤8"),"Standalone conditional actual-row theorem");
  check("no omitted next-cell read at width2",!early.definition.includes("cell (fullRow k R 3) 10")&&!early.definition.includes("A 3 10")&&!early.definition.includes("A 4 10")&&!early.definition.includes("A 5 10"),"Only scan index10, not source cell10");
  check("no omitted next-cell read at width4",!odd.definition.includes("A 7 12")&&!odd.definition.includes("cell (fullRow k R 7) 12"),"Only H7(12) scan");
  return checks;
})
