function verifyFourIncomingTenThirteen(input) {
  const U = Function(input.byte_utility.body + ";return P196RawDataBytes;")();
  const checks = [];
  function ck(name, pass) { if (!pass) throw Error("FAILED: " + name); checks.push({name,status:"PASS"}); }
  const id = raw => U.rawIdentity(U.utf8Encode(raw));
  const pin = row => ({bytes:row.bytes,computed_git_blob:row.computed_git_blob??row.git_blob,sha256:row.sha256});
  const eq = (a,b) => {
    if(a===b)return true;
    if(!a||!b||typeof a!=="object"||typeof b!=="object")return false;
    const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();
    return ak.length===bk.length&&ak.every((k,i)=>k===bk[i]&&eq(a[k],b[k]));
  };
  function authenticated(label, record) { ck(label+" exact bytes",eq(id(record.body),pin(record))); }
  function clean(raw){
    let out="",depth=0,i=0;
    while(i<raw.length){
      if(raw.slice(i,i+2)==="/-"){depth++;i+=2;}
      else if(depth&&raw.slice(i,i+2)==="-/"){depth--;i+=2;}
      else if(depth)i++;
      else if(raw.slice(i,i+2)==="--"){while(i<raw.length&&raw[i]!=="\n")i++;}
      else out+=raw[i++];
    }
    ck("balanced comments "+id(raw).computed_git_blob,depth===0);return out;
  }
  function parseHeader(header){
    let i=header.indexOf("\n"),args=[];
    while(i<header.length){
      while(/\s/.test(header[i]??""))i++;
      if(header[i]===":")return {arguments:args,result:header.slice(i+1).trim()};
      if(header[i]!=="(")throw Error("Unexpected header token");
      let j=i+1,depth=1;
      for(;j<header.length&&depth;j++){if(header[j]==="(")depth++;else if(header[j]===")")depth--;}
      if(depth)throw Error("Unclosed binder");
      const body=header.slice(i+1,j-1),colon=body.indexOf(":");
      if(colon<0)throw Error("Untyped binder");
      for(const name of body.slice(0,colon).trim().split(/\s+/))
        args.push({name,type:body.slice(colon+1).trim()});
      i=j;
    }
    throw Error("No result delimiter");
  }
  const f=Object.fromEntries(input.files.map(row=>[row.kind,row]));
  for(const row of input.files)authenticated(row.kind,row);
  for(const row of input.dependencies)authenticated(row.module,row);
  authenticated("whole N6 donor",input.n6_donor);
  authenticated("whole historical N2",input.n2_historical);
  authenticated("whole owner82 plan",input.owner82_plan);
  for (const row of input.supplier_audits) authenticated("literal supplier audit "+row.module,row);
  const source=f.source.body,audit=f.audit.body,api=JSON.parse(f.api.body),
    types=JSON.parse(f.types.body),closure=JSON.parse(f.closure.body),inverse=input.inverse;
  const mod="P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenThirteenLowFourthImpossible",
    name="four_incoming_ten_thirteen_low_fourth_impossible";
  ck("selected complete source",id(source).computed_git_blob==="6d25960d5dbb6ad6a9c9f6daa54f65a44ccb5029");
  ck("selected complete full29 audit",id(audit).computed_git_blob==="d97ceaeb8acc3699a616d629ba23e822c2d46308");
  const header=api.endpoints[0].full_header,parsed=parseHeader(header),names=parsed.arguments.map(x=>x.name);
  const expected=["w","v","u","q","t","W","V","U","Q","T","b","hw","hv","hu","hq","hWV","hVU","hUQ","hQT","hwv","hvu","huq","hqt","hT","hb","h0","h1","h2","h3"];
  ck("all29 explicit callers",eq(names,expected)&&parsed.arguments.length===29);
  ck("complete False result",parsed.result==="False"&&api.endpoints[0].result==="False");
  ck("full source header occurs once",source.split(header+" := by").length===2);
  const aHeader=header.replace("theorem "+name,"example");
  ck("full audit header occurs once",audit.split(aHeader+" := by").length===2);
  ck("all29 audit application arguments",audit.includes("exact "+name+"\n    "+expected.slice(0,11).join(" ")+"\n    "+expected.slice(11,23).join(" ")+"\n    "+expected.slice(23).join(" ")));
  ck("complete types equal API",eq(parsed.arguments,types.arguments)&&eq(parsed.arguments,api.endpoints[0].arguments)&&types.full_public_header===header&&types.full_audit_header===aHeader);
  ck("single public endpoint",api.endpoints.length===1&&types.new_endpoints===1&&types.new_modules===1);
  ck("four admissible incoming rows",parsed.arguments.filter(x=>x.type.startsWith("Admissible ")).map(x=>x.name).join(" ")==="hw hv hu hq");
  for(const [a,b,c] of [["hWV","nextWidth w W = V","hwv"],["hVU","nextWidth v V = U","hvu"],["hUQ","nextWidth u U = Q","huq"],["hQT","nextWidth q Q = T","hqt"]]){
    ck(a+" exact clock",parsed.arguments.find(x=>x.name===a)?.type===b);
    ck(c+" complete physical join",parsed.arguments.find(x=>x.name===c)?.type.startsWith("∀ i, i < ")===true);
  }
  ck("only target room premise",parsed.arguments.find(x=>x.name==="hT")?.type==="7 ≤ T"&&parsed.arguments.filter(x=>/^7 ≤ |^6 ≤ |^4 ≤ |^3 ≤ /.test(x.type)).length===1);
  ck("single actual bit premise",parsed.arguments.find(x=>x.name==="hb")?.type==="b ≤ 1");
  ck("fourth bound16 remains literal",parsed.arguments.find(x=>x.name==="h3")?.type==="t 3 ≤ 16");
  ck("no supplied growth or age",!parsed.arguments.some(x=>/\bcarry\b|\borbit196\b|\bCanonical\b/.test(x.type)));
  const code=clean(source),auditCode=clean(audit);
  ck("one public theorem",((code.match(/^theorem /gm))??[]).length===1);
  ck("two private helpers",((code.match(/^private theorem /gm))??[]).length===2);
  ck("no forbidden proof escape",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|run_tac)\b|#eval|#run/.test(code+"\n"+auditCode));
  for(const opt of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])
    ck(opt,source.includes(opt)&&audit.includes(opt));
  ck("source namespace exact",source.includes("namespace "+mod+"\n")&&source.endsWith("end "+mod+"\n"));
  ck("full audit import exact",audit.startsWith("import "+mod+"\n"));
  const imports=[...source.matchAll(/^import ([^\n]+)/gm)].map(m=>m[1]);
  const expectedImports=[
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveSixGrowingThirdBound",
    "P196.Actual196NongrowthAdjacency.ZeroGapOneSixHighThirdFourthBound"
  ];
  ck("exact three public suppliers",eq(imports,expectedImports));
  for(const s of api.imported_public_suppliers){
    const dep=input.dependencies.find(x=>x.module===s.module)??input.n2_historical;
    ck(s.name+" full imported type",dep.body.includes(s.header+" := by"));
    ck(s.name+" is called once",code.split(s.name).length===2);
  }
  for(const row of input.supplier_audits){
    const s=api.imported_public_suppliers.find(x=>x.module===row.module);
    ck(s.name+" unchanged full supplier audit",row.body.includes(s.header.replace("theorem "+s.name,"example")+" :="));
  }
  const copy=input.copy_provenance;
  const first=input.dependencies.find(x=>x.module.endsWith("ZeroGapTenThirteenIncomingProfiles")).body;
  ck("folded helper whole donor span",first.slice(copy.folded.start,copy.folded.end).trimEnd()+"\n"===copy.folded.raw);
  ck("folded helper literal in source",source.includes(copy.folded.raw)&&api.private_support[0].declaration===copy.folded.raw);
  const before=input.n6_donor.body.slice(copy.two_thirteen.start,copy.two_thirteen.end);
  ck("2/13 whole old proof span",before===copy.two_thirteen.before);
  const normalized=before.split("\n").map(line=>line.startsWith("  ")?line.slice(2):line).join("\n").trimEnd()+"\n";
  ck("2/13 two-space reindent only",normalized===copy.two_thirteen.after);
  ck("2/13 exact new proof block",source.includes(input.two_thirteen_header+" := by\n"+normalized));
  ck("N6 is provenance only",!imports.some(x=>x.endsWith("ZeroGapTwoThirteenSelectedFourthIncoming")));
  const body=source.slice(source.indexOf(header+" := by")+header.length);
  ck("exact12 finite-cell applications",(body.match(/\n    folded_step /g)??[]).length===12);
  ck("exact12 numerical-index normalizations",(body.match(/\n  simp only \[Nat\.reduceAdd/g)??[]).length===12);
  const labels=[
    ["q","Q",["0 0 0 10","1 0 0 13","2 0 1 (6 + 9*b)","3 1 b (t 3)"]],
    ["u","U",["0 0 0 5","1 0 1 6","2 1 0 (13 + 4*b)","3 0 0 (q 3)"]],
    ["v","V",["0 0 0 2","1 0 0 13","2 0 1 (6 + 2*b)","3 1 0 (u 3)"]]
  ];
  for(const[row,width,cells]of labels)for(const call of cells)ck(row+" physical cell "+call,body.includes("folded_step "+row+" "+width+" "+call));
  const claims=[
    "q 0 = 5 ∧ carry q 1 = 0 ∧ carry q (Q-1) = 0",
    "q 1 = 6 ∧ carry q 2 = 0 ∧ carry q (Q-2) = 1",
    "q 2 = 13 + 4*b ∧ carry q 3 = 1 ∧ carry q (Q-3) = b",
    "u 0 = 2 ∧ carry u 1 = 0 ∧ carry u (U-1) = 1",
    "u 1 = 13 ∧ carry u 2 = 1 ∧ carry u (U-2) = 0",
    "u 2 = 6 + 2*b ∧ carry u 3 = 0 ∧ carry u (U-3) = 0",
    "v 0 = 1 ∧ carry v 1 = 0 ∧ carry v (V-1) = 0",
    "v 1 = 6 ∧ carry v 2 = 0 ∧ carry v (V-2) = 1",
    "v 2 = 13 + b ∧ carry v 3 = 1 ∧ carry v (V-3) = 0"
  ];
  for(const claim of claims)ck("same-row internal profile "+claim,body.includes(claim));
  for(const bound of ["have hQ3 : q 3 ≤ 17 := by omega","have hU3 : u 3 ≤ 8 := by omega","have hV3 : v 3 ≤ 3 := by omega"])
    ck(bound,body.includes(bound));
  ck("all three nongrowth decisions",["have hQNG : carry q Q = 0","have hUNG : carry u U = 0","have hVNG : carry v V = 0"].every(x=>body.includes(x)));
  ck("all three exact equal-width consequences",["have hQTEqual : Q = T","have hUQEqual : U = Q","have hVUEqual : V = U"].every(x=>body.includes(x)));
  ck("source width6 derived before N2",body.indexOf("have hUSix : 6 ≤ U")<body.indexOf("growing_five_six_third_le_eleven"));
  ck("source width6 derived before N4",body.indexOf("have hWSix : 6 ≤ W")<body.indexOf("one_six_high_third_forces_fourth_at_least_seven"));
  ck("last supplier uses SAME w",body.includes("w W hw (by omega) hOutV0 hOutV1 hOutV2"));
  ck("final contradiction uses last full join",body.includes("have hOutV3 : nextColumns w W 3 = v 3 := hwv 3 (by omega)\n  omega"));
  ck("source does not prove N2/N4 again",!code.includes("theorem growing_five_six_third_le_eleven")&&!code.includes("theorem one_six_high_third_forces_fourth_at_least_seven"));
  ck("source declaration print",source.includes("#print axioms "+name));
  ck("audit qualified print",audit.includes("#print axioms "+mod+"."+name));
  ck("five-node six-edge project closure",closure.nodes.length===5&&closure.edges.length===6);
  ck("new source closure matches",closure.nodes.find(x=>x.module===mod)?.source.computed_git_blob===id(source).computed_git_blob);
  ck("closure's direct edges exact",eq(closure.edges.filter(x=>x.from===mod).map(x=>x.to),imports));
  ck("no imported N6 donor node",!closure.nodes.some(x=>x.module.endsWith("ZeroGapTwoThirteenSelectedFourthIncoming")));
  ck("genuine unresolved/current repair distinction",api.current_n2_repair!==null?api.current_n2_repair.status==="EXACT_REPAIR_SELECTED_NO_CURRENT_ADMISSION_TRANSFER":api.historical_n2_failure.includes("failed"));
  if(api.current_n2_repair!==null){
    const dep=input.dependencies.find(x=>x.module.endsWith("ZeroGapFiveSixGrowingThirdBound"));
    ck("selected N2 repair is exact",dep&&dep.computed_git_blob===api.current_n2_repair.source.computed_git_blob);
    ck("N2 historical failed body remains separately preserved",input.n2_historical.computed_git_blob==="589138f6bfd6b49db5005b1d2b7c91c8bf20bb21");
  }
  ck("six complete creation pairs",inverse.creations.length===6);
  for(const c of inverse.creations){
    const row=f[c.kind];
    ck(c.kind+" full forward creation",c.before===""&&c.after===row.body);
    ck(c.kind+" creation exact result",eq(id(c.after),pin(row)));
    ck(c.kind+" full forward/inverse records",eq(c.forward,{offset:0,remove:c.before,insert:c.after})&&eq(c.inverse,{offset:0,remove:c.after,insert:c.before})&&eq(c.after_identity,id(c.after))&&c.before_identity.bytes===0&&c.before_identity.computed_git_blob===id(c.before).computed_git_blob);
  }
  ck("whole audit header transform",inverse.audit_header.before===header&&inverse.audit_header.after===aHeader&&header.replace("theorem "+name,"example")===aHeader);
  ck("copy provenance retained whole",eq(inverse.copies,copy));
  ck("no proof/provider/ref operations",Object.values(input.operations).every(x=>x===0));
  return {
    schema:"p196-four-incoming-ten-thirteen-source-checks-v1",
    status:"PASS_SOURCE_ONLY_NATIVE_PENDING",
    check_count:checks.length,checks,
    scope:{modules:1,public_endpoints:1,explicit_arguments:29},
    selected_source:id(source),selected_full_audit:id(audit),
    current_n2_repair:api.current_n2_repair,
    exact_source_closure:{nodes:5,edges:6},
    source_proof_claim:"Four supplied physical incoming edges, target width>=7, head10/13/6+9*b with b<=1, fourth<=16 imply False.",
    mathematical_native_verification:false,
    new_scalar_or_orbit_enumeration:false,
    provider_native_ref_actions:0
  };
}
