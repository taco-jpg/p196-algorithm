"use strict";
function retainedTerms(expr) {
 function unwrap(s){s=s.trim();for(;;){if(s[0]!=="("||s.at(-1)!==")")return s;let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(d===0&&i<s.length-1){whole=false;break;}}if(!whole)return s;s=s.slice(1,-1).trim();}}
 function splitTop(s,mark){let d=0,b=0,start=0,out=[];for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(s[i]==="[")b++;if(s[i]==="]")b--;if(d===0&&b===0&&s[i]===mark){out.push(s.slice(start,i));start=i+1;}}out.push(s.slice(start));return out;}
 function binderNames(s){let names=[],i=0;for(;;){while(/\s/.test(s[i]||"")&&i<s.length)i++;if(i>=s.length)break;if(s[i]==="("){let start=++i,d=1;for(;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(!d)break;}names.push(...s.slice(start,i).split(":")[0].trim().split(/\s+/));i++;}else{names.push(...s.slice(i).split(":")[0].trim().split(/\s+/));break;}}return names;}
 function walk(s){s=unwrap(s);if(s.startsWith("∃")){let d=0,p=-1;for(let i=1;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(s[i]===","&&d===0){p=i;break;}}if(p<0)throw Error("existential comma");return [...binderNames(s.slice(1,p)).map(name=>({kind:"witness",name})),...walk(s.slice(p+1))];}
 if(s.startsWith("∀"))return [{kind:"fact",type:s}];const parts=splitTop(s,"∧");if(parts.length>1)return [{kind:"fact",type:unwrap(parts[0])},...walk(parts.slice(1).join("∧"))];return [{kind:"fact",type:s}];}
 return walk(expr);
}
function verifyMask48(input) {
  const U = Function(input.utility.body + "\nreturn P196RawDataBytes;")();
  const identity = s => U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const checks = [];
  function check(name,ok) { checks.push({name,passed:!!ok}); if(!ok) throw Error(name); }
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const files = Object.fromEntries(input.files.map(x=>[x.key,x]));
  const api=JSON.parse(files.api.body), types=JSON.parse(files.types.body);
  const closure=JSON.parse(files.closure.body), graph=JSON.parse(files.graph_extract.body);
  const generic=files.generic_source.body, actual=files.actual_source.body;
  function headerParts(header) {
    let p=header.indexOf("\n")+1, args=[];
    while(p<header.length) {
      while(/\s/.test(header[p]??"") && p<header.length)p++;
      if(header[p]!== "(") break;
      let start=++p,depth=1;
      while(depth&&p<header.length) {if(header[p]==="(")depth++; if(header[p]===")")depth--; p++;}
      if(depth)throw Error("Unclosed binder");
      const inner=header.slice(start,p-1); let d=0,colon=-1;
      for(let j=0;j<inner.length;j++){if(inner[j]==="(")d++;if(inner[j]===")")d--;if(inner[j]===":"&&d===0){colon=j;break;}}
      if(colon<0)throw Error("Missing binder type"); args.push(...inner.slice(0,colon).trim().split(/\s+/));
    }
    if(header[p]!==":")throw Error("Missing result separator");
    return {args,caller:header.slice(header.indexOf("\n"),p),result:header.slice(p+1)};
  }
  check("utility immutable identity",same(identity(input.utility.body),input.utility.identity));
  check("scope exact two/three/fifty-two",same(api.scope,{new_modules:2,full_endpoints:3,total_explicit_arguments:52,arities:[10,24,18]}));
  check("all ten full files",input.files.length===10&&Object.keys(files).length===10);
  for(const f of input.files)check("whole file "+f.key,same(identity(f.body),f.identity));
  check("all sixty-two full project sources",input.sources.length===62&&new Set(input.sources.map(x=>x.module)).size===62);
  const sourceMap=new Map(input.sources.map(x=>[x.module,x])),edges=[];
  for(const s of input.sources) {
    const pin={bytes:s.bytes,computed_git_blob:s.computed_git_blob,sha256:s.sha256};
    check("full source identity "+s.module,same(identity(s.body),pin));
    const imports=[...s.body.matchAll(/^import\s+(P196\S*|P196Research\S*)\s*$/gm)].map(m=>m[1]);
    check("literal import list "+s.module,same(imports,s.imports.filter(x=>/^P196/.test(x))));
    for(const dep of imports){check("resolved import "+s.module+" -> "+dep,sourceMap.has(dep));edges.push({from:s.module,to:dep});}
  }
  check("complete sixty-two/ninety-five DAG",closure.project_nodes===62&&closure.project_edges===95&&edges.length===95&&same(edges,closure.edges));
  check("closure nodes omit only literal bodies",same(closure.nodes,input.sources.map(({body,...rest})=>rest)));
  const order=new Map(closure.topological_build_order.map((x,i)=>[x,i]));
  check("topological order covers every source",order.size===62&&input.sources.every(x=>order.has(x.module)));
  for(const e of edges)check("dependency precedes consumer "+e.from+" -> "+e.to,order.get(e.to)<order.get(e.from));
  check("all sixty parent sources preserved",input.parent_sources.length===60&&input.parent_sources.every(x=>same(x,sourceMap.get(x.module))));
  check("selected N2 repair is unique",input.sources.filter(x=>x.module.endsWith(".ZeroGapFiveSixGrowingThirdBound")).length===1&&input.sources.find(x=>x.module.endsWith(".ZeroGapFiveSixGrowingThirdBound")).computed_git_blob==="8cc6e7dfcddb5c8533a8f54c7543486291f64aed");
  check("selected N3 repair is unique",input.sources.filter(x=>x.module.endsWith(".ZeroGapFiveLeadingSelectedTripleIncoming")).length===1&&input.sources.find(x=>x.module.endsWith(".ZeroGapFiveLeadingSelectedTripleIncoming")).computed_git_blob==="0764ab529d7f04721c5b10f4c234f387e6c7ee31");
  check("single selected RowID820f",input.sources.filter(x=>x.module==="P196Research82.Source35OriginalRowIdentification").length===1&&sourceMap.get("P196Research82.Source35OriginalRowIdentification").computed_git_blob==="820f9161294eb2400dc804a1ec668f3666795492");
  check("new build order exact",same(closure.new_source_build_order,[api.targets[0].module,api.targets[2].module]));
  let args=0;
  for(let i=0;i<api.targets.length;i++){
    const t=api.targets[i],ty=types.types[i],s=sourceMap.get(t.module),a=input.files.find(x=>x.path===t.audit_path);
    const parts=headerParts(t.full_header),name=t.endpoint.split(".").pop();
    check("full caller arity "+name,parts.args.length===t.arity&&same(parts.args,t.arguments)); args+=parts.args.length;
    check("full literal source header "+name,s.body.includes(t.full_header+" := by"));
    check("full type metadata "+name,ty.full_header===t.full_header&&ty.arity===t.arity&&same(ty.arguments,t.arguments));
    check("full imported header transform "+name,ty.full_imported_header===t.full_header.replace("theorem "+name,"example"));
    check("full imported application "+name,a.body.includes(ty.full_imported_header+" := by")&&a.body.replace(/\s+/g," ").includes("exact @"+t.endpoint+" "+t.arguments.join(" ")));
    check("public source axiom print "+name,s.body.includes("#print axioms "+name));
    check("public imported axiom print "+name,a.body.includes("#print axioms "+t.endpoint));
    check("source and audit identity selection "+name,same(t.source,identity(s.body))&&same(t.audit,identity(a.body)));
    check("native and object unbound "+name,t.native===null&&t.object===null);
  }
  check("total explicit arguments52",args===52);
  const parent=types.actual_parent_header,actualHeader=api.targets[2].full_header;
  check("actual original18 caller literal",headerParts(parent).caller===headerParts(actualHeader).caller);
  const marker="\n    (∃ d : Nat → Nat,";
  const before=retainedTerms(parent.slice(parent.lastIndexOf(marker))),after=retainedTerms(actualHeader.slice(actualHeader.lastIndexOf(marker)));
  check("literal260 prefix preserved",before.length===260&&after.length===261&&same(after.slice(0,260),before));
  check("same35 witnesses",before.filter(x=>x.kind==="witness").length===35&&after.filter(x=>x.kind==="witness").length===35);
  check("only guarded tail bit append",after[260].kind==="fact"&&after[260].type.includes("sb = 0 → sc = 0 → sd = 0 → se+sf ≤ 1"));
  check("parent once on original18 arguments",actual.split("original88_retained_oldest_growing_first_bit_zero\n").length===2&&actual.includes("t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne"));
  check("same existing four incoming rows",actual.includes("(columnSum s4 S4) (columnSum s3 S3) (columnSum s2 S2)\n          (columnSum s1 S1) (columnSum s S) S4 S3 S2 S1 S"));
  check("all existing admissibility width and edge arguments",actual.includes("hs4Adm hs3Adm hs2Adm hs1Adm\n          hs4Width hs3Width hs2Width hs1Width\n          hs4Join hs3Join hs2Join hs1Join"));
  check("bits derived without caller restriction",actual.includes("have heOne : se = 1 := by omega")&&actual.includes("have hfOne : sf = 1 := by omega")&&actual.includes("using hSCoefficients"));
  check("no new actual canonical construction",!actual.includes("obtain ⟨s5")&&!actual.includes("canonical_predecessor")&&!actual.includes("Classical.choose"));
  check("generic width8 guard literal",api.targets[1].full_header.includes("(hT : 8 ≤ T)"));
  check("public final width7 guard literal",api.targets[0].full_header.includes("(hV : 7 ≤ V)"));
  check("M3 genuine earlier edge",generic.includes("two_incoming_two_eleven_clock")&&generic.includes("mask48_third_incoming_profile w v W V hw hv hWV hwv"));
  check("N3 existing public triple reuse",generic.includes("five_leading_selected_triples_nongrowing"));
  check("final physical bound used",generic.includes("have hBound := one_five_ten_ten_five_one_seventh_le_ten w W hw hWSeven"));
  check("exact terminal17",generic.includes("have hSeventeen : nextColumns w W 6 = 17"));
  check("two new sources have no proof placeholders",![generic,actual].some(s=>/\b(sorry|admit|native_decide|axiom)\b/.test(s)));
  check("source-only status explicit",generic.includes("SOURCE_ONLY_UNCOMPILED")&&actual.includes("SOURCE_ONLY_UNCOMPILED")&&api.native===null&&closure.native===null&&api.base_commit===null&&closure.base_commit===null);
  const inv=input.inverse;
  check("whole inverse ten creations",inv.creation_pairs.length===10);
  for(const p of inv.creation_pairs){
    const f=input.files.find(x=>x.path===p.path);
    check("creation exact "+p.path,p.before===""&&p.after===f.body&&same(identity(p.before),p.before_identity)&&same(identity(p.after),p.after_identity));
  }
  let working=inv.preparation_revision.before;
  check("preparation exact historical body",working===files.bounds_preparation.body);
  for(const [i,s] of inv.preparation_revision.stages.entries()){
    check("preparation forward before "+i,same(identity(working),s.before_identity)&&working.slice(s.position,s.position+s.before.length)===s.before);
    working=working.slice(0,s.position)+s.after+working.slice(s.position+s.before.length);
    check("preparation forward after "+i,same(identity(working),s.after_identity));
  }
  check("preparation reconstructs selected full generic",working===generic&&working===inv.preparation_revision.after);
  for(const [i,s] of [...inv.preparation_revision.stages].reverse().entries()){
    check("preparation inverse span "+i,working.slice(s.position,s.position+s.after.length)===s.after);
    working=working.slice(0,s.position)+s.before+working.slice(s.position+s.after.length);
  }
  check("preparation whole inverse restored",working===inv.preparation_revision.before);
  for(const [i,s] of inv.interface_transforms.entries()){
    const forward=s.before.slice(0,s.position)+s.replacement+s.before.slice(s.position+s.replaced.length);
    const back=s.after.slice(0,s.position)+s.replaced+s.after.slice(s.position+s.replacement.length);
    check("complete interface forward "+i,s.before.slice(s.position,s.position+s.replaced.length)===s.replaced&&forward===s.after);
    check("complete interface inverse "+i,s.after.slice(s.position,s.position+s.replacement.length)===s.replacement&&back===s.before);
  }
  for(const p of inv.literal_helper_copies){
    check("whole helper donor "+p.label,same(identity(p.donor_body),p.donor_identity));
    check("literal helper span "+p.label,p.donor_body.slice(p.position,p.position+p.body.length)===p.body&&generic.includes(p.body)&&same(identity(p.body),p.identity));
  }
  check("unchanged whole parent inverse",inv.unchanged_parent.body===sourceMap.get(inv.unchanged_parent.module).body&&same(identity(inv.unchanged_parent.body),inv.unchanged_parent.identity));
  check("fixed saved path not new enumeration",graph.enumeration_reexecution===false&&graph.new_node_search===false&&graph.source_graph.computed_git_blob==="fcbbd2d5a8183bcdd2a1ff07a1dc82cfa5e701f9");
  check("exact mask48 path",same(graph.path.map(x=>x.target),["10,4,6,6,4,16,17","5,2,3,3,2,8,8","2,11,1,1,11,3,14","1,5,10,10,5,1,17"]));
  const tables=[
    {u:[5,2,3,3,2,8,8],lo:[0,0,0,0,0,0,0,0],hi:[0,0,0,0,0,0,0,1],out:[10,4,6,6,4,16,17]},
    {u:[2,11,1,1,11,3,14],lo:[0,0,1,0,0,1,0,1],hi:[0,1,0,0,1,0,1,0],out:[5,2,3,3,2,8,8]},
    {u:[1,5,10,10,5,1,17],lo:[0,0,0,1,1,0,0,1],hi:[0,0,1,1,0,0,1,0],out:[2,11,1,1,11,3,14]}
  ];
  for(const [n,t] of tables.entries())for(let j=0;j<7;j++){
    check("fixed physical cell "+n+"/"+j,Math.floor((t.u[j]+t.lo[j])/10)===t.lo[j+1]&&Math.floor((t.u[j]+t.hi[j+1])/10)===t.hi[j]&&(t.u[j]+t.lo[j])%10+(t.u[j]+t.hi[j+1])%10===t.out[j]);
  }
  return {schema:"p196-source35-mask48-author-checks-v1",status:"PASS_SOURCE_ONLY",checks,passed:checks.length,failed:0,scope:api.scope,retention:api.retention,project_nodes:62,project_edges:95,native_execution:false,graph_enumeration:false,qualification:"Exact saved-source/data/interface/inverse checks; not Lean compilation or proof acceptance."};
}
