function verifyRight6FactoredData(original, files, sha256) {
  const root="lean/P196/NeutralNineRightWidthSix/", marker="def roots : List (List Nat) := ";
  const b=original.indexOf(marker), e=original.indexOf("\n\ntheorem roots_generated",b);
  if(b<0||e<0)throw Error("original root anchors");
  const originalLiteral=original.slice(b+marker.length,e), originalRows=JSON.parse(originalLiteral);
  const pad=n=>String(n).padStart(2,"0"), options=original.match(/^set_option .+$/gm);
  const expectPaths=[root+"DataSupport.lean",root+"Data.lean"];
  for(let a=0;a<19;a++)expectPaths.push(root+"DataLiteral"+pad(a)+".lean",root+"DataGenerated"+pad(a)+".lean");
  if(JSON.stringify(Object.keys(files).sort())!==JSON.stringify(expectPaths.sort()))throw Error("unexpected module set");
  const support=files[root+"DataSupport.lean"];
  const expectedHead=original.slice(0,b).replace("import P196.NeutralNineRightFiniteSearch.Core\n","import P196.NeutralNineRightFiniteSearch.Core\nimport Init.Data.List.Nat.TakeDrop\nimport Init.Data.List.Range\n");
  if(support.slice(0,support.indexOf("namespace DataRep\n"))!==expectedHead)throw Error("original predicate/generated_mem bytes changed");
  const data=files[root+"Data.lean"], allRows=[], rowTexts=[], groupSizes=[], finiteStatements=[];
  const expectedRoots=[];
  for(let a=0;a<19;a++){
    const aa=pad(a), lit=files[root+"DataLiteral"+aa+".lean"], proof=files[root+"DataGenerated"+aa+".lean"];
    const re=/def (block\d\d) : List \(List Nat\) := (\[\n[\s\S]*?\n\])\n\ntheorem \1_length : \1\.length = (\d+) := by rfl\n/g;
    const found=[...lit.matchAll(re)];
    if(found.length!==19)throw Error("literal block count");
    const names=[],sizes=[];
    for(let k=0;k<19;k++){
      const m=found[k], name="block"+pad(k), rows=JSON.parse(m[2]);
      if(m[1]!==name||rows.length!==Number(m[3])||rows.length<1||rows.length>47)throw Error("literal block/length metadata");
      if(rows.some(r=>r.length!==6||r[0]!==a||r[1]!==k||r.some(x=>!Number.isSafeInteger(x)||x<0)))throw Error("literal row structural mismatch");
      allRows.push(...rows);rowTexts.push(...m[2].match(/\[(?:\d+,){5}\d+\]/g));names.push(name);sizes.push(rows.length);
      const decl=`theorem ${name}_generated : ${name} = generatedPair ${a} ${k} := by\n  decide +kernel\n`;
      if(!proof.includes(decl))throw Error("finite equality statement changed");
      finiteStatements.push(decl);
    }
    if((lit.match(/^def /gm)||[]).length!==20||(lit.match(/^theorem /gm)||[]).length!==20)throw Error("unlisted literal declaration");
    if((proof.match(/^theorem /gm)||[]).length!==20||(proof.match(/decide \+kernel/g)||[]).length!==19)throw Error("unlisted generated declaration/check");
    const rowsDecl="def rows : List (List Nat) :=\n  "+names.join(" ++ ")+"\n";
    if(!lit.includes(rowsDecl))throw Error("literal prefix order");
    const lengthDecl="theorem rows_length : rows.length = "+sizes.reduce((s,n)=>s+n,0)+" := by";
    if(!lit.includes(lengthDecl))throw Error("prefix length statement");
    if(!proof.includes(`theorem rows_generated : rows = generatedFirst ${a} := by`))throw Error("prefix equality statement");
    expectedRoots.push("DataRep.A"+aa+".rows");groupSizes.push(sizes);
  }
  if(allRows.length!==15610||JSON.stringify(allRows)!==JSON.stringify(originalRows))throw Error("full frozen elements/order mismatch");
  const flattened="[\n  "+rowTexts.join(",\n  ")+"\n]";
  if(flattened!==originalLiteral)throw Error("full original literal byte mismatch");
  if(!data.includes("def roots : List (List Nat) :=\n  "+expectedRoots.join(" ++ ")+"\n"))throw Error("root prefix order");
  if(!data.includes("theorem roots_generated : roots=generatedRoots := by\n"))throw Error("public roots_generated changed");
  const oldChunk=original.match(/^def chunk .+$/m)[0];
  if(!data.includes(oldChunk))throw Error("public chunk definition changed");
  const oldPart=original.slice(original.indexOf("theorem roots_partition :"),original.indexOf(" := by\n",original.indexOf("theorem roots_partition :")));
  const newPart=data.slice(data.indexOf("theorem roots_partition :"),data.indexOf(" := by\n",data.indexOf("theorem roots_partition :")));
  if(newPart!==oldPart)throw Error("public roots_partition statement changed");
  for(const [path,src] of Object.entries(files)){
    if(JSON.stringify(src.match(/^set_option .+$/gm))!==JSON.stringify(options))throw Error("source option change "+path);
    if(/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(src))throw Error("forbidden proof shortcut "+path);
    if(/set_option\s+(debug|trace|pp)\./.test(src))throw Error("diagnostic/resource option added");
  }
  const utf8Bytes = value => { let n=0; for (const ch of value) { const p=ch.codePointAt(0); n += p<0x80?1:p<0x800?2:p<0x10000?3:4; } return n; };
  const sources=Object.fromEntries(Object.entries(files).map(([p,s])=>[p,{sha256:sha256(s),bytes:utf8Bytes(s),characters:s.length}]));
  return {status:"PASS_STATIC_LITERAL_ORDER_PUBLIC_API_AND_OPTIONS_ONLY",
    original_source_sha256:sha256(original),original_literal_sha256:sha256(originalLiteral),
    reconstructed_literal_sha256:sha256(flattened),literal_bytes:originalLiteral.length,
    frozen_rows:allRows.length,canonical_rows_json_sha256:sha256(JSON.stringify(allRows)),
    prefix_groups:361,group_sizes:groupSizes,maximum_literal_rows:Math.max(...groupSizes.flat()),
    finite_equality_statements:finiteStatements.length,finite_candidate_terms_per_future_equality:722,
    new_module_count:Object.keys(files).length,sources,
    unchanged:["rootAllowed","candidates","generatedRoots","generated_mem declaration and proof","chunk definition","roots_generated proposition","roots_partition proposition","all four source options"],
    exact_element_and_order_comparison:true,exact_flattened_literal_byte_comparison:true,
    predicate_evaluations:0,transition_evaluations:0,query_runs:0,compiler_runs:0,
    kernel_status:"PENDING",memory_sufficiency:"UNTESTED",failure_location:"UNKNOWN_FOR_REPAIR02"};
}
