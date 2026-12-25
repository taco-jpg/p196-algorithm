function validateFollowingCarry(inputs, sha256, utf8) {
  const checks=[]; const check=(name,ok)=>{checks.push({name,passed:!!ok});};
  const {source,parent,binding,iface,deps,core,commit,sourceAtCommit,support}=inputs;
  check("candidate SHA256",sha256(source)==="d55f40080b341b734c260536713ade2991f91b70aa2b9e86ae45809ec4b7c02f");
  check("candidate byte count",utf8(source).length===29203);
  check("commit source matches full reviewed blob",sourceAtCommit===source);
  check("source commit tree",commit.tree.sha===binding.tree);
  check("source sole parent",commit.parents.length===1&&commit.parents[0].sha==="fb692730a4d4f5a7ac2c2d04385b5ac3411c4b96");
  check("parent SHA256",sha256(parent)==="50a1aff38b9129871269f803c4b2ae9adfb2ed1c611291084807626ce7979ff2");
  check("single fixed import",(source.match(/^import .+$/gm)||[]).join("\n")==="import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenNineExclusion");
  check("private macro count",(source.match(/^macro /gm)||[]).length===8);
  check("no admitted declarations",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(source));
  check("parent complete header",parent.includes(iface.parent_header));
  check("candidate complete header",source.includes(iface.current_header));
  const addition=" ∧\n          (F.headD 0=16 → (D.tail.headD 0=11 ∨ D.tail.headD 0=13) →\n            exitCarry D.tail.tail.reverse 1=0)";
  const oldHeader=iface.parent_header.replace("returning_phase10_twelve_one_sixteen_second_ne_nine","returning_phase10_twelve_one_sixteen_following_carry");
  check("only following-carry condition added",iface.current_header.replace(addition,"")===oldHeader);
  check("72 old witnesses retained in order",iface.parent_witness_names.length===72&&JSON.stringify(iface.current_witness_names.slice(0,72))===JSON.stringify(iface.parent_witness_names));
  check("exactly one new witness",iface.current_witness_names.length===73&&iface.current_witness_names[72]==="hfollowing");
  const exactTuple=x=>JSON.stringify({module:x.module,source_sha256:x.source_sha256,object_sha256:x.object_sha256,imports:x.imports});
  for(const a of deps.exact_accepted_api_tuples){const c=core.pairs.find(x=>x.module===a.module);check("accepted509 tuple "+a.module,!!c&&exactTuple(a)===exactTuple(c));}
  for(const p of deps.private_parent_api_bindings){check("private header "+p.name,parent.includes(p.header));check("private source "+p.name,p.source_sha256===sha256(parent)&&p.source_git_blob==="39bf036834d51d624e4f6c9c73970ab83ef21a8b");}
  for(const [name,header] of Object.entries(iface.all_headers)){check("current full header "+name,source.includes(header));}
  for(const [path,body] of Object.entries(support)){const row=binding.actual_tree_file_readbacks.find(x=>x.relative_path===path);check("support digest "+path,!!row&&sha256(body)===row.sha256&&utf8(body).length===row.utf8_bytes);}
  for(const name of iface.audits){check("endpoint audit "+name,source.includes("#print axioms "+name.split(".").pop()));}
  check("full original phase14 terminal retained",source.includes("phase14Prefix U=(11::B)++[16]"));
  check("full original phase9 terminal retained",source.includes("A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 1 1"));
  check("same B carry contradiction",source.includes("(hzero.2.symm.trans hone)"));
  check("physical corollary same Q9",source.includes("exitCarry (Q 9).tail.tail.tail.tail.reverse 1=0"));
  check("actual reverse inlet one",source.includes("exitCarry D.tail.tail.reverse 1=0"));
  return {schema:"p196-independent-source-checks/v1",passed:checks.every(x=>x.passed),checks,check_count:checks.length,execution:{lean:0,checker:0,intake:0,object_reads:0,numerical_enumerations:0}};
}