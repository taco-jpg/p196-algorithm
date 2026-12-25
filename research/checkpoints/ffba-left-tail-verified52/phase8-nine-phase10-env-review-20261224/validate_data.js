function validatePacket(files, core, coreText, sha256, utf8) {
  const checks=[];
  function check(name, value) {checks.push({name,passed:!!value});if(!value)throw new Error(name);}
  const at=(prefix,path)=>files.find(f=>f.prefix===prefix&&f.path===path);
  const p10="phase10-nine-eleven-source-20261224",p8="phase8-nine-complete-source-20261224";
  const m10=JSON.parse(at(p10,"manifest.json").text),m8=JSON.parse(at(p8,"manifest.json").text);
  const d10=JSON.parse(at(p10,"dependency_bindings.json").text),d8=JSON.parse(at(p8,"dependency_bindings.json").text);
  const accepted=new Map(core.pairs.map(p=>[p.module,p]));
  check("39 unique source-packet paths",files.length===39&&new Set(files.map(f=>f.prefix+"/"+f.path)).size===39);
  check("33 exact unique blobs",new Set(files.map(f=>f.git_blob_sha)).size===33);
  for(const f of files) {
    check("sha256 "+f.prefix+"/"+f.path,sha256(f.text)===f.sha256);
    check("UTF8/tree bytes "+f.prefix+"/"+f.path,utf8(f.text).length===f.bytes&&f.bytes===f.tree_size);
  }
  check("exact439 context",core.pairs.length===439&&sha256(coreText)==="dbc7ac56a96907f0a969587a44878f1ac414e6096897f9b826981d3cfc6ce1d7");
  const selected=[];
  for(const [prefix,manifest] of [[p10,m10],[p8,m8]]) {
    check(prefix+" source-only",manifest.status==="SOURCE_COMPLETE_INDEPENDENT_REVIEW_AND_OWN_GATE_PENDING"&&manifest.outside_completion30===true);
    check(prefix+" accepted context",manifest.accepted_context_count===439&&manifest.accepted_context_sha256===sha256(coreText));
    const reg=JSON.parse(at(prefix,"registry.json").text), eps=[];
    for(const m of manifest.modules) {
      const f=at(prefix,m.source_path);selected.push(m);
      check(m.module+" source pin",f.sha256===m.source_sha256&&f.bytes===m.source_utf8_bytes);
      const imports=[...f.text.matchAll(/^import\s+(\S+)$/gm)].map(x=>x[1]);
      check(m.module+" exact imports",JSON.stringify(imports)===JSON.stringify(m.imports));
      check(m.module+" explicit options",f.text.includes("set_option autoImplicit false")&&f.text.includes("set_option Elab.async false"));
      check(m.module+" no forbidden proof shortcuts",!/\b(sorry|admit|native_decide|unsafe)\b/.test(f.text)&&!/^axiom\s/m.test(f.text)&&!/#eval|run_tac|#check/.test(f.text));
      check(m.module+" not already accepted",!accepted.has(m.module));
      const prints=[...f.text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
      check(m.module+" exact print endpoint names",JSON.stringify(prints)===JSON.stringify(m.endpoints.map(x=>x.split(".").at(-1))));
      for(const endpoint of m.endpoints) {
        const short=endpoint.split(".").at(-1);
        check(endpoint+" exact declaration",f.text.includes("theorem "+short+"\n"));
        check(endpoint+" registry ownership",reg.endpoint_modules[endpoint]===m.module);
        eps.push(endpoint);
      }
    }
    check(prefix+" registry order",JSON.stringify(eps)===JSON.stringify(reg.endpoints));
    check(prefix+" registry modules",JSON.stringify(manifest.modules.map(m=>m.module))===JSON.stringify(reg.modules));
    check(prefix+" counts",manifest.module_count===manifest.modules.length&&manifest.endpoint_count===eps.length);
  }
  check("four selected modules",selected.length===4&&new Set(selected.map(m=>m.module)).size===4);
  check("five endpoints",selected.flatMap(m=>m.endpoints).length===5);
  const supports=[
    ...d10.accepted_support.map(d=>({...d,prefix:p10,snapshot:"accepted_support/"+d.module.split(".").at(-1)+".lean"})),
    ...d8.accepted_source_object_tuples.map(d=>({...d,prefix:p8}))
  ];
  for(const d of supports) {
    const p=accepted.get(d.module),f=at(d.prefix,d.snapshot);
    check(d.module+" exact accepted tuple in "+d.prefix,!!p&&p.source_sha256===d.source_sha256&&p.object_sha256===d.object_sha256&&JSON.stringify(p.imports)===JSON.stringify(d.imports));
    check(d.module+" bound source snapshot in "+d.prefix,!!f&&f.sha256===d.source_sha256);
  }
  check("11 distinct accepted support tuples",new Set(supports.map(d=>d.module)).size===11);
  for(const d of d10.pending_direct) {
    const f=at(p10,"dependency_sources/"+d.module.split(".").at(-1)+".lean");
    check(d.module+" pending exact snapshot",!accepted.has(d.module)&&f.sha256===d.source_sha256);
  }
  check("Root review adopted unchanged",at(p10,"adopted_reviews/phase10_two_eight_root_review.json").sha256==="f8d7bfe30932357ec8c9872caf33c989f9748eed5ec9cb36c0ecaaeea7b2b1ee");
  check("environment review adopted unchanged",at(p10,"adopted_reviews/twelve_one_two_four_env_review.json").sha256==="1d5ba81a9a3c2e2bb56192db81ed492dff23f5254be3ae259227cfd9115c9033");
  check("same adopted review duplicated exactly",at(p10,"adopted_reviews/twelve_one_two_four_env_review.json").text===at(p8,"adopted_reviews/twelve_one_two_four_env_review.json").text);
  for(const name of ["RootEightPhaseTenNineElevenSource.lean","RootEightPhaseTenTwelveOneTwoFourSource.lean"])
    check(name+" pending snapshot unchanged",at(p10,name).text===at(p8,"pending_sources/"+name).text);
  check("full earlier trace snapshot unchanged",at(p10,"dependency_sources/RootEightPhaseTenTwelveOneTwoFour.lean").text===at(p8,"pending_sources/RootEightPhaseTenTwelveOneTwoFour.lean").text);
  const old=JSON.parse(at(p8,"prior_source_publication_binding.json").text);
  check("phase10 predecessor identity",old.commit==="2abf321d25dd7ec7ae8db623419a8c57c253fd41"&&old.subtree==="5cfbe50172b1c96f07958441eaa773f27474cd23"&&old.files===18);
  for(const row of old.readbacks) {
    const f=at(p10,row.path);
    check("preserved original18 "+row.path,!!f&&f.git_blob_sha===row.git_blob&&f.sha256===row.sha256&&f.bytes===row.bytes);
  }
  const raw=at(p10,"RootEightPhaseTenNineElevenSource.lean").text;
  const inverse=at(p10,"accepted_support/RootEightBackwardArithmetic.lean").text;
  const dep=at(p10,"dependency_sources/RootEightPhaseTenTwoEightExclusion.lean").text;
  check("existing inverse alias matches source namespace",raw.includes("`UniformCapLeftTailDynamics.RootEightBackwardArithmetic.digit_preimage_pair")&&inverse.includes("private theorem digit_preimage_pair (x k d : Nat)"));
  check("existing first10/second10 private declarations retained",dep.includes("private theorem first10 (r : Nat) (A : List Nat) (z : Nat)")&&dep.includes("private theorem second10 (r a : Nat) (A : List Nat) (z : Nat)"));
  for(const name of ["RootEightPhaseTenTwelveOneTwoFourSource.lean","RootEightPhaseEightNineComplete.lean","RootEightPhaseTenTwelveSeventeenExclusion.lean"]) {
    const prefix=name==="RootEightPhaseTenTwelveOneTwoFourSource.lean"?p10:p8;
    check(name+" Accounting namespace open",at(prefix,name).text.includes("N76UniformCapAccounting"));
  }
  check("whole-word phase8 terminal16 retained",at(p8,"RootEightPhaseEightNineComplete.lean").text.includes("phase8Prefix (Q 8) 8=Q 9++[16]"));
  check("both actual phase9 inlet1 ports retained",at(p8,"RootEightPhaseEightNineComplete.lean").text.includes("exitCarry (Q 9) 1=1 ∧ exitCarry (Q 9).reverse 1=1"));
  return {schema:"p196-phase8-nine-complete-independent-data-checks/v1",status:"PASS_CLOUD_SOURCE_BINDINGS_AND_API_SHAPES",check_count:checks.length,checks,scope:{modules:4,endpoints:5,author_files:39,unique_blob_reads:33,accepted_support_tuples:11},execution:{native_calls:0,compiler_calls:0,checker_calls:0,numeric_queries:0,intake_calls:0,object_reads:0,accepted_replays:0,source_edits:0}};
}
