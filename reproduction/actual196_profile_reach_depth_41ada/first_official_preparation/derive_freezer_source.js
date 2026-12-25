function deriveDepthFreezer(parent, blocks, H) {
  let src=parent;
  const edits=[];
  function replace(oldText,newText,count=1){
    const positions=[];let p=0;
    while((p=src.indexOf(oldText,p))!==-1){positions.push(p);p+=oldText.length;}
    if(!oldText || positions.length!==count)throw new Error("Exact freezer edit occurrence: "+oldText.slice(0,100)+" ["+positions.length+"!="+count+"]");
    const before=src,result_positions=[];let shift=0;
    for(const position of positions){result_positions.push(position+shift);shift+=newText.length-oldText.length;}
    src=src.split(oldText).join(newText);
    edits.push({old:oldText,new:newText,count,positions,result_positions,before_sha256:H(before).sha256,after_sha256:H(src).sha256});
  }
  function span(start,end,newText){
    const a=src.indexOf(start),b=src.indexOf(end,a);
    if(a<0||b<a||src.indexOf(start,a+1)!==-1)throw new Error("Unique freezer span");
    replace(src.slice(a,b),newText);
  }
  replace("ProfileRcRouteProjection","ProfileReachDepth",4);
  replace("RcLeastWitness.RouteProjection","RcLeastWitness.ReachDepth");
  replace("profile_rc_least_witness/route_projection_first_compile","profile_reach_depth/compile_repair_0001");
  replace("INTAKE = D / 'original_compile_intake'","INTAKE = D / 'original_compile_evidence'");
  const pins=[
    ["ccbc4df255d6150e4945d377ed7b5de0267ab6be5f437610a2c9dc72fb5c280b","8987d126123265b2f6ea7f28b5b88e8233309aa39074b6574a945ea57746f47d"],
    ["3fbed90b141cac5de39cde96c1b16c0335405eaef5c2ef63b4143e71ee234ff8","4546df7dce346a4ec7943e622dd51ed6e7b15585debb4ebd9509cc21527e2511"],
    ["OBJECT_BYTES = 52368","OBJECT_BYTES = 649728"],
    ["02deb1dbbf31efc9763eb2360205091bd63718aac3f33cfc807b131cd6d4ab43","207a611d3d955c75a224977ce0a4a6d82955b03520749a1dd2de4c02180f1a7f"],
    ["31689bab99a86408428c24388d8a2693d26ef283d65b2366084beec218e3ede3","c71a5a62bb9cc5ef315c7ca60db1b32ceb4fb8017e05d197aabfec98e69feab0"],
    ["3951158c9b490aceac7a93088e60947a9a4f40a6a9809de99e58adf78ed2966d","f8e90ed302c20330f8e104bf32994e9a28d869ffb83a4710676a29f02488d670"],
    ["d775db6e9d02377bc8702de8abed720292d6c8448ad592a8c72f60109da0fa9c","06d19ffb22e51f886e783c9edab8f5ad56ccad0b717fa3652ad6c1614cb5d24e"],
    ["98dd5da89d8f6ef7384e48c5ca437c01d41c8b6449500ea64fe9adb0f3c4f4b0","b8365b5dd558babe47e300447d459a66aa9687c7bd8d579e9a9f37dac32ff3fc"],
    ["TEMPLATE = '3bef00b998559e62b59c8a77d589f82e414e210f7882256860138f13005fdb82'","TEMPLATE = '2373cd0ff44eed254cc717b1171f5b67a0a1c8f17bcd5dcdeb2f0149352ed6b2'"],
    ["1d2f36de10c07f5d2507fceb18165cc1151ef55256100288fecce031af87fcc4","3776f782cdd61ad471a24321918e182ba8b316875dba6429f0f99eff31b746b5"],
    ["22c09cff39e6e5db6835daf0e67c91e31da9a734","0a3078842a446cbc25d657dfae9c5b4d9c08c1c2"],
    ["reproduction/actual196_profile_rc_least_witness_41ada/route_projection_first_compile","reproduction/actual196_profile_reach_depth_41ada/compile_repair_preparation_0001"],
    ["bbbf6b26300236fb95be2ffe395b8cacbc17abeb9e5df9152866c30d431055ab","f8e90ed302c20330f8e104bf32994e9a28d869ffb83a4710676a29f02488d670"],
    ["bae5cbe144ba329eaa179f372899ffc7b0a84e12d64d9a14d99431afbf1ac1f8","54240139d97ebb2487fd52da27e7809ae5529ce4359809d64a2b99f1ff1ee8a7"]
  ];
  for(const [a,b] of pins)replace(a,b);
  span("COMPILED_REPORT = ", "\n\n\ndef need", blocks.constants.trimEnd());
  span("                      (D / 'hosted_first_compile/compiled_only_report.json', COMPILED_REPORT),",
       "        need(sha(path) == pin,",blocks.pinEnd);
  replace("(RC / 'route_projection/endpoint_plan.json', PUBLISHED_PLAN)","(D / 'prepared_source/harness/endpoint_plan.json', PUBLISHED_PLAN)");
  replace("'Exactly79 accepted imports before the new RouteProjection theorem'","'Exactly79 accepted imports before the repaired Depth theorem'");
  replace("and spec['endpoint_count'] == 4","and spec['endpoint_count'] == 8");
  replace("len(spec['endpoints']) == len(set(spec['endpoints'])) == 4","len(spec['endpoints']) == len(set(spec['endpoints'])) == 8");
  replace("'Exact compiled Route source endpoints'","'Exact compiled repaired Depth source endpoints'");
  replace("source.stat().st_size == 3955","source.stat().st_size == 16421");
  replace("cr['timeout_seconds'] <= 1200","cr['timeout_seconds'] == 60");
  span("    old = (RC / 'official_gate/run_first_replay.py').read_text()",
       "    original_report = load(",blocks.templateInverse);
  span("    original_report = load(", "    original_inputs = load(",blocks.actualEvidence);
  span("    original_inputs = load(", "    files = {}", blocks.mapBoundary);
  span("    members = load(INTAKE / 'original_member_inventory.json')",
       "    for module in closure:",blocks.keepEvidence);
  span("    for path in [REVERSE / 'verification.json'", "    files = dict(sorted(files.items()))",blocks.keepList);
  replace("'p196-profile-rc-route-projection-first-official-plan-v1'","'p196-profile-reach-depth-first-official-plan-v1'");
  replace("'import_inventory_sha256': INV, 'module_count': 1, 'endpoint_count': 4","'import_inventory_sha256': INV, 'module_count': 1, 'endpoint_count': 8");
  span("            'compiled_only_result_commit':", "            'concrete_dimacs_map_claimed':",blocks.planEvidence);
  replace("'p196-profile-rc-route-projection-plan-freeze-v1'","'p196-profile-reach-depth-plan-freeze-v1'");
  replace("'modules': 1, 'endpoints': 4, 'accepted_imports': 79","'modules': 1, 'endpoints': 8, 'accepted_imports': 79");
  let inverse=src;
  for(const edit of [...edits].reverse()){
    if(H(inverse).sha256!==edit.after_sha256)throw new Error("Freezer inverse after");
    for(const p of [...edit.result_positions].reverse()){
      if(inverse.slice(p,p+edit.new.length)!==edit.new)throw new Error("Freezer inverse offset");
      inverse=inverse.slice(0,p)+edit.old+inverse.slice(p+edit.new.length);
    }
    if(H(inverse).sha256!==edit.before_sha256)throw new Error("Freezer inverse before");
  }
  if(inverse!==parent)throw new Error("Freezer full inverse");
  return {source:src,derivation:{schema:"p196-depth-actual-freezer-derivation-v1",parent_git_blob:"11167ddd42d30a08284291528b8b1aa0a7af8ca6",parent_sha256:H(parent).sha256,sha256:H(src).sha256,edits,inverse_exact:true,python_calls:0,freezer_calls:0,proof_calls:0}};
}
