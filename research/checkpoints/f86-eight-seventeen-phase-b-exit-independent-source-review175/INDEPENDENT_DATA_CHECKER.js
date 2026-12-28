function reviewPhaseB175(files,H,decls) {
  const checks=[]; const check=(id,pass,detail=null)=>checks.push({id,pass:!!pass,...(detail===null?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const core=x=>({bytes:x.bytes,sha256:x.sha256,git_blob_sha1:x.git_blob_sha1,mode:x.mode||"100644"});
  const source=files["candidate/EightSeventeenExitPorts.lean"], audit=files["candidate/EightSeventeenExitPortsAudit.lean"];
  const supplier=files["candidate/reference/OneTenEightSeventeenNinePhase.lean"];
  const scope=JSON.parse(files["candidate/SOURCE_SCOPE.json"]), parent=JSON.parse(files["candidate/reference/PARENT_CHECKED.json"]);
  const readback=JSON.parse(files["author/SOURCE_READBACK.json"]), verification=JSON.parse(files["parent/LEAN_VERIFICATION.json"]);
  const git=JSON.parse(files["evidence/ACTUAL_GIT.json"]), remote=JSON.parse(files["evidence/WHOLE_READS.json"]);
  for(const row of readback.files){
    const key="candidate/"+row.path, actual=H.fingerprint(files[key]);
    for(const field of ["bytes","sha256","git_blob_sha1"])check("candidate:"+row.path+":"+field,actual[field]===row[field]);
    check("whole-body:"+row.path,remote[row.path].content===files[key]&&remote[row.path].sha===actual.git_blob_sha1);
    const leaf=git.candidate_tree.tree.find(x=>x.path===row.path&&x.type==="blob");
    check("actual-leaf:"+row.path,leaf?.sha===actual.git_blob_sha1&&leaf.size===actual.bytes&&leaf.mode==="100644");
  }
  check("candidate-raw",git.candidate_raw.sha==="02f3e333f11766a3a210bb6a4f2f98a521c0224f"&&git.candidate_raw.tree.sha==="1d94ee045955ce0407c7f72407b38791cfac68c9");
  check("candidate-parent",eq(git.candidate_raw.parents.map(x=>x.sha),["09f3481b6a44096421fec2ca06cfaddbac7dc07e"]));
  check("six-actual-leaves",git.candidate_tree.truncated===false&&git.candidate_tree.tree.filter(x=>x.type==="blob").length===6);
  check("candidate-tree-reconstruction",H.buildGitTree(readback.files.map(x=>({path:x.path,...H.fingerprint(files["candidate/"+x.path])})),H).sha===git.candidate_tree.sha);
  check("exact-six-additions",git.candidate_diff.files.length===6&&git.candidate_diff.files.every(x=>x.status==="added"&&readback.files.some(y=>x.filename==="research/checkpoints/f86-eight-seventeen-phase-b-exit-source175/"+y.path)));
  const sidefp=H.fingerprint(files["author/SOURCE_READBACK.json"]);
  check("author-sidecar-whole",remote.author_readback.content===files["author/SOURCE_READBACK.json"]&&remote.author_readback.sha===sidefp.git_blob_sha1);
  check("author-sidecar-raw",git.sidecar_raw.sha==="8a3335077879d85b05a6b4d5efd8a71cc66eab19"&&git.sidecar_raw.tree.sha==="4f9c13a755cfbd1fce6d23353fd9716dfc48213a");
  check("author-sidecar-parent",eq(git.sidecar_raw.parents.map(x=>x.sha),[git.candidate_raw.sha]));
  check("author-sidecar-tree",git.sidecar_tree.truncated===false&&git.sidecar_tree.tree.length===1&&git.sidecar_tree.tree[0].sha===sidefp.git_blob_sha1&&git.sidecar_tree.tree[0].size===sidefp.bytes);
  check("author-sidecar-delta",git.sidecar_diff.files.length===1&&git.sidecar_diff.files[0].status==="added"&&git.sidecar_diff.files[0].filename==="research/checkpoints/f86-eight-seventeen-phase-b-exit-source175-readback/SOURCE_READBACK.json");
  check("supplier-actual-source",supplier===files["parent/OneTenEightSeventeenNinePhase.lean"]);
  check("supplier-source-receipt",eq(core(H.fingerprint(supplier)),core(verification.sources.source.binding)));
  check("supplier-verification-whole",remote.parent_verification.content===files["parent/LEAN_VERIFICATION.json"]&&remote.parent_verification.sha===H.fingerprint(files["parent/LEAN_VERIFICATION.json"]).git_blob_sha1);
  check("supplier-verification-receipt",eq(core(H.fingerprint(files["parent/LEAN_VERIFICATION.json"])),core(parent.verification)));
  check("supplier-checked-pair",parent.candidate.commit===scope.checked_parent&&parent.readback.commit===scope.checked_parent_readback&&parent.candidate.commit==="658c5ed38a2aa14bd4d703bc43658132ef50ea82");
  check("supplier-three-stage-receipt",verification.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT"&&verification.stages.length===3&&verification.stages.every(x=>x.returncode===0&&x.timed_out===false));
  check("supplier-same-object-receipt",verification.stages.every(x=>eq(core(x.object),core(parent.object)))&&eq(core(verification.generated_objects.OneTenEightSeventeenNinePhase),core(parent.object)));
  check("supplier-reuse-not-new-admission",verification.canonical_pool_admission===false&&verification.full_original196_endpoint_compiled===false);
  const ds=decls(source), da=decls(audit), dp=decls(supplier);
  for(const name of ["row_bit","row_high","row_low","row_ng","row_grow"]){
    const now=ds.find(x=>x.name===name),before=dp.find(x=>x.name===name);
    check("copy-whole:"+name,now.block===before.block);
    check("copy-private:"+name,now.private&&before.private);
  }
  const endpoint=ds.find(x=>x.name==="same_eight_seventeen_non_nine_exit_ports");
  const lit=da.find(x=>x.name==="literal_same_eight_seventeen_non_nine_exit_ports");
  const boundary=dp.find(x=>x.name==="NineBoundary").proof.trim(), rows=ds.find(x=>x.name==="ExitRows").proof.trim();
  check("ten-source-declarations",ds.length===10);
  check("eight-private-theorems",ds.filter(x=>x.private).length===8);
  check("one-public-endpoint",ds.filter(x=>!x.private&&x.block.startsWith("theorem ")).length===1);
  check("one-literal-theorem",da.length===1);
  check("single-exact-import",source.match(/^import .*$/gm)?.join("\n")==="import OneTenEightSeventeenNinePhase");
  check("audit-exact-import",audit.match(/^import .*$/gm)?.join("\n")==="import EightSeventeenExitPorts");
  check("source-no-added-axiom",! /\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(source));
  check("audit-no-added-axiom",! /\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(audit));
  check("no-native-eval",! /#(?:eval|exec|run)/.test(source+audit));
  const args=["P","U","W","L","i","hP","hU","hT","hR","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR","hBoundary","hPhaseB","notNine"];
  function binders(s){const out=[];let n=0;while(n<s.length){if(s[n]!=="("){n++;continue;}let start=++n,depth=1;while(n<s.length&&depth){if(s[n]==="(")depth++;if(s[n]===")")depth--;n++;}const inside=s.slice(start,n-1);let pos=0,bal=0;for(;pos<inside.length;pos++){if(inside[pos]==="(")bal++;if(inside[pos]===")")bal--;if(inside[pos]===":"&&bal===0)break;}out.push(...inside.slice(0,pos).trim().split(/\s+/));}return out;}
  check("source-exact-19-arguments",eq(binders(endpoint.telescope),args));
  check("audit-exact-19-arguments",eq(binders(lit.telescope),args));
  check("scope-exact-19-arguments",eq(scope.public_arguments,args)&&scope.arity===19);
  const expandedTelescope=endpoint.telescope.replace("NineBoundary P U W L i","("+boundary+")");
  check("full-expanded-telescope",expandedTelescope===lit.telescope);
  let pos=endpoint.type.indexOf("ExitRows "), cursor=pos+"ExitRows ".length, values=[];
  for(let k=0;k<7;k++){while(/\s/.test(endpoint.type[cursor]))cursor++;const start=cursor;let depth=0;do {const c=endpoint.type[cursor++];if(c==="(")depth++;if(c===")")depth--;} while(depth>0);values.push(endpoint.type.slice(start,cursor));}
  const lookup=Object.fromEntries(["u","t","r","q","a","b","c"].map((x,i)=>[x,values[i]]));
  const expandedRows=rows.replace(/\b(?:u|t|r|q|a|b|c)\b/g,x=>lookup[x]);
  const expandedConclusion=endpoint.type.slice(0,pos)+"("+expandedRows+")"+endpoint.type.slice(cursor);
  check("full-expanded-conclusion",expandedConclusion===lit.type);
  check("literal-has-no-retained-alias",! /\b(?:NineBoundary|ExitRows)\b/.test(lit.telescope+lit.type));
  check("literal-exact-application",lit.proof.trim()==="by\n  simpa only [ExitRows,NineBoundary] using\n    same_eight_seventeen_non_nine_exit_ports "+args.join(" "));
  check("source-query-exact",source.includes("#print axioms same_eight_seventeen_non_nine_exit_ports"));
  check("audit-query-exact",audit.includes("#print axioms literal_same_eight_seventeen_non_nine_exit_ports"));
  const byName=Object.fromEntries(ds.map(x=>[x.name,x]));
  const scalar=byName.triple_exit_rows, port=byName.predecessor_exit_ports, room=byName.nonhead_has_room;
  const expects=[
    ["triple-quotients",scalar.header,"(ehU : (u+a)/10=1) (ehT : (t+b)/10=0) (ehR : (r+c)/10=0)"],
    ["triple-equations",scalar.header,"(et : t=u%10+(u+a)%10)\n    (er : r=(t+1)%10+(t+b)%10)\n    (eq : q=(r+1)%10+(r+c)%10)"],
    ["triple-nonnine-bound",scalar.header,"(hu : u≤18) (hne : u≠9)"],
    ["triple-mod-normalization",scalar.proof,"rw [umod,uamod] at et"],
    ["triple-five-cases",scalar.proof,"rcases choices with u10 | u11 | u12 | u13 | u14"],
    ["triple-two-small-mods",scalar.proof,"rw [Nat.mod_eq_of_lt ts,Nat.mod_eq_of_lt tb] at er"],
    ["triple-twelve-freebits-resolved",scalar.proof,"⟨u12,t4,r9,q9,av,bv,cv⟩"],
    ["triple-fourteen-freebits-resolved",scalar.proof,"⟨u14,t9,r9,q9,av,bv,cv⟩"],
    ["predecessor-phase",port.header,"(hp : p=8 ∨ p=17)"],
    ["predecessor-low-carry",port.header,"(hl : low=p/10)"],
    ["predecessor-reflected-recurrence",port.header,"(eh : back=(z+after)/10)"],
    ["predecessor-same-emission",port.header,"(emit : u=(z+low)%10+(p+back)%10)"],
    ["predecessor-four-cases",port.proof,"rcases hp with rfl | rfl <;> rcases bits with rfl | rfl"],
    ["room-same-symmetry",room.proof,"have reflected := hP.2.2.2.1 k hk"],
    ["room-head-rewrite",room.proof,"rw [index,head] at reflected"],
    ["room-nonhead-contradiction",room.proof,"exact False.elim (nonhead reflected)"],
    ["public-boundary-extraction",endpoint.proof,"obtain ⟨room,_phase,pl,_ph,ul,tl,rl,uh,th,rh⟩ := hBoundary"],
    ["public-high-orientation",endpoint.proof,"highU.symm highT.symm highR.symm emitT emitR emitQ"],
    ["public-same-P-to-U",endpoint.proof,"rw [hPU (i+1) (by omega)] at emitU"],
    ["public-port-argument-joins",endpoint.proof,"hPhaseB (hP.2.2.1 (i+1) room) backBit afterBit pl highP emitU rows.1 rows.2.1"],
    ["public-strict-room-derived",endpoint.proof,"nonhead_has_room P W (i+1) hP room hP0 nonhead"],
    ["public-full-result-join",endpoint.proof,"exact ⟨strictRoom,values,nextPorts,aBit,bBit,cBit,rows.2.2,uCarry,lowT,lowR⟩"]
  ];
  for(const[id,text,wanted]of expects)check(id,text.includes(wanted));
  check("source-only-status",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.native_runs===0&&scope.finite_search_runs===0);
  check("no-global-closure",scope.global_closure===false&&scope.P196==="UNDECIDED");
  return {schema:1,status:checks.every(x=>x.pass)?"PASS_INDEPENDENT_BOUNDED_SOURCE_DATA":"FAILED",check_count:checks.length,failed:checks.filter(x=>!x.pass).length,checks,full_public_source_header:endpoint.header,full_literal_header:lit.header,arguments:args,copy_names:["row_bit","row_high","row_low","row_ng","row_grow"],source_native_runs:0,finite_search_runs:0,author_suite_runs:0,scope:"Source and literal-interface review; no compilation or object acceptance."};
}
