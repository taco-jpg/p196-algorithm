function validate(input,H){
 const checks=[],ck=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 function canon(x){if(Array.isArray(x))return x.map(canon);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]));return x;}
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const hash=t=>H.sha256(t),size=t=>H.utf8(t).length,blob=t=>H.gitBlobOfText(t,H.utf8);
 const f=input.author_files,b=input.author_binding,src=f["RootEightPhaseThirtyTwoNineSources.lean"];
 const man=JSON.parse(f["manifest.json"]),reg=JSON.parse(f["registry.json"]),headers=JSON.parse(f["complete_headers.json"]);
 const deps=JSON.parse(f["accepted_dependency_bindings.json"]),api=JSON.parse(f["api_contracts.json"]),mac=JSON.parse(f["api_macro_contracts.json"]);
 const core=JSON.parse(f["authority/core580.json"]),a580=JSON.parse(f["authority/accepted580_review.json"]),a581=JSON.parse(f["authority/accepted581_review.json"]),n581=JSON.parse(f["authority/accepted581_new_original_pass.json"]);
 ck("fixed subject SHA256",hash(src)==="080716d1e588ad46b552a4ae652f5c1652c681c135e9fd543c383ef2443716e2");
 ck("fixed subject UTF8/Git",size(src)===9783&&blob(src)==="3b25b0a33719136423d6d2ca1c527ff843f3d5ec");
 ck("all37 author files",Object.keys(f).length===37&&b.rows.length===37&&new Set(b.rows.map(x=>x.path)).size===37);
 ck("actual current commit",input.commits.current.sha===b.commit&&b.commit==="d8113fa1eed9e7b050a882727532bcfed54432c8");
 ck("actual current tree",input.commits.current.tree===b.tree&&b.tree==="9919d02af784404b49c6bc930da49de88c1a49ef");
 ck("actual sole parent preserves terminal control",eq(input.commits.current.parents,[b.sole_parent])&&b.sole_parent===input.commits.terminal.sha);
 ck("terminal control sole parent preserves small control",eq(input.commits.terminal.parents,[input.commits.small.sha]));
 ck("current exact37 added-only delta",input.commits.current.files.length===37&&input.commits.current.files.every(x=>x.status==="added"&&x.filename.startsWith(b.prefix+"/")));
 let total=0;
 for(const r of b.rows){
  const t=f[r.path],a=input.commits.current.files.find(x=>x.filename===b.prefix+"/"+r.path);
  ck("author exact full content/"+r.path,typeof t==="string"&&hash(t)===r.sha256&&size(t)===r.bytes&&blob(t)===r.git_blob);
  ck("actual current path/"+r.path,!!a&&a.sha===r.git_blob);total+=size(t);
 }
 ck("all529132 original bytes",total===529132&&total===b.total_bytes);
 ck("manifest excludes only itself",eq(man.inventory_excludes,["manifest.json"])&&man.files.length===36);
 for(const r of man.files)ck("manifest content/"+r.path,hash(f[r.path])===r.sha256&&size(f[r.path])===r.bytes);
 ck("source registry/manifest exact",reg.source_sha256===hash(src)&&man.source.sha256===hash(src)&&man.source.bytes===size(src)&&man.source.git_blob===blob(src));
 const imports=Array.from(src.matchAll(/^import\s+(\S+)$/gm),x=>x[1]);
 ck("exact two direct imports",eq(imports,["P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeSecondNineSources","P196.UniformCapAccounting.Charge"]));
 const audit=Array.from(src.matchAll(/^#print axioms ([A-Za-z0-9_]+)$/gm),x=>"UniformCapLeftTailDynamics.PhaseThirtyTwoNineSources."+x[1]);
 ck("five exact public audits",audit.length===5&&eq(audit,reg.endpoints)&&eq(audit,man.endpoints));
 ck("all eight complete theorem headers",Object.keys(headers).length===8);
 for(const [name,r] of Object.entries(headers)){
  const short=name.split(".").at(-1),m=new RegExp("^(?:private )?theorem "+short+"\\b","m").exec(src),head=m?src.slice(m.index,src.indexOf(":=",m.index)+2):null;
  ck("whole theorem header/"+short,head===r.header&&m.index===r.start);
 }
 for(const t of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])ck("fixed source option/"+t,src.split(t).length===2);
 ck("bounded/charge namespace opens",src.includes("open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge")&&src.includes("open N76UniformCapAccounting Agent2Exterior"));
 const noComments=src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no holes/custom axioms/unsafe or native evaluator",!/\b(sorry|admit|axiom|unsafe|native_decide)\b|#eval/.test(noComments));
 ck("exact580 authority count",core.accepted_count===580&&core.pairs.length===580&&new Set(core.pairs.map(x=>x.module)).size===580);
 ck("exact580 authority hash",hash(f["authority/core580.json"])===deps.historical_core_sha256&&deps.historical_core_count===580);
 ck("adopted580 evidence-only review",a580.status==="PASS_ORIGINAL_EVIDENCE_ONLY"&&a580.accepted_count===580&&a580.outputs["core580.json"].sha256===hash(f["authority/core580.json"]));
 ck("adopted581 one original authority",a581.status==="PASS_ORIGINAL_EVIDENCE_ONLY"&&a581.adopted_prior_count===580&&a581.accepted_count===581&&a581.actual_execution_core_sha256===hash(f["authority/core580.json"]));
 ck("adopted581 exact new evidence",hash(f["authority/accepted581_new_original_pass.json"])===deps.newer_original_authority_sha256&&a581.outputs["new_original_pass.json"].sha256===deps.newer_original_authority_sha256);
 ck("actual581 two audited endpoints retained",n581.status==="PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_2_IN_MODULE_AXIOM_AUDITS"&&Object.keys(n581.axioms).length===2&&n581.accepted_context.accepted_compilations===0&&n581.accepted_context.accepted_replays===0);
 ck("no current accepted catalog reconstruction",deps.current_catalog_not_reconstructed===true);
 ck("fourteen accepted source snapshots",deps.tuples.length===14);
 for(const r of deps.tuples){
  const t=f[r.source_path],actualImports=Array.from(t.matchAll(/^import\s+(\S+)$/gm),x=>x[1]);
  ck("supplier exact source/"+r.module,hash(t)===r.source_sha256&&size(t)===r.source_bytes&&blob(t)===r.git_blob);
  ck("supplier exact imports/"+r.module,eq(actualImports,r.imports));
  const tuple={module:r.module,imports:r.imports,source_sha256:r.source_sha256,object_sha256:r.object_sha256};
  if(r.module===n581.module)ck("accepted581 exact successful tuple",r.source_sha256===n581.source_sha256&&r.object_sha256===n581.object_sha256&&r.original_receipt_sha256===n581.receipt_sha256&&eq(actualImports,r.imports));
  else ck("accepted580 exact tuple/"+r.module,eq(core.pairs.find(x=>x.module===r.module),tuple));
 }

 ck("all ten full supplier API headers",api.length===10);
 for(const a of api)ck("supplier declaration header/"+a.name,f[a.path].includes(a.header)&&hash(a.header)===a.header_sha256&&hash(f[a.path])===a.source_sha256);
 ck("all twelve full definition snapshots",input.full_definitions.length===12&&input.full_definitions.every(x=>typeof x.full_text==="string"&&f[x.path].includes(x.full_text)));
 const target=f["support/RootEightBackwardArithmetic.lean"];
 ck("private target full two-arm domain",target.includes("(hx : x≤18) (hk : k≤1) (hd : d≤8)")&&target.includes("(h : (x+k)/10+x%10=d ∨ (x+k)/10+(x+1)%10=d+1)")&&target.includes("x=d ∨ x=d+9 := by"));
 ck("current private inverse uses correct arm and actual carry",src.includes("phase30_digit_preimage u r 8 hu18 hr (by decide)")&&src.includes("(Or.inr (by omega))")&&src.includes("let r := exitCarry R.reverse 0"));
 ck("accepted macro defining tuple",eq(core.pairs.find(x=>x.module===mac.digit_preimage_macro.defining_module),mac.digit_preimage_macro.defining_module_tuple));
 ck("accepted transitive macro path exists",input.macro_import_path?.length>1&&input.macro_import_path[0]===n581.module&&input.macro_import_path.at(-1)===mac.digit_preimage_macro.defining_module);
 ck("accepted full caller confirms d8 macro interface",f["overlap/RootEightPhaseThirtyOneTerminalEdges.lean"].includes("phase30_digit_preimage (U.getLastD 0) (exitCarry U.dropLast 1) 8"));
 ck("reverse macro exact defining source",f[mac.reverse_digits_macro.source_path].includes(mac.reverse_digits_macro.text));
 ck("reverse macro exact private target",f["support/RootEightPhaseFifteenTwelveOneSecond.lean"].includes(api.find(x=>x.name.endsWith(".reverse_digits_cons")).header));
 ck("generic charge transitive API path",input.charge_import_path?.[0]==="P196.UniformCapAccounting.Charge"&&input.charge_import_path.at(-1)==="P196.Drafts.D20261015Agent2ComplementarySearchAlternatingCharge.AlternatingCharge");
 ck("natCast_add accepted source usage",f["support/CarrySeparation.lean"].includes("Int.natCast_add")&&f["support/NeutralRunInverse.lean"].includes("Int.natCast_add"));
 ck("natCast_add pinned4.19 standard declaration",input.lean_library["src/Init/Data/Int/Lemmas.lean"].text.includes("protected theorem natCast_add (a b : Nat)"));
 const controls=[
  {path:"controls/RootEightPhaseThirtyFiveZeroResidualControl.lean.txt",binding:"controls/small_control_publication_binding.json",commit:input.commits.small,K:[9,12,16,16],charge:5},
  {path:"controls/RootEightPhaseThirtyFiveZeroTerminalControl.lean.txt",binding:"controls/terminal_control_publication_binding.json",commit:input.commits.terminal,K:[9,12,11,16,16],charge:0}
 ];
 for(const c of controls){
  const t=f[c.path],cb=JSON.parse(f[c.binding]),actual=c.commit.files.find(x=>x.filename===cb.prefix+"/"+c.path.split("/").at(-1).replace(/\.txt$/,""));
  ck("original control identity/"+c.path,hash(t)===cb.source.sha256&&size(t)===cb.source.bytes&&blob(t)===cb.source.git_blob);
  ck("original control actual commit/path/"+c.path,c.commit.sha===cb.commit&&c.commit.tree===cb.tree&&!!actual&&actual.sha===cb.source.git_blob&&actual.status==="added");
  const match=/^abbrev K : List Nat := (\[[^\n]+\])$/m.exec(t),K=match?JSON.parse(match[1]):null;
  ck("original literal K/"+c.path,eq(K,c.K));
  const sum=K.reduce((n,x,i)=>n+(i%2===0?x:-x),0),charge=((sum+8*(K.length%2===0?1:-1))%11+11)%11;
  ck("two literal-only charge calculations/"+c.path,charge===c.charge&&charge!==1,{alternatingSum:sum,length:K.length,charge_mod11:charge});
 }
 const corr=JSON.parse(f["history/metadata_pin_correction.json"]);
 ck("historical metadata correction exact inverse",f["history/validate_source_data_wrong_control_pin.js.txt"].replace(corr.old_literal,corr.current_literal)===f["validate_source_data.js"]&&corr.lean_source_changed===false&&corr.native_execution===false);
 ck("historical metadata failure kept",JSON.parse(f["history/first_metadata_validation.json"]).status!=="PASS_SOURCE_TEXT_HASH_AND_API");
 for(const s of [
  "have hkeep := hwhole",
  "(P : List Nat) (hrow12 : Q 12=P++[2])",
  "(hthird9 : (Q 33).tail.tail.headD 0=9)",
  "phase32AfterSecond R u ((u+1)/10)=A++[16]",
  "R=N152CarrySeparation.NeutralRunInverse.aligned T 0 0",
  "exitCarry T 0=0 ∧ NineSourceRows s x (exitCarry T.reverse 0) u",
  "refine ⟨hkeep,s,S,M,A,hs,?_,h32,h33joined,hraw,hcharge⟩",
  "rw [hMform,phase32_after_cons] at hwhole",
  "rw [hMp,hpad] at hcell"
 ])ck("reviewed literal same-word transport/"+s,src.includes(s));
 ck("source-only/no wholeJ0 claim",JSON.parse(f["scope_and_claims.json"]).whole_J0_exclusion_claimed===false&&reg.status==="SOURCE_ONLY_NATIVE_PENDING"&&man.status==="SOURCE_ONLY_NATIVE_PENDING");
 ck("no native or assessment by reviewer",input.scope.compiler_calls===0&&input.scope.checker_calls===0&&input.scope.object_reads===0&&input.scope.archive_reads===0&&input.scope.proof_replays===0&&input.scope.acceptance_assessments===0);

 ck("fresh full private-macro definition exact",hash(input.macro_defining_source.text)===mac.digit_preimage_macro.defining_module_tuple.source_sha256&&size(input.macro_defining_source.text)===7256&&blob(input.macro_defining_source.text)==="fe31de7a02005177175021021049b05e1681a218");
 ck("fresh full defining text contains exact macro",input.macro_defining_source.text.includes(mac.digit_preimage_macro.text));
 ck("fresh defining module exact imports",eq(Array.from(input.macro_defining_source.text.matchAll(/^import\s+(\S+)$/gm),x=>x[1]),mac.digit_preimage_macro.defining_module_tuple.imports));
 ck("fresh defining source actual immutable path",input.macro_defining_publication.sha==="546755d37e93c8f163d4efd6ed3ca7847eff0e8d"&&input.macro_defining_publication.entry.sha===input.macro_defining_source.git_blob&&input.macro_defining_publication.entry.filename==="research/checkpoints/ffba-left-tail-verified52/phase23-seventeen-carry-rows-source-20261224/support/RootEightPhaseTwentyEightPhysical.lean");
 ck("author historical serialization disclosure unchanged",mac.digit_preimage_macro.full_defining_source_serialized===false);
 ck("terminal-control added-only historical delta",input.commits.terminal.files.length===27&&input.commits.terminal.files.every(x=>x.status==="added"&&x.filename.startsWith("research/checkpoints/ffba-left-tail-verified52/phase35-zero-terminal-control-source-20261223/")));
 ck("small-control added-only historical delta",input.commits.small.files.length===25&&input.commits.small.files.every(x=>x.status==="added"&&x.filename.startsWith("research/checkpoints/ffba-left-tail-verified52/phase35-zero-residual-control-source-20261223/")));

 return{schema:"p196-independent-source-data-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,subject_sha256:hash(src)};
}