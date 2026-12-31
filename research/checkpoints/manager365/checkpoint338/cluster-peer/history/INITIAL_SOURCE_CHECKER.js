function inspectClusterSource(H,S,P,I) {
 const checks=[], norm=s=>P.mask(s).replace(/\s+/g," ").replace(/\s*([(){}\[\]])\s*/g,"$1").trim();
 const eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(a)===JSON.stringify(b),actual:a,expected:b});
 const yes=(name,x)=>checks.push({name,pass:!!x});
 const ds=S.scan(I.CLUSTER),D=Object.fromEntries(ds.map(d=>[d.name,d]));
 const own=ds.filter(d=>!d.private);
 eq("selected source identity",H.ident(I.CLUSTER),{bytes:21786,sha256:"2006bc394f3ae65cf52a14c61c867a55bfd0802edc0f74a5f0305ec12c80a186",git_blob:"fa7e30ef7d5e63eaac04edcb6a86cb0435a3ffbc"});
 eq("direct imports",I.CLUSTER.match(/^import .+$/gm),[
 "import P196.Direct196Nongrowth.TwoEntryBothReversedOneFourExit",
 "import P196.Direct196Nongrowth.TwoEntryH11RejoinTransport",
 "import P196.Direct196Nongrowth.TwoEntryReversedHSixExit",
 "import P196.Direct196Nongrowth.TwoEntryBothReversedFourRejoin"]);
 eq("only selected options",I.CLUSTER.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
 eq("public inventory",own.map(d=>[d.name,d.kind,d.arity]),[
 ["UniformEndpointAt","def",7],["ClusterStateAt","def",9],["ClusterLowAt","def",9],
 ["ClusterDirectFlatAt","def",9],["ClusterTerminalAt","def",10],["ClusterEdgeAt","def",11],
 ["ClusterTrace","def",12],["ClusterResolutionData","def",10],
 ["cluster_macro_step","theorem",22],["cluster_to_classified_terminal","theorem",22]]);
 eq("private inventory",ds.filter(d=>d.private).map(d=>[d.name,d.kind,d.arity]),[["select_uniform_endpoint","theorem",7]]);
 eq("source axiom request order",[...I.CLUSTER.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),own.map(d=>d.qualified));
 yes("no admitted or native proof",!/\b(?:axiom|sorry|admit|native_decide|unsafe|run_tac|elab)\b/.test(P.mask(I.CLUSTER)));
 yes("no unavailable tactic or minimum",!/\bby_contra\b|\bNat\.find\b/.test(P.mask(I.CLUSTER)));
 yes("no new actual orbit or predecessor selector",!/\bCanonical\b|\borbit\b|previous_columns|canonical_step_digits|FirstGReturn|PostReturn|growing_first_low_exit_by_center/.test(P.mask(I.CLUSTER)));
 yes("no old phase reentry assertion",!/\bTenCarryPhaseAt\b/.test(P.mask(I.CLUSTER)));
 const args=["W","P","q","h","p","g","u","v","i","j","ctx","hu","hv","cu","cv","uv","vq","limit","room","state","exited","before"];
 for(const n of ["cluster_macro_step","cluster_to_classified_terminal"])eq("original ordered 22 "+n,D[n].args,args);
 eq("two public caller binders literal",D.cluster_macro_step.binders,D.cluster_to_classified_terminal.binders);
 const edge=D.ClusterEdgeAt.body,trace=D.ClusterTrace.body,result=D.ClusterResolutionData.body;
 yes("strict edge bound stored first",/^i < t ∧ t ≤ j ∧/.test(edge));
 const originals=[
 "ClusterStateAt W P q h p g u v i","SameGrowingCoupledContext W P q h p g",
 "Admissible W u","Admissible W v","carry u W = 0","carry v W = 0",
 "(∀ s, s < W → nextColumns u W s = v s)","(∀ s, s < W → nextColumns v W s = q s)",
 "i ≤ j","j < W","GrowingCoupledLowExit W P q h p g j",
 "(∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s)"
 ];
 yes("complete original frame precedes trace",norm(result).startsWith(norm(originals.join(" ∧ ")+" ∧")));
 yes("positive finite certificate bound",norm(result).includes(norm("∃ count path, 0 < count ∧ count ≤ j - i ∧")));
 yes("whole typed path retained",norm(trace)===norm("path 0 = i ∧ ∀ n, n < count → ClusterStateAt W P q h p g u v (path n) ∧ ClusterEdgeAt W P q h p g u v (path n) (path (n + 1)) j"));
 yes("classified low terminal",norm(D.ClusterTerminalAt.body).includes(norm("t = j ∧ GrowingCoupledLowExit W P q h p g t ∧ ClusterLowAt W P q h p g u v t")));
 eq("complete direct-flat state",norm(D.ClusterDirectFlatAt.body),norm("H4NineAt W P q h p g u v t 8 9 9 0 1 0 1 ∧ FlatNineAt P h p g t"));
 yes("direct-flat strict endpoint",norm(D.ClusterTerminalAt.body).includes(norm("t < j ∧ ClusterDirectFlatAt W P q h p g u v t")));
 const callOwners={
 reversed_h_to_existing_exit:"RH",h_four_departure_transport:"H4",h_six_departure_to_same_exit:"H_SIX",
 reversed_p_to_existing_exit:"RP",reversed_p_departure_step:"HIGH_STEP",h11_rejoin_to_existing_exit:"H11",
 reversed_p_high_nine_step:"HIGH_NINE",both_reversed_to_existing_exit:"BOTH",
 one_four_to_existing_exit:"ONE_FOUR",h4_rejoin_to_existing_exit:"H4_NEW"};
 const macro=D.cluster_macro_step.body;
 for(const[n,k]of Object.entries(callOwners)){
  const d=S.scan(I[k]).find(d=>d.name===n);
  yes("exact macro owner exists "+n,!!d);
  eq("single existing macro call "+n,[...macro.matchAll(new RegExp("\\b"+n+"\\b","g"))].length,1);
  if(d)eq("macro ordered input words "+n,d.args.slice(0,10),["W","P","q","h","p","g","u","v",k==="H4"||k==="H_SIX"?"s":"i","j"]);
 }
 eq("selected old transport witnesses",macro.split("select_uniform_endpoint").length-1,5);
 eq("already-returned rejoin witnesses",macro.split("transported.2.2").length-1,2);
 yes("H11 returned data retained",edge.includes("H11RejoinData W P q h p g u v i j"));
 yes("new H4 returned data retained",edge.includes("BothReversedFourRejoinData W P q h p g u v i j"));
 yes("H11 selected RH count retained",norm(edge).includes(norm("ReversedHExitData W P q h p g u v (i + 2) j ∧ UniformEndpointAt")));
 yes("new H4 selected RP count retained",norm(edge).includes(norm("ReversedPExitData W P q h p g u v (i + 2) j ∧ UniformEndpointAt")));
 for(const n of ["ReversedHExitData","H4TransportData","H6FollowingAt","ReversedPExitData","ReversedPHighStepData","H11RejoinData","BothReversedExitData","OneFourExitData","BothReversedFourRejoinData"])yes("complete edge record "+n,edge.includes(n));
 const select=D.select_uniform_endpoint.body;
 yes("original count destructured once",select.includes("rcases old with ⟨count, positive, bound, savedWalk, lastStep, outcome⟩"));
 yes("same count and full fields returned",select.includes("⟨count, positive, bound, savedWalk, lastStep, outcome, rfl⟩"));
 yes("uniform endpoint full last step",D.UniformEndpointAt.body.includes("step (i + count - 1) j"));
 yes("uniform endpoint same count equality",D.UniformEndpointAt.body.includes("t = i + count"));
 const proof=D.cluster_to_classified_terminal.body;
 yes("bounded Nat induction",proof.includes("intro fuel\n    induction fuel with"));
 yes("same global j in local invariant",proof.includes("have seek : ∀ fuel start, start ≤ j → j - start ≤ fuel"));
 yes("strict progress before recursion",proof.indexOf("have advance := edge.1")<proof.indexOf("ih t (by omega) (by omega)"));
 yes("recursive before is restricted original",proof.includes("exact beforeStart x (by omega) hi"));
 yes("same exit in macro calls",proof.split("startLimit room current exited beforeStart").length-1===2);
 yes("terminal nonempty path",proof.includes("refine ⟨1, path, by decide, by omega, ?_, ?_⟩"));
 yes("continued path prepended",proof.includes("let extended : Nat → Nat\n          | 0 => start\n          | n + 1 => path n"));
 yes("first endpoint uses existing path origin",proof.includes("rw [walk.1]\n            exact ⟨current, edge⟩"));
 yes("all later typed edges reused",proof.includes("exact walk.2 n (by omega)"));
 yes("same recursive terminal",proof.includes("change ClusterTerminalAt W P q h p g u v (path count) j\n          exact terminal"));
 yes("whole input frame returned first",proof.includes("refine ⟨state, ctx, hu, hv, cu, cv, uv, vq, limit, room, exited, before, ?_⟩"));
 yes("initial exact distance budget",proof.includes("exact seek (j - i) i limit (Nat.le_refl (j - i)) state before"));
 const failed=checks.filter(c=>!c.pass);
 return {schema:"p196.independent.cluster.source-inspection.v1",status:failed.length?"FINDINGS":"PASS_SOURCE_INSPECTION_ONLY_UNCOMPILED",checks,total:checks.length,passed:checks.length-failed.length,failed,execution:{native:0,host:0,provider:0,ref:0,enumeration:0}};
}