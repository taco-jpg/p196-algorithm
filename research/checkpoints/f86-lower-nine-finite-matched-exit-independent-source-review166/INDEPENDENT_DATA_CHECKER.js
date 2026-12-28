function decls(t){const ms=[...t.matchAll(/^(?:(private|protected|noncomputable)\s+)?(theorem|lemma|abbrev|def|example)\s*([A-Za-z_][A-Za-z0-9_'.]*)?/gm)];return ms.map((m,i)=>{let end=ms[i+1]?.index??t.length;const other=t.slice(m.index,end).search(/^(?:#print|end\s|namespace\s)/m);if(other>=0)end=m.index+other;const raw=t.slice(m.index,end);return{kind:m[2],name:m[2]==="example"?"example":m[3],start:m.index,end,text:raw,header:raw.split(":=")[0].trimEnd(),body:raw.slice(raw.indexOf(":=")+2).trim()};});}
function binderNames(h){const m=h.match(/^(?:private\s+)?theorem\s+\S+/);if(!m)throw Error("theorem header");let p=m[0].length,out=[];while(p<h.length){while(/\s/.test(h[p])&&p<h.length)p++;if(h[p]!== "(")break;let depth=0,start=p;do{if(h[p]==="(")depth++;if(h[p]===")")depth--;p++;}while(depth&&p<h.length);const inner=h.slice(start+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("binder colon");out.push(...inner.slice(0,colon).trim().split(/\s+/));}return out;}
function reviewLowerNineFiniteExit(files,H){
  const records=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function check(id,ok,details={}){records.push({id,status:ok?"PASS":"FAIL",details});}
  function json(p){return JSON.parse(files[p]);}
  function count(t,part){return t.split(part).length-1;}
  function parts(d){const cut=d.header.indexOf(" :\n");if(cut<0)throw Error("missing result separator: "+d.name);return{telescope:d.header.slice(d.header.indexOf("\n"),cut),result:d.header.slice(cut+3).trim()};}
  function exactFP(id,text,fp){const actual=H.fingerprint(text);check(id,eq(actual,fp),{actual,expected:fp});}
  function trimWrap(t){t=t.trim();while(t[0]==="("){let n=0,end=-1;for(let i=0;i<t.length;i++){if(t[i]==="(")n++;if(t[i]===")")n--;if(n===0){end=i;break;}}if(end!==t.length-1)break;t=t.slice(1,-1).trim();}return t;}
  function splitTop(t,token){t=trimWrap(t);let n=0;for(let i=0;i<t.length;i++){if(t[i]==="(")n++;else if(t[i]===")")n--;else if(n===0&&t.startsWith(token,i))return[t.slice(0,i).trim(),t.slice(i+token.length).trim()];}throw Error("top-level token missing "+token);}
  function project(t,path){for(const p of path)t=splitTop(t,"∧")[p-1];return trimWrap(t);}
  function expand(t){return t.replace(/\bLowerMismatch A V ([ijk])\b/g,(_,x)=>"(A "+x+" = 9 ∧ carry A ("+x+" + 1) = 1 ∧ carry A (V - "+x+") = 0)").replace(/\bMatched A V j base\b/g,"(A j = base + 9 * carry A (V - j) ∧ carry A (j + 1) = carry A (V - j))").replace(/\bLowerMismatch A V (36|37)\b/g,(_,x)=>"(A "+x+" = 9 ∧ carry A ("+x+" + 1) = 1 ∧ carry A (V - "+x+") = 0)");}
  const E=json("evidence/IMMUTABLE_BINDINGS.json"),M=json("candidate/SOURCE_CONSTRUCTION.json"),C=json("candidate/PRENATIVE_CORRECTION.json");
  const source=files["candidate/LowerNineFiniteMatchedExit.lean"],audit=files["candidate/LowerNineFiniteMatchedExitAudit.lean"],oldSource=files["superseded/LowerNineFiniteMatchedExit.lean"],oldAudit=files["superseded/LowerNineFiniteMatchedExitAudit.lean"];
  const S=decls(source),A=decls(audit),OS=decls(oldSource),P=decls(files["parent/LowerNineReflectedZeroExclusion.lean"]),PA=decls(files["parent/LowerNineReflectedZeroExclusionAudit.lean"]);
  const publics=S.filter(d=>!d.text.startsWith("private ")),actual=publics[2],parent=P.at(-1),literal=A.at(-1),parentLiteral=PA.at(-1);
  for(const [name,fp] of Object.entries(E.manifest))exactFP("current.whole."+name,files["candidate/"+name],fp);
  check("current.raw_identity",E.raw.sha===E.candidate.commit&&E.raw.tree.sha===E.candidate.tree);
  check("current.raw_sole_parent",eq(E.raw.parents.map(x=>x.sha),[E.candidate.parent]));
  check("current.actual_exact_six_additions",E.delta.files.length===6&&E.delta.files.every(x=>x.status==="added"&&x.filename.startsWith(E.candidate.root+"/")&&E.manifest[x.filename.slice(E.candidate.root.length+1)]?.git_blob_sha1===x.sha));
  check("current.packet_tree",H.buildGitTree(Object.entries(E.manifest).map(([path,fp])=>({path,...fp})),H).sha===E.candidate.packet_tree);
  exactFP("current.author_whole_sidecar",files["evidence/AUTHOR_SOURCE_READBACK.json"],E.side_fp);
  const side=json("evidence/AUTHOR_SOURCE_READBACK.json");
  check("current.author_sidecar_candidate",side.commit===E.candidate.commit&&side.tree===E.candidate.tree&&side.root===E.candidate.root&&side.verified===true&&side.whole_files===6);
  check("current.author_sidecar_raw",E.side_raw.sha===E.author_readback.commit&&E.side_raw.tree.sha===E.author_readback.tree&&eq(E.side_raw.parents.map(x=>x.sha),[E.candidate.commit]));
  check("current.author_sidecar_exact_addition",E.side_delta.files.length===1&&E.side_delta.files[0].status==="added"&&E.side_delta.files[0].filename===E.author_readback.root+"/SOURCE_READBACK.json"&&E.side_delta.files[0].sha===E.side_fp.git_blob_sha1);
  exactFP("source.metadata_binding",source,M.source);exactFP("audit.metadata_binding",audit,M.audit);
  check("status.source_only",M.status==="SOURCE_ONLY_UNCOMPILED"&&M.native_executions===0&&M.P196==="UNDECIDED");
  check("status.no_new_actual_premise",M.new_actual_public_premises===0);
  check("status.guard_and_uncomposed_original17",M.new_explicit_returned_guard==="Q U L 0 != 8"&&M.original17_can_supply_Q0_11==="Not yet composed in this packet");
  check("status.base_zero_allowed",M.base_zero_still_allowed===true);
  check("correction.historical_candidate",C.superseded_source===E.superseded_candidate.commit&&C.superseded_readback===E.superseded_readback.commit&&C.disabled_prior_preparation===E.candidate.parent);
  check("correction.no_prior_execution",C.prior_source_native_executions===0&&C.prior_native_controls_disabled===true);
  check("correction.two_sites",C.changes.length===2);
  check("correction.source_unique_forward",count(oldSource,C.changes[1].before)===1&&oldSource.replace(C.changes[1].before,C.changes[1].after)===source);
  check("correction.source_unique_inverse",count(source,C.changes[1].after)===1&&source.replace(C.changes[1].after,C.changes[1].before)===oldSource);
  const missing="(A j = base ∧ carry A (j + 1) = carry A (V - j))",full="(A j = base + 9 * carry A (V - j) ∧ carry A (j + 1) = carry A (V - j))";
  check("correction.audit_two_occurrences",count(oldAudit,missing)===2&&count(audit,full)===2);
  check("correction.audit_full_forward",oldAudit.replaceAll(missing,full)===audit);
  check("correction.audit_full_inverse",audit.replaceAll(full,missing)===oldAudit);
  check("correction.builder_two_sites",files["superseded/BUILD_SOURCE.py"].replace(C.changes[0].before,C.changes[0].after).replace(C.changes[1].before,C.changes[1].after)===files["candidate/BUILD_SOURCE.py"]);
  check("correction.entire_generic_draft_exact",files["candidate/LowerNineFiniteDraft.lean"]===files["superseded/LowerNineFiniteDraft.lean"]);
  check("source.declaration_scope",S.length===6&&publics.length===3&&eq(publics.map(x=>x.name),M.public_names));
  check("audit.three_complete_literal_theorems",A.length===3&&eq(A.map(x=>x.name),M.public_names.map(n=>"literal_"+n)));
  for(let i=0;i<S.length;i++)check("correction.header_exact."+S[i].name,S[i].header===OS[i].header);
  for(let i=0;i<5;i++)check("correction.complete_unchanged_declaration."+S[i].name,S[i].text===OS[i].text);
  check("correction.import_prefix_exact",source.slice(0,S[0].start)===oldSource.slice(0,OS[0].start));
  check("source.sole_parent_import",eq(source.split("\n").filter(x=>x.startsWith("import ")),["import LowerNineReflectedZeroExclusion"]));
  for(const [kind,t] of [["source",source],["audit",audit]])check(kind+".no_placeholder_or_extra_axiom",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(t));
  const expectedArgs=[11,27,51];for(let i=0;i<3;i++){
    check("interface.arguments."+publics[i].name,binderNames(publics[i].header).length===expectedArgs[i]);
    check("interface.literal_arguments."+publics[i].name,binderNames(A[i].header).length===expectedArgs[i]);
  }
  check("interface.metadata_generic_arguments",eq(publics.slice(0,2).map(d=>binderNames(d.header)),M.generic_arguments));
  check("interface.metadata_actual_arguments",eq(binderNames(actual.header),M.actual_arguments)&&M.actual_argument_count===51);
  check("interface.actual_parent_source_telescope",parts(actual).telescope===parts(parent).telescope);
  check("interface.actual_parent_literal_telescope",parts(literal).telescope===parts(parentLiteral).telescope);
  exactFP("interface.complete_parent_source_result",parts(parent).result,M.complete_source_parent_retained);
  exactFP("interface.complete_parent_literal_result",parts(parentLiteral).result,M.complete_literal_parent_retained);
  const sourcePrefix="("+parts(parent).result+") ∧",auditPrefix="("+parts(parentLiteral).result+") ∧";
  check("interface.full_parent_source_retained",parts(actual).result.startsWith(sourcePrefix));
  check("interface.full_parent_literal_retained",parts(literal).result.startsWith(auditPrefix));
  const newTail=parts(actual).result.slice(sourcePrefix.length),literalTail=parts(literal).result.slice(auditPrefix.length);
  check("interface.new_tail_fully_expanded",expand(newTail)===literalTail);
  check("interface.head_literal_exact",A[0].header.replace("literal_","")===publics[0].header);
  check("interface.finite_literal_exact",A[1].header.replace("literal_","")===expand(publics[1].header));
  check("interface.actual_returned_head_guard",newTail.trim().startsWith("(Q U L 0 ≠ 8 →")&&!parts(actual).telescope.includes("Q U L 0"));
  check("interface.no_new_actual_binders",eq(binderNames(actual.header),binderNames(parent.header)));
  check("interface.parent_51_application_exact",actual.body.includes("LowerNineReflectedZeroExclusion."+parent.name+" "+M.actual_arguments.join(" ")));
  check("interface.literal_51_application_exact",literal.body.includes(actual.name+" "+M.actual_arguments.join(" ")));
  check("interface.parent_join_exact",actual.body.includes("refine ⟨previous,?_⟩"));
  const nine=files["reference/NineMatchedAncestorPorts.lean"],phase=files["reference/ActualAncestorPhaseClosure.lean"];
  check("definition.Matched_exact",nine.includes("def Matched (A : Nat → Nat) (V i base : Nat) : Prop :=\n  A i = base + 9 * carry A (V - i) ∧\n  carry A (i + 1) = carry A (V - i)"));
  check("definition.LowerMismatch_exact",phase.includes("def LowerMismatch (A : Nat → Nat) (V i : Nat) : Prop :=\n  A i = 9 ∧ carry A (i + 1) = 1 ∧ carry A (V - i) = 0"));
  const parentReport=json("parent/LEAN_VERIFICATION.json"),pc=json("parent/CHECKED_COMPONENT.json"),pr=json("parent/SOURCE_READBACK.json");
  for(const [label,path,binding] of [["source","parent/LowerNineReflectedZeroExclusion.lean",E.parent_source_binding],["audit","parent/LowerNineReflectedZeroExclusionAudit.lean",E.parent_audit_binding]]){
    const fp=H.fingerprint(files[path]);check("parent.whole_"+label+"_actual_git",fp.git_blob_sha1===binding.git_blob_sha1&&E.parent_checked_delta.files.some(f=>f.filename===binding.path&&f.sha===fp.git_blob_sha1));
    check("parent.report_"+label+"_binding",eq(fp,parentReport.sources[label].binding));
  }
  check("parent.checked_authority",M.parent_checked===E.parent_source_binding.commit&&M.parent_checked===E.parent_audit_binding.commit&&M.parent_readback===E.parent_complete_readback.commit);
  exactFP("parent.checked_component_whole",files["parent/CHECKED_COMPONENT.json"],{bytes:E.parent_checked_component.bytes,sha256:E.parent_checked_component.sha256,git_blob_sha1:E.parent_checked_component.git_blob_sha1,mode:E.parent_checked_component.mode});
  exactFP("parent.complete_readback_whole",files["parent/SOURCE_READBACK.json"],{bytes:E.parent_complete_readback.bytes,sha256:E.parent_complete_readback.sha256,git_blob_sha1:E.parent_complete_readback.git_blob_sha1,mode:E.parent_complete_readback.mode});
  check("parent.report_actual_git_identity",E.parent_checked_delta.files.some(f=>f.filename.endsWith("/LEAN_VERIFICATION.json")&&f.sha===H.fingerprint(files["parent/LEAN_VERIFICATION.json"]).git_blob_sha1));
  check("parent.checked_status_reused",pc.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT"&&parentReport.status===pc.status&&pr.verified===true&&pr.commit===M.parent_checked);
  check("parent.object_receipt_join",eq(pc.object,parentReport.components.LowerNineReflectedZeroExclusion.object)&&pc.accepted_parent_stages_rerun===0);
  check("parent.source_only_current_distinction",pc.full_original196_endpoint_compiled===false&&pc.canonical_pool_admission===false&&M.native_executions===0);
  const interior=project(parts(parent).result,[1,1,2]);let applied=interior;for(let n=0;n<5;n++)applied=splitTop(applied,"→")[1];const branch=project(applied,[2,2]);
  check("actual.projection_room37",trimWrap(applied).startsWith("37 < V ∧"));
  check("actual.projection_lower36",branch.startsWith("LowerMismatch A V 36 →"));
  check("actual.projection_matched_bound",branch.includes("1 ≤ base ∧ base ≤ 8 ∧ Matched A V 37 base"));
  check("actual.projection_continuing_ports",branch.includes("LowerMismatch A V 37 ∧ P 37 = 9 ∧ (U 37 = 10 ∨ U 37 = 11) ∧\n      carry P 38 = 0"));
  check("actual.precise_projection_application",actual.body.includes("previous.1.1.2 pTen qEleven uSixteen qTen zero")&&actual.body.includes("interior.2.2 lower36"));
  check("actual.reflected_zero_normalization",actual.body.includes("have backZero := lower37.2.2\n    rw [backZero,Nat.mul_zero,Nat.add_zero] at baseEq\n    have nine := lower37.1\n    omega"));
  check("actual.exact_generic_at37",actual.body.includes("same_lower_nine_has_finite_matched_exit A P U V W L 37\n      hA hP hU hT hR hWV hLW interior.1 hA0 hGrowA hGrowP hAP hPU\n      hcU hcT hcR headNotEight pNine low38 lower37"));
  const head=publics[0],loop=publics[1],body=loop.body;
  const headTokens=[
    "have uHigh : carry U (L - 1) = 0",
    "have uLow : carry U 1 = 0",
    "have tHead : T U L 0 = 2",
    "have tNext : T U L 1 ≤ 1",
    "have tHigh : carry (T U L) (L - 1) = 0",
    "have tLow : carry (T U L) 1 = 0",
    "have rHead : R U L 0 = 4",
    "have rNext : R U L 1 ≤ 3",
    "have rHigh : carry (R U L) (L - 1) = 0",
    "change Q U L 0 = _ at e"];
  for(let i=0;i<headTokens.length;i++)check("head.complete_obligation."+String(i+1).padStart(2,"0"),head.body.includes(headTokens[i]));
  check("loop.measure_explicit",M.finite_descent_measure==="V-k"&&body.includes("∀ n, ∀ k, V - k = n")&&body.includes("induction n using Nat.strongRecOn with"));
  check("loop.same_outer_head_derived",body.includes("have pHead : P 0 = 10")&&body.includes("have uHead : U 0 = 1")&&body.includes("hAP 0")&&body.includes("hPU 0"));
  check("loop.two_checked_exports",body.includes("same_lower_nine_reflected_carry_one A P U V W L k")&&body.includes("same_lower_nine_low_zero_successor A P U V W L k"));
  check("loop.exact_three_way_supplier",body.includes("rcases next with terminal | matched | continuing"));
  check("loop.terminal_symmetry_index",body.includes("have reflect := hU.2.2.2.1 (k + 1)")&&body.includes("have index : L - 1 - (k + 1) = 1"));
  check("loop.terminal_head_guard_used",body.includes("hHead (one_zero_head_forces_eight U L hU hT hR")&&body.includes("hcU hcT hcR uHead firstZero"));
  check("loop.matched_return_all_ports",body.includes("⟨k + 1,base,by omega,by omega,bound,matchAt,pBase,uBase,backAt,")&&body.includes("using lowAfter"));
  check("loop.continuation_excludes_eighteen",body.includes("have nextBack := same_lower_nine_reflected_carry_one")&&body.includes("rcases values with ⟨uNine,_⟩ | ⟨_uEighteen,backZero⟩"));
  check("loop.strict_measure_decrease",body.includes("have smaller : V - (k + 1) < n := by omega")&&body.includes("ih (V - (k + 1)) smaller (k + 1) rfl room nextNine"));
  check("loop.preserves_every_lower_state",parts(loop).result.includes("(∀ k, i ≤ k → k < j → LowerMismatch A V k ∧ P k = 9 ∧\n        carry P (k + 1) = 0 ∧ carry P (W - k) = 1)"));
  check("loop.nine_only_strictly_after_start",parts(loop).result.includes("(∀ k, i < k → k < j → U k = 9)")&&!parts(loop).result.includes("i ≤ k → k < j → U k = 9"));
  check("loop.base_zero_retained",parts(loop).result.includes("base ≤ 8")&&!parts(loop).result.includes("1 ≤ base"));
  check("loop.exact_strict_rooms",parts(loop).result.includes("i < j ∧ j + 1 < V")&&parts(loop).result.includes("j + 3 < L"));
  check("loop.unchanged_witness_call",body.endsWith("exact loop (V-i) i rfl hi hCurrent hLow hLower"));
  check("supplier.successor_branch_signature",files["reference/UpperTenLowerNineSuccessor.lean"].includes("theorem same_lower_nine_low_zero_successor")&&files["reference/UpperTenLowerNineSuccessor.lean"].includes("i + 2 < V ∧ i + 4 < L"));
  check("supplier.reflected_carry_signature",files["parent/LowerNineReflectedZeroExclusion.lean"].includes("theorem same_lower_nine_reflected_carry_one")&&files["parent/LowerNineReflectedZeroExclusion.lean"].includes("carry P (W - i) = 1 := by"));
  return {schema:1,status:records.every(r=>r.status==="PASS")?"PASS":"FAIL",scope:"Current corrected source, complete public interfaces, exact parent retention, finite proof structure, and immutable joins only",checks:records.length,passed:records.filter(r=>r.status==="PASS").length,failed:records.filter(r=>r.status==="FAIL").length,native_executions:0,author_suite_reruns:0,historical_suite_reruns:0,records};
}
