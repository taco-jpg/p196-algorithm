function reviewTwoSixteenEleven(i,H,P,U){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),s=i.source.content,a=i.audit.content,cfg=i.config,ds=P(s),pub=ds.filter(x=>!x.private),api=i.api,ep=cfg.endpoint;
 const same=U.same,pinok=(x,y)=>x.bytes===y.bytes&&x.sha256===y.sha256&&x.git_blob===(y.git_blob||y.git_blob_sha1);
 for(const [role,rec,claim]of [["source",i.source,api.source_pin],["audit",i.audit,api.audit_pin]]){
  const pin=H(rec.content);add(role+" complete returned byte count",pin.bytes===rec.bytes&&pin.bytes===claim.bytes);
  add(role+" complete SHA256",pin.sha256===rec.sha256&&pin.sha256===claim.sha256);
  add(role+" complete Git blob",pin.git_blob===rec.git_blob&&pin.git_blob===claim.git_blob_sha1);
  add(role+" paired immutable origin",rec.commit===cfg.pair&&api[role+"_commit"]===cfg.pair);
  add(role+" actual paired metadata",i.metadata.pair.sha===rec.commit);
 }
 add("exact eleven declarations",ds.length===11);
 add("exact ten private declarations",ds.filter(x=>x.private).length===10);
 add("single complete public theorem",pub.length===1&&pub[0].name==="actual196_two_sixteen_eleven_impossible");
 add("exact current module",api.module===cfg.module&&(s.match(/^namespace .+$/gm)||[]).join("\n")==="namespace "+cfg.module);
 add("exact source closing namespace",s.endsWith("end "+cfg.module+"\n"));
 add("two exact existing imports",same(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]));
 add("no pending selector import",!s.includes("import P196.Actual196NongrowthAdjacency.ElevenSixEight")&&!s.includes("import P196.Actual196NongrowthAdjacency.FiveThirteen"));
 add("source exact strict options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>s.includes("set_option "+x)));
 add("no proof escape or extra axiom",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|\bnative_decide\b|\bsorryAx\b/.test(s));
 add("one exact source axiom print",same(s.match(/^#print axioms .+$/gm),["#print axioms "+ep]));
 add("source axiom print inside namespace",s.indexOf("#print axioms")<s.lastIndexOf("end "+cfg.module));
 add("audit imports only current module",same(a.match(/^import .+$/gm),["import "+cfg.module]));
 add("one exact audit axiom print",same(a.match(/^#print axioms .+$/gm),["#print axioms "+ep]));
 const audits=U.fullAudit(s,a,cfg.module,P),x=audits[0],maps={raw_public_types:{[ep]:x.raw_public_type},raw_expanded_types:{[ep]:x.raw_audit_type},full_public_types:{[ep]:x.raw_public_type.trim()},full_expanded_types:{[ep]:x.raw_audit_type.trim()}};
 add("single complete imported audit",audits.length===1&&(a.match(/^example\b/gm)||[]).length===1);
 add("literal raw public and audit equality",x.raw_public_type===x.raw_audit_type);
 add("exact raw209 trimmed203 type",H(x.raw_public_type).bytes===209&&H(x.raw_public_type.trim()).bytes===203);
 for(const key of Object.keys(maps))add("exact documentary "+key,same(maps[key],api[key]));
 add("nine literal ordered callers",same(x.arguments,["k","W","d","hk","hcanon","hW","h0","h1","h2"])&&x.application===ep+" "+x.arguments.join(" "));
 add("documented caller order and count",same(api.argument_order[ep],x.arguments)&&api.explicit_argument_counts[ep]===9);
 add("complete expanded equality flags",api.raw_public_and_audit_byte_identical===true&&api.full_expanded_audit_matches_public_type_byte_for_byte===true);
 add("current positive time and width guards",x.raw_public_type.includes("(hk : 0 < k)")&&x.raw_public_type.includes("(hW : 5 ≤ W)"));
 add("all three exact supplied coefficients",["(h0 : columnSum d W 0 = 2)","(h1 : columnSum d W 1 = 16)","(h2 : columnSum d W 2 = 11)"].every(q=>x.raw_public_type.includes(q)));
 add("no fourth coefficient or extra clock premise",!/\bh3\b|\bhprev\b|\bk-1\b/.test(x.raw_public_type));
 add("false conclusion with no occurrence claim",x.raw_public_type.trim().endsWith(": False"));
 const assembled=i.standalone_assembly.header+i.standalone_assembly.donor_texts.join("")+i.standalone_assembly.public_declaration+i.standalone_assembly.footer;
 add("entire standalone source exact assembly",assembled===s);
 add("entire public declaration preserved after split",i.standalone_assembly.public_declaration===i.historical_joint.standalone_public_declaration&&pub[0].text===i.standalone_assembly.public_declaration.trimEnd());
 add("historical joint source pin",pinok(H(i.historical_joint.source),i.historical_joint.source_pin));
 add("current declaration appears exactly once in historical source",i.historical_joint.source.split(i.standalone_assembly.public_declaration).length===2);
 add("ten documented exact literal donors",i.reuse.donor_count===10&&i.reuse.literal_donors.length===10);
 for(const d of i.reuse.literal_donors){
  const origin=i.donors.find(z=>z.source.commit===d.origin_commit&&z.source.path===d.origin_path),current=ds.find(z=>z.name===d.name),original=origin&&P(origin.source.content).find(z=>z.name===d.name);
  add("donor origin whole pin "+d.name,!!origin&&pinok(H(origin.source.content),d.origin_pin));
  add("current private declaration exact "+d.name,!!current&&current.private&&current.text===d.text.trimEnd());
  add("original accepted declaration exact "+d.name,!!original&&original.private&&original.text===d.text.trimEnd());
  add("complete donor span literal in both sources "+d.name,!!origin&&s.includes(d.text)&&origin.source.content.includes(d.text));
  add("complete donor declaration pin "+d.name,pinok(H(d.text),d.body_pin));
  add("donor accepted receipt identity "+d.name,!!origin&&pinok(H(origin.acceptance.content),d.accepted_receipt_pin));
 }
 for(const d of i.donors){
  const receipt=JSON.parse(d.acceptance.content),selected=receipt.accepted.find(z=>z.module===d.selected_record.module),label=d.selected_record.module;
  add("saved receipt fully hash-bound "+label,pinok(H(d.acceptance.content),d.acceptance));
  add("saved full cohort accepted "+label,receipt.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&receipt.checks_failed===0&&receipt.blockers.length===0);
  add("selected complete accepted record "+label,same(selected,d.selected_record));
  add("accepted exact source bytes "+label,selected.source_bytes===d.source.bytes&&selected.source_sha256===d.source.sha256);
  add("accepted three successful stages "+label,selected.status==="STANDALONE_ACCEPTED_MODULE"&&selected.stage_receipts.length===3&&selected.stage_receipts.every(z=>z.status==="PASS"));
  add("accepted allowed axiom sets "+label,Object.values(selected.observed_axioms).every(z=>same([...z].sort(),["Classical.choice","Quot.sound","propext"])));
 }
 const gp=i.global,gr=JSON.parse(gp.acceptance.content),grow=gr.modules.find(z=>z.module===gp.claim.module),globalDecl=P(gp.source.content).find(z=>z.name==="actual196_outer_one_tail"),globalFqn=gp.claim.module+"."+gp.claim.endpoint;
 add("Global complete source exact pin",pinok(H(gp.source.content),gp.claim.source_pin));
 add("Global exact saved intake pin",pinok(H(gp.acceptance.content),gp.claim.acceptance_origin));
 add("Global verified existing intake",gr.schema==="p196-outer-one-original-byte-intake-review-v1"&&gr.status==="ORIGINAL_BYTES_AND_SIX_NATIVE_RECEIPTS_VERIFIED"&&gr.checks_failed===0&&gr.blockers.length===0);
 add("Global selected complete record",same(grow,gp.selected_record));
 add("Global actual source matches accepted member",grow.source.bytes===gp.source.bytes&&grow.source.sha256===gp.source.sha256&&grow.source.git_blob===gp.source.git_blob);
 add("Global exact raw inspected public type",globalDecl.raw_type===gp.claim.raw_type);
 add("Global exact saved accepted public type",globalDecl.raw_type.trim()===grow.full_public_types[globalFqn]);
 add("Global full five callers and no time guard",same(gp.claim.caller_names,["t","d","W","hc","hzero"])&&!/\bhk\b|0 < t|1 ≤ t/.test(globalDecl.raw_type));
 add("Global required positive-second inequality",globalDecl.raw_type.includes("columnSum d W 1 ≤ columnSum d W 2 + 2"));
 add("Global used original axiom set",same([...grow.observed_axioms[globalFqn]].sort(),["Classical.choice","Quot.sound","propext"]));
 const body=pub[0].text,decl=name=>ds.find(z=>z.name===name).text;
 add("single SAME actual predecessor selection",body.split("actual_predecessor k W d hk hcanon hW").length===2);
 add("actual canonical time k minus one retained",decl("actual_predecessor").includes("Canonical (orbit 196 (k-1)) a L"));
 add("full canonical column join retained",decl("actual_predecessor").includes("∀ i : Nat, i < W →")&&decl("actual_predecessor").includes("nextColumns (columnSum a L) L i = columnSum d W i"));
 add("predecessor width four sufficient without circular five",decl("actual_predecessor").includes("Admissible L (columnSum a L) ∧ 4 ≤ L")&&decl("actual_predecessor").includes("nextWidth (columnSum a L) L ≤ L+1"));
 add("all three target coordinates transported on SAME row",[0,1,2].every(n=>body.includes("(hcols "+n+" (by omega)).trans h"+n)));
 add("exhaustive zero or one incoming mode",body.includes("by_cases hng : carry (columnSum r L) L = 0")&&body.includes("have hg : carry (columnSum r L) L = 1 := by omega")&&body.includes("carry_bounded (columnSum r L) L ha.2.2.1 L (Nat.le_refl L)"));
 add("NG scalar first coefficient two",body.includes("ng_zero_zero _ 2 _ _")&&body.includes("change columnSum r L 0 = 1 at hp0"));
 add("NG scalar second coefficient sixteen",body.includes("ng_zero_zero _ 16 _ _")&&body.includes("change columnSum r L 1 = 8 at hp1"));
 add("NG scalar third coefficient eleven",body.includes("ng_zero_zero _ 11 _ _")&&body.includes("change columnSum r L 2 = 5 at hp2"));
 for(const n of [1,2]){
  add("typed low carry normalization "+n,body.includes("change carry (columnSum r L) "+n+" = 0 at hl"+n));
  add("typed reflected carry normalization "+n,body.includes("change carry (columnSum r L) (L-"+n+") = 0 at hh"+n));
 }
 add("exact SAME Global public application",body.includes("Actual196OuterOneGlobal.actual196_outer_one_tail\n      (k-1) r L hcanonR hp0"));
 add("positive second premise derived from same row",body.includes("have hpositive : 0 < columnSum r L 1 := by omega"));
 add("exact Global positive-tail projection",body.includes("have hbound := (hglobal.2.2.2 hpositive).1")&&body.includes("rw [hp1,hp2] at hbound"));
 add("growth uses accepted bound at emitted head two",body.includes("growing_small_second_bound (columnSum r L) L 2\n      ha (by omega) (by decide) (by decide) hg ht0"));
 add("growth contradicts actual second output sixteen",body.includes("rw [ht1] at hsecond\n    omega"));
 add("new public proof has no ambiguous width substitution",!/\bsubst\b/.test(body));
 add("no extra private scalar claim",ds.filter(z=>z.private).every(z=>i.reuse.literal_donors.some(d=>d.name===z.name)));
 add("source-only scope and historical distinction",api.native_acceptance===false&&i.current_review_scope.standalone_only===true&&i.current_review_scope.consumer_reviewed_or_approved===false&&i.current_review_scope.historical_joint_reviewed_or_approved===false);
 add("actual source pair metadata",i.metadata.pair.sha===cfg.pair&&i.metadata.pair.parents.length===1&&i.metadata.pair.parents[0].sha===i.historical_joint.pair);
 add("actual shared-document ancestry passes source pair",i.metadata.consumer_bridge.parents.length===1&&i.metadata.consumer_bridge.parents[0].sha===cfg.pair&&i.metadata.docs.parents[0].sha===i.metadata.consumer_bridge.sha);
 add("actual author final ancestry",i.metadata.final.sha===cfg.author_final&&i.metadata.final.parents.length===1&&i.metadata.final.parents[0].sha===cfg.docs);
 const paths=x=>x.files.map(z=>z.filename||z.path);
 add("exact paired source and audit additions",i.comparisons.pair.files.length===2&&i.comparisons.pair.files.every(z=>z.status==="added")&&same(paths(i.comparisons.pair).sort(),[i.source.path,i.audit.path].sort()));
 add("documentation contains only29 exact additions",i.comparisons.docs.files.length===29&&i.comparisons.docs.files.every(z=>z.status==="added"&&!z.filename.includes("/sources/")));
 add("author final exact receipt-only addition",i.comparisons.final.files.length===1&&i.comparisons.final.files[0].status==="added"&&paths(i.comparisons.final)[0]===i.author_receipt.path);
 const receipt=JSON.parse(i.author_receipt.content),manifest=JSON.parse(i.author_input_manifest.content);
 add("author source pair and docs unchanged in receipt",receipt.standalone_pair===cfg.pair&&receipt.documentary_commit===cfg.docs&&receipt.source_and_audit_changes_after_current_pairs===false);
 add("seven complete author-input text parts authenticated",manifest.parts.length===7&&i.author_input_part_readbacks.length===7&&manifest.parts.every(x=>{const y=i.author_input_part_readbacks.find(z=>z.path.endsWith("/"+x.path));return y&&pinok(y,x);}));
 add("author whole input digest authenticated",pinok(i.author_input_assembled_pin,manifest.whole));
 add("author checks attributed without accumulation",i.current_review_scope.author_static_counts_attributed_not_reexecuted===true);
 return{schema:"p196-two-sixteen-eleven-independent-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,...maps,argument_order:{[ep]:x.arguments},explicit_argument_counts:{[ep]:x.arguments.length},source_declaration:pub[0].text};
}
