function reviewFiveTwoSix(I,H,P){
  const checks=[], add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const stable=v=>JSON.stringify(v===undefined?null:v&&typeof v==="object"?(Array.isArray(v)?v.map(x=>JSON.parse(stable(x))):Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(stable(v[k]))]))):v);
  const eq=(a,b)=>stable(a)===stable(b), pin=(a,b)=>!!a&&!!b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  const c=I.config,s=I.source.content,a=I.audit.content,docs=I.author_files,parseDoc=n=>JSON.parse(docs[n].content);
  const ai=parseDoc("AUTHOR_INPUTS.json"),api=parseDoc("API_BINDINGS.json"),reuse=parseDoc("REUSE_AND_DEPENDENCY_BINDINGS.json"),delta=parseDoc("WIDTH_HELPER_DELTA.json"),assembly=parseDoc("SOURCE_ASSEMBLY.json"),history=parseDoc("SAME_HISTORY_DERIVATION.json"),correction=parseDoc("PRELIMINARY_CORRECTION.json");
  const ds=P(s),pub=ds.filter(x=>!x.private),module="P196.Actual196NongrowthAdjacency.FiveTwoSixAffineIncomingProfile",short="actual196_five_two_six_affine_incoming_profile",ep=module+"."+short;
  const args=["k","W","a","c","d","hk","hcanon","hW","ha","hc","h0","h1","h2"];
  for(const role of ["source","audit"]){
    const r=I[role],actual=H(r.content),expected=c[role+"_expected"],claimed=api[role];
    add(role+" whole independent pin",pin(actual,expected)&&pin(actual,r.pin)&&pin(actual,claimed));
    add(role+" exact paired commit and full path",r.commit===c.pair&&claimed.commit===c.pair&&r.path===claimed.path&&r.path.startsWith(c.prefix+"/sources/"));
    add(role+" actual paired Git-tree leaf",r.pair_path_metadata.sha===actual.git_blob&&r.pair_path_metadata.size===actual.bytes&&r.pair_path_metadata.type==="blob"&&r.pair_path_metadata.mode==="100644");
    add(role+" full read and native Git aliases",r.complete_read===true&&claimed.git_blob_sha1===actual.git_blob&&r.path_pending===false);
    add(role+" author embedded input exact",ai[role].content===r.content&&ai[role].commit===c.pair&&ai[role].path===r.path&&pin(ai[role].pin,actual));
  }
  add("fifteen declarations and fourteen private",ds.length===15&&ds.filter(x=>x.private).length===14&&pub.length===1);
  add("exact public endpoint and numeric full-count field",pub[0]?.name===short&&api.module===module&&eq(api.endpoints,[ep])&&api.explicit_imported_types===1);
  add("source direct Foundation import only",eq(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
  add("single namespace opens and closes",eq(s.match(/^namespace .+$/gm),["namespace "+module])&&s.trimEnd().endsWith("end "+module));
  add("four fixed source options",eq(s.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));
  add("no source escape or linter suppression",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|sorryAx|linter\./.test(s));
  add("source axiom print in namespace",eq(s.match(/^#print axioms .+$/gm),["#print axioms "+short])&&s.indexOf("#print axioms")<s.lastIndexOf("end "+module));
  add("audit imports only current module",eq(a.match(/^import .+$/gm),["import "+module]));
  add("audit fixed options and exact FQN print",eq(a.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"])&&eq(a.match(/^#print axioms .+$/gm),["#print axioms "+ep]));
  const examples=[...a.matchAll(/^example\b/gm)],raw=pub[0].raw_type,araw=examples.length===1?a.slice(examples[0].index+7,a.indexOf(":=",examples[0].index)):"";
  const balanced=t=>{const st=[],close={")":"(","]":"[","}":"{"};for(const ch of t){if("([{".includes(ch))st.push(ch);else if(close[ch]&&st.pop()!==close[ch])return false;}return st.length===0;};
  add("one full audit example with literal raw equality",examples.length===1&&raw===araw);
  add("raw and trimmed exact byte lengths",H(raw).bytes===956&&H(raw.trim()).bytes===950);
  add("literal raw pin",H(raw).sha256==="83f6b3ce9c4f47d23f70890237b4e214a62f937cdfa194f777b0e8a3fc30de2f"&&H(raw).git_blob==="7bc25e41b458f50efc159e4fd25ff9d47dd28ae6");
  add("balanced public and audit delimiters",balanced(raw)&&balanced(araw));
  for(const [name,value] of [["raw_public_types",raw],["raw_expanded_types",araw],["full_public_types",raw.trim()],["full_expanded_types",araw.trim()]]){
    add("exact complete documentary "+name,eq(Object.keys(api[name]),[ep])&&api[name][ep]===value);
  }
  add("exact documented raw and trimmed pins",pin(H(raw),api.raw_public_type_pins[ep])&&pin(H(raw.trim()),api.public_type_pins[ep]));
  add("both full-type equality flags",api.full_expanded_audit_matches_public_type_byte_for_byte===true&&api.raw_public_and_audit_byte_identical===true);
  add("literal thirteen caller arguments",eq(api.argument_order[ep],args)&&api.explicit_argument_counts[ep]===13&&a.includes("exact "+ep+"\n    "+args.join(" ")));
  add("actual source raw interval before assignment",s.slice(s.indexOf("theorem "+short)+("theorem "+short).length,s.indexOf(":=",s.indexOf("theorem "+short)))===raw);
  const start=s.indexOf("theorem "+short),proofStart=s.indexOf(":= by",start)+":= by".length,proofEnd=s.indexOf("\n#print axioms",start);
  add("author public type and exact proof-body interval",ai.public_type===raw&&ai.public_body===s.slice(proofStart,proofEnd));
  add("positive actual time and width-four input",raw.includes("(hk : 0 < k)")&&raw.includes("(hcanon : Canonical (orbit 196 k) d W)")&&raw.includes("(hW : 4 ≤ W)"));
  add("both supplied bits and three exact output columns",raw.includes("(ha : a ≤ 1) (hc : c ≤ 1)")&&raw.includes("(h0 : columnSum d W 0 = 5)")&&raw.includes("(h1 : columnSum d W 1 = 2+4*a)")&&raw.includes("(h2 : columnSum d W 2 = 2+10*a+5*c)"));
  add("no extra fourth-column or input-history premise",api.extra_history_or_fourth_column_premise===false&&!raw.slice(0,raw.indexOf(":\n    5 ≤ W")).includes("h3")&&!raw.slice(0,raw.indexOf(":\n    5 ≤ W")).includes("carry"));
  add("width-five and width-six restrictions retained",raw.includes("5 ≤ W ∧ (W = 5 → a = 0 ∧ c = 0) ∧ (W = 6 → c = 1)"));
  for(const [name,fragment] of [
    ["canonical predecessor","Canonical (orbit 196 (k-1)) r W"],["admissible","Admissible W (columnSum r W)"],["nongrowth","carry (columnSum r W) W = 0"],["width join","nextWidth (columnSum r W) W = W"],["whole column join","nextColumns (columnSum r W) W i = columnSum d W i"],["prefix","[2,11+2*a,5*a+3*c]"],["low cuts","= [0,0,1,0]"],["reflected cuts","= [0,1,0,1-c]"]])add("returned SAME "+name,raw.includes(fragment));
  add("all twelve literal donors declared and ordered",ai.donors.length===12&&reuse.literal_count===12&&eq(ai.donors.map(x=>x.name),ds.slice(0,12).map(x=>x.name))&&eq(reuse.literal_private_declarations,ai.donors));
  const origins=I.accepted_origins,originBy=(commit,path)=>origins.find(x=>x.commit===commit&&x.path===path);
  for(const d of ai.donors){
    const origin=originBy(d.commit,d.path),od=origin&&P(origin.content).find(x=>x.name===d.name),current=ds.find(x=>x.name===d.name);
    add(d.name+" exact origin and whole-source pin",!!origin&&origin.complete_read===true&&pin(origin.pin,d.source_pin)&&pin(H(origin.content),d.source_pin)&&origin.reported_git===d.source_pin.git_blob);
    add(d.name+" complete copied private declaration",!!od&&od.private&&current?.private&&od.text===d.whole.trimEnd()&&current.text===d.whole.trimEnd());
    add(d.name+" exact whole donor block pin",pin(H(d.whole),d.whole_pin));
    add(d.name+" exact raw type and proof body",od.raw_type===d.raw_type&&current.raw_type===d.raw_type&&d.whole.slice(d.whole.indexOf(":=")+2)===d.body);
    add(d.name+" literal occurrence in both source texts",s.includes(d.whole)&&origin.content.includes(d.whole));
  }
  add("eleven FiveNine donors and one TenTwelve donor",ai.donors.filter(x=>x.commit==="e4f23b3ad00514e61411bec5047c9d4090eaa231").length===11&&ai.donors.filter(x=>x.commit==="ef519142772cfec434797d57b40eb7aa8d69d57c").length===1&&ai.donors.find(x=>x.name==="growing_six_second_scalar").commit==="ef519142772cfec434797d57b40eb7aa8d69d57c");
  for(const r of [...ai.donor_sources,...ai.accepted_receipts]){
    const actual=originBy(r.commit,r.path);
    add("full independent actual-origin read "+r.pin.git_blob,!!actual&&actual.content===r.content&&pin(H(actual.content),r.pin)&&actual.reported_git===r.pin.git_blob);
  }
  add("two exact accepted-source receipt bindings",ai.accepted_records.length===2);
  for(let n=0;n<ai.accepted_records.length;n++){
    const b=ai.accepted_records[n],source=originBy(b.source_commit,b.source_path),receipt=originBy(b.receipt_commit,b.receipt_path),saved=JSON.parse(receipt.content),found=saved.accepted.find(x=>x.module===b.accepted.module);
    add("accepted["+n+"] actual receipt and source pins",pin(source.pin,b.source_pin)&&pin(receipt.pin,b.receipt_pin)&&source.content===ai.donor_sources[n].content&&receipt.content===ai.accepted_receipts[n].content);
    add("accepted["+n+"] complete selected record exact",eq(found,b.accepted));
    add("accepted["+n+"] full source identity",found.status==="STANDALONE_ACCEPTED_MODULE"&&found.source_sha256===source.pin.sha256&&found.source_bytes===source.pin.bytes);
    add("accepted["+n+"] all original three stages PASS",found.stage_receipts.length===3&&found.stage_receipts.every(x=>x.status==="PASS"&&typeof x.sha256==="string"));
    add("accepted["+n+"] established receipt checks",saved.checks_failed===0&&saved.checks_passed===[429,633][n]);
    add("accepted["+n+"] original public cardinality",found.endpoints.length===[2,4][n]&&found.explicit_imported_types===[2,4][n]);
    add("accepted["+n+"] original allowed axiom sets",Object.values(found.observed_axioms).every(x=>eq([...x].sort(),["Classical.choice","Quot.sound","propext"])));
    add("accepted["+n+"] native snapshot distinguished from authored origin",found.source_commit!==b.source_commit&&found.original_source_packet_commit!==b.source_commit&&found.source_commit===["d9e88079dab5227496c6b6d4f5de5edb4e7d059f","bda6834349bca46fe73503262309820cd64a463d"][n]&&found.original_source_packet_commit===["2da493a19ff5a40ebb941d0f03260ba879bf63c1","6268906b87101f310c42e3c0a05b3d94b17aea33"][n]);
  }
  add("seventeen-part whole source assembly",assembly.length===17&&assembly.map(x=>x.text).join("")===s&&eq(assembly,ai.assembly));
  for(const [n,x] of assembly.entries()){
    add("assembly["+n+"] complete piece hash and position",x.index===n&&pin(H(x.text),x.pin));
    add("assembly["+n+"] exact source block",s.includes(x.text));
  }
  add("literal versus new declaration classification",assembly.filter(x=>x.kind==="literal_accepted_private").length===12&&assembly[13].kind==="new_weaker_premise_structural_adaptation"&&assembly[14].kind==="new_structural_mode_exclusion_using_accepted_cells"&&assembly[15].kind==="new_public_canonical_wrapper");
  add("four helper adaptation frames",delta.patches.length===4&&eq(delta,ai.width_helper_adaptation)&&delta.classification==="NEW_WEAKER_PREMISE_STRUCTURAL_HELPER_NOT_LITERAL_ACCEPTED");
  const baseline=originBy(delta.baseline.commit,delta.baseline.path);
  add("helper actual accepted baseline body and pins",baseline.content.includes(delta.baseline.whole)&&P(baseline.content).find(x=>x.name===delta.baseline.name).text===delta.baseline.whole.trimEnd()&&pin(H(delta.baseline.whole),delta.baseline.pin)&&pin(baseline.pin,delta.baseline.source_pin));
  add("helper actual current body and pins",s.includes(delta.current.whole)&&ds.find(x=>x.name===delta.current.name).text===delta.current.whole.trimEnd()&&pin(H(delta.current.whole),delta.current.pin));
  let forward=delta.baseline.whole;
  for(const [n,f] of delta.patches.entries()){add("helper forward frame["+n+"] unique",forward.split(f.before).length===2);forward=forward.replace(f.before,f.after);}
  add("helper complete forward equality",forward===delta.current.whole);
  let inverse=delta.current.whole;
  for(const [n,f] of [...delta.patches].reverse().entries()){add("helper inverse frame["+n+"] unique",inverse.split(f.after).length===2);inverse=inverse.replace(f.after,f.before);}
  add("helper complete inverse equality",inverse===delta.baseline.whole&&delta.exact_inverse===true&&delta.old_source_unchanged===true);
  const helper=delta.current.whole,grow=ds.find(x=>x.name==="growing_five_two_six_impossible").text,body=ai.public_body;
  for(const [name,fragment] of [
    ["width premise","(hW : 4 ≤ W)"],["weaker predecessor width","Admissible L (columnSum a L) ∧ 3 ≤ L ∧"],
    ["positive clock split","cases k with"],["canonical existence","canonical_exists (orbit 196 k)"],
    ["full representation supplier","representation_next (orbit 196 k) a (columnSum a L) L hprev"],
    ["oriented width equality","have hwidth : W = nextWidth"],["maximum growth","nextWidth (columnSum a L) L ≤ L+1"],
    ["typed local lower bound","have hL : 3 ≤ L"],["explicit width substitution","subst W"],
    ["SAME column equality","exact (hcols i hi).symm.trans heq.symm"]])add("adapted helper "+name,helper.includes(fragment));
  add("public proof acquires weak helper before width-five conclusion",body.indexOf("actual_predecessor_width_four k W d hk hcanon hW")<body.indexOf("have hW5 : 5 ≤ W")&&!body.includes("actual_predecessor k"));
  add("growth uses only predecessor width three",grow.includes("(hL : 3 ≤ L)")&&!grow.includes("4 ≤ L")&&!grow.includes("5 ≤ L"));
  add("growing head fourteen and free reflected first bit",grow.includes("change p 0 = 14 at hp0")&&grow.includes("have hb1 := carry_bounded p L ha.2.2.1 (L-1)")&&!grow.includes("carry p (L-1) = 0 := by"));
  add("growth handles both supplied-a arms",grow.includes("rcases hacase with ha0 | ha1")&&grow.includes("have hfloor : 4 ≤ (14+carry p (L-1))%10"));
  add("growth uses exact accepted second-six argument order",grow.includes("(p 1) 1 (carry p (L-1)) (carry p 2) (carry p (L-2))")&&grow.includes("hb1 hb2 hl2 ht1 he1six"));
  add("both reflected-bit remainder arms retained",grow.includes("carry p (L-1) = 0 ∨ carry p (L-1) = 1")&&grow.includes("rcases hbcase with hb0 | hb1eq"));
  add("delayed remainder bound and third remainder bound",grow.includes("(1+9*carry p (L-1)+carry p (L-2))%10 ≤ 2")&&grow.includes("(p 2+carry p 2)%10 < 10"));
  add("actual SAME third emission closes growth",grow.includes("growing_emission p L 2")&&grow.includes("rw [h2,hp1] at he2"));
  add("exact author growing composition interval",ai.growing_exclusion.trimEnd()===grow);
  add("current growth is separately classified as new composition",reuse.new_material.growing_mode_exclusion.name==="growing_five_two_six_impossible"&&pin(H(assembly[14].text),reuse.new_material.growing_mode_exclusion.pin));
  add("corrected provisional claim explicit",correction.rejected.includes("cut1=0")&&correction.corrected.includes("second1+9*b")&&correction.corrected.includes("Both b arms")&&eq(correction,reuse.preliminary_correction));
  add("nongrowing mode and oriented L equals W",body.includes("have hng : carry (columnSum r L) L = 0")&&body.includes("have hwidth : L = W")&&body.includes("simpa only [nextWidth,if_pos hng] using hstep"));
  for(const [cell,call] of [["head","ng_five_head"],["second","ng_seven_two_second"],["third","ng_seven_two_third"]])add("public exact accepted "+cell+" cell call",body.includes(":= "+call));
  add("width four typed conflicting cut identity",body.includes("have hsame : carry (columnSum r L) 2 = 0")&&body.includes("have hfalse : (1 : Nat) = 0 := hl2.symm.trans hsame")&&body.includes("cases hfalse"));
  add("width five typed shared cut and center parity",body.includes("have hone : (1 : Nat) = 1-c := hl2.symm.trans hsame")&&body.includes("have hcenter : r 2+r 2 = 5*a")&&body.includes("exact ⟨ha0,hc0⟩"));
  add("width six typed shared low-three cut",body.includes("have hzero : (0 : Nat) = 1-c := hl3.symm.trans hsame")&&body.includes("have hsame : carry (columnSum r L) 3 = 1-c"));
  add("width overlap proof preserves target binder",!/\bsubst\b/.test(body));
  const transports=[...body.matchAll(/simpa only \[hwidth\] using ([A-Za-z0-9_]+)/g)].map(m=>m[1]);
  add("all eight SAME witness transports in exact order",eq(transports,["hprev","hr","hng","hstep","hcols","hprefix","hlow","hhigh"]));
  add("history document records all eight fields and modes",history.returned_fields.length===8&&history.all_modes_examined===true&&history.no_occurrence_or_global_exclusion===true);
  add("history preserves noncircular width4 and width5",history.predecessor_acquisition.guaranteed_minimum===3&&history.predecessor_acquisition.noncircular===true&&history.width4.current_reflection_insufficient===true&&history.width5.retained===true&&history.width6.a_remains_supplied_bit===true);
  const foundation=I.foundation,context=I.foundation_accepted_context,fc=context.selected_original_module;
  add("complete accepted Foundation source pin",pin(H(foundation.content),foundation.pin)&&foundation.pin.bytes===218799&&foundation.pin.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&foundation.pin.sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57");
  add("existing original Foundation context exact source",fc.module==="P196.Foundations.LychrelDigitSums"&&fc.source_bytes===foundation.pin.bytes&&fc.source_sha256===foundation.pin.sha256&&fc.status==="EXISTING_ORIGINAL_ACCEPTED_CONTEXT"&&fc.new_native_calls===0);
  add("saved context full text hash and selected module",pin(H(context.project_closure_record.content),context.project_closure_record.pin)&&eq(JSON.parse(context.project_closure_record.content).old_modules[0],fc));
  for(const [name,header] of Object.entries(I.foundation_api_excerpts))add("actual Foundation API "+name,foundation.content.includes(header)&&header.startsWith((["nextWidth","columnSum"].includes(name)?"def ":"theorem ")+name));
  const inspections=parseDoc("PUBLIC_INTERFACE_INSPECTION.json");
  add("two inspected provider interfaces with six public endpoints",inspections.length===2&&inspections.map(x=>x.public_endpoints.length).join(",")==="2,4");
  for(const ip of inspections){const origin=originBy(ip.commit,ip.path);add("inspected public provider whole origin "+ip.commit,pin(origin.pin,ip.source_pin));for(const e of ip.public_endpoints){const od=P(origin.content).find(x=>x.name===e.name);add("inspected actual public type "+e.name,!!od&&!od.private&&od.raw_type===e.raw_type&&pin(H(e.raw_type),e.type_pin)&&e.raw_type!==raw);}}
  add("no extra public provider import or object requirement",eq(reuse.direct_imports,["P196.Foundations.LychrelDigitSums"])&&reuse.new_imported_object_requirement===false);
  for(const [name,r] of Object.entries(docs)){
    const q=H(r.content),e=r.final_path_metadata;
    add("author file complete hash "+name,pin(q,r.pin)&&e.sha===q.git_blob&&e.size===q.bytes&&e.type==="blob");
    add("author file immutable origin "+name,r.path===c.prefix+"/"+name&&r.commit===(name==="PUBLICATION_READBACK.json"?c.final:c.docs)&&r.complete_read===true);
  }
  add("all twenty-two author documents",Object.keys(docs).length===22);
  const m=I.metadata,tm=m.all_trees;
  const diff=(x,y,prefix="")=>{if(x===y)return[];const xt=x?tm[x]:null,yt=y?tm[y]:null;if((x&&!xt)||(y&&!yt))throw Error("Missing exact tree metadata "+(x&&!xt?x:y));const xm=new Map((xt?.tree||[]).map(z=>[z.path,z])),ym=new Map((yt?.tree||[]).map(z=>[z.path,z])),out=[];for(const name of [...new Set([...xm.keys(),...ym.keys()])].sort()){const b=xm.get(name),d=ym.get(name),path=prefix+name;if(b?.sha===d?.sha)continue;if((b?.type||d?.type)==="tree"){out.push(...diff(b?.sha,d?.sha,path+"/"));}else out.push({path,status:!b?"added":!d?"removed":"modified",before:b?.sha||null,after:d?.sha||null});}return out;};
  add("actual three source/documentary commits",m.pair.sha===c.pair&&m.docs.sha===c.docs&&m.final.sha===c.final);
  add("actual author ancestry pair then docs then receipt",eq(m.docs.parents.map(x=>x.sha),[c.pair])&&eq(m.final.parents.map(x=>x.sha),[c.docs])&&eq(m.pair.parents.map(x=>x.sha),[m.source_parent.sha]));
  const pairDiff=diff(m.source_parent.tree.sha,m.pair.tree.sha),docDiff=diff(m.pair.tree.sha,m.docs.tree.sha),finalDiff=diff(m.docs.tree.sha,m.final.tree.sha);
  add("actual source pair exactly two additions",pairDiff.length===2&&pairDiff.every(x=>x.status==="added")&&eq(pairDiff.map(x=>x.path).sort(),[I.source.path,I.audit.path].sort()));
  add("actual author docs exactly twenty-one additions",docDiff.length===21&&docDiff.every(x=>x.status==="added")&&eq(docDiff.map(x=>x.path).sort(),Object.values(docs).filter(x=>!x.path.endsWith("/PUBLICATION_READBACK.json")).map(x=>x.path).sort()));
  add("actual final solely adds its receipt",finalDiff.length===1&&finalDiff[0].path===c.prefix+"/PUBLICATION_READBACK.json"&&finalDiff[0].status==="added");
  add("author source and audit unchanged across final",I.publication.source_audit_unchanged===true&&I.publication.same_source_subtree==="1bfb45423c8acdae2dcbe435af999dd5b519069a"&&I.publication.all_24_complete_text_reads===true);
  const ac=parseDoc("AUTHOR_CHECKS.json"),checkpoint=parseDoc("CHECKPOINT.json");
  add("author 200 checks attributed without execution",ac.passed===200&&ac.failed===0&&I.operations.author_checker_executions===0);
  add("author zero scalar diagnostic and accepted rerun",ai.scalar_diagnostics.new_runs===0&&ai.scalar_diagnostics.old_reruns===0&&reuse.old_accepted_proof_or_scalar_reexecution===0);
  add("Root preliminary contribution and R134 correction disclosed",reuse.shared_discovery_disclosure.includes("Root supplied")&&reuse.shared_discovery_disclosure.includes("R134 corrected")&&reuse.shared_discovery_disclosure.includes("R126"));
  add("candidate native and parsing status remain pending",api.native_acceptance===false&&api.lean_parse_verified===false&&ai.native_acceptance===false&&ai.lean_parse_verified===false&&reuse.native_acceptance===false);
  add("no operations outside current static review",Object.values(I.operations).every(x=>x===0));
  add("runtime reset qualification preserves prior unpublished status",I.runtime_recovery.runtime_replaced===true&&I.runtime_recovery.review_publication_dispatched===false&&I.runtime_recovery.external_mutation_in_interrupted_cell===false);
  const maps={full_public_types:{[ep]:raw.trim()},full_expanded_types:{[ep]:araw.trim()},raw_public_types:{[ep]:raw},raw_expanded_types:{[ep]:araw}};
  return {schema:"p196-independent-source-check-results-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,...maps,argument_order:{[ep]:args},explicit_argument_counts:{[ep]:13},declarations:ds.map(x=>({name:x.name,private:x.private,kind:x.kind,pin:H(x.text)})),author_tree_deltas:{pair:pairDiff,docs:docDiff,final:finalDiff},no_native_or_scalar_execution:true};
}
