function reviewFiveThreeSeven(i,H,P){
 const out=[],add=(category,name,pass)=>out.push({category,name,pass:!!pass});
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const same=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const pinEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const doc=n=>JSON.parse(i.docs[n].content);
 const api=doc("API_BINDINGS.json"),reuse=doc("REUSE_AND_DEPENDENCY_BINDINGS.json"),assembly=doc("SOURCE_ASSEMBLY.json"),adapt=doc("SCALAR_ADAPTATION_FRAMES.json"),ai=doc("AUTHOR_INPUTS.json"),history=doc("SAME_HISTORY_CHAIN.json"),checkpoint=doc("CHECKPOINT.json"),receipt=doc("PUBLICATION_READBACK.json");
 const s=i.source.content,a=i.audit.content,ds=P(s),pub=ds.filter(x=>!x.private),byName=Object.fromEntries(ds.map(x=>[x.name,x]));
 const endpoints=["actual196_five_three_zero_incoming_profile","actual196_five_seven_ten_incoming_profile","actual196_five_seven_nine_affine_incoming_profile"].map(x=>api.module+"."+x);
 for(const role of ["source","audit"]){
  const r=i[role],p=H(r.content),claim=api[role];
  add("identity",role+" full hash",pinEq(p,i.config[role+"_pin"])&&pinEq(p,r.pin));
  add("identity",role+" actual Git metadata",r.sha===p.git_blob);
  add("identity",role+" exact paired origin",r.commit===i.config.pair&&claim.commit===r.commit&&claim.path===r.path);
  add("identity",role+" API hash aliases",pinEq(p,claim)&&claim.git_blob_sha1===p.git_blob);
  add("identity",role+" author input byte identity",ai[role].content===r.content&&ai[role].commit===r.commit&&ai[role].path===r.path&&pinEq(p,ai[role]));
  add("identity",role+" assembly/checkpoint binding",pinEq(p,checkpoint[role])&&checkpoint[role].commit===r.commit);
 }
 for(const [name,r] of Object.entries(i.docs)){
  const p=H(r.content),entry=i.documentary_directory.find(x=>x.name===name);
  add("documents",name+" complete hash and Git",pinEq(p,r.pin)&&r.sha===p.git_blob&&entry.sha===p.git_blob&&entry.size===p.bytes);
 }
 add("source","exact namespace",/^namespace P196\.Actual196NongrowthAdjacency\.FiveThreeSevenIncomingProfile$/m.test(s)&&s.endsWith("end "+api.module+"\n"));
 add("source","exact one Foundation import",same(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 add("source","exact four fixed options",same(s.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));
 add("source","27 declarations /24 private /3 public",ds.length===27&&ds.filter(x=>x.private).length===24&&pub.length===3);
 add("source","exact ordered public names",same(pub.map(x=>api.module+"."+x.name),endpoints)&&same(api.endpoints,endpoints));
 add("source","no proof escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|by_contra)\b/.test(s));
 add("source","source prints inside namespace",same(s.match(/^#print axioms .+$/gm),pub.map(x=>"#print axioms "+x.name))&&s.lastIndexOf("#print axioms")<s.lastIndexOf("end "+api.module));
 add("audit","exact imported module",same(a.match(/^import .+$/gm),["import "+api.module]));
 add("audit","exact audit fixed options",same(a.match(/^set_option .+$/gm),s.match(/^set_option .+$/gm)));
 add("audit","all three fully qualified axiom prints",same(a.match(/^#print axioms .+$/gm),endpoints.map(x=>"#print axioms "+x)));
 add("audit","no audit proof escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b/.test(a));
 const ex=[...a.matchAll(/^example\b/gm)].map(x=>x.index);
 add("audit","exact three complete examples",ex.length===3);
 const maps={raw_public_types:{},raw_expanded_types:{},full_public_types:{},full_expanded_types:{}},argsMap={},typePins={},trimPins={};
 function args(raw){let depth=0,end=-1;for(let n=0;n<raw.length;n++){if(raw[n]==="("||raw[n]==="{")depth++;if(raw[n]===")"||raw[n]==="}")depth--;if(raw[n]===":"&&depth===0){end=n;break;}}if(end<0)throw Error("main type colon");return [...raw.slice(0,end).matchAll(/\(([A-Za-z_][A-Za-z0-9_'\s]*?)\s*:/g)].flatMap(x=>x[1].trim().split(/\s+/));}
 for(let n=0;n<3;n++){
  const p=pub[n],ep=endpoints[n],raw=p.raw_type,araw=a.slice(ex[n]+"example".length,a.indexOf(":=",ex[n]));
  maps.raw_public_types[ep]=raw;maps.raw_expanded_types[ep]=araw;maps.full_public_types[ep]=raw.trim();maps.full_expanded_types[ep]=araw.trim();
  argsMap[ep]=args(raw);typePins[ep]=H(raw);trimPins[ep]=H(raw.trim());
  add("api",p.name+" complete raw audit equality",raw===araw);
  for(const key of Object.keys(maps))add("api",p.name+" documentary "+key,maps[key][ep]===api[key][ep]);
  add("api",p.name+" exact raw type pins",pinEq(typePins[ep],api.type_pin[ep])&&typePins[ep].bytes===[827,1433,1495][n]);
  add("api",p.name+" exact trimmed type pins",pinEq(trimPins[ep],api.trimmed_type_pin[ep])&&trimPins[ep].bytes===[821,1427,1489][n]);
  const expectedArgs=(n===2?"k W b d hk hcanon hW hb h0 h1 h2":"k W d hk hcanon hW h0 h1 h2").split(" ");
  add("api",p.name+" complete explicit caller order",same(argsMap[ep],expectedArgs)&&same(api.argument_order[ep],expectedArgs)&&api.explicit_argument_counts[ep]===[9,9,11][n]);
  add("api",p.name+" exact literal audit call",a.includes("exact "+ep+" "+expectedArgs.join(" ")+"\n"));
  add("api",p.name+" positive actual clock and supplied width",raw.includes("(hk : 0 < k)")&&raw.includes("(hcanon : Canonical (orbit 196 k) d W)")&&raw.includes("(hW : 5 ≤ W)"));
  add("api",p.name+" exact current-previous canonical join",raw.includes("Canonical (orbit 196 (k-1)) r "+(n===0?"W":"L"))&&raw.includes("nextColumns (columnSum r "+(n===0?"W":"L")+") "+(n===0?"W":"L")+" i = columnSum d W i"));
  add("api",p.name+" documentary complete-equality flags",api.full_expanded_audit_matches_public_type_byte_for_byte[ep]===true&&api.raw_public_and_audit_byte_identical[ep]===true);
 }
 add("reuse","exact documented 12 literal donors",reuse.private_donor_count===12&&reuse.private_declarations.length===12&&same(reuse.private_declarations,ai.donors));
 const allAccepted=[];
 for(let n=0;n<ai.accepted_receipts.length;n++){
  const r=ai.accepted_receipts[n],claim=i.expected_accepted_receipts[n],p=H(r.content),j=JSON.parse(r.content);
  add("acceptance",claim.commit+" authenticated saved receipt",r.commit===claim.commit&&pinEq(p,claim.pin)&&pinEq(p,r.pin)&&r.reported_git===p.git_blob);
  add("acceptance",claim.commit+" exact historical identity",j.identity.run_id===claim.run_id&&j.identity.job_id===claim.job_id&&j.identity.head===claim.head&&j.identity.run_attempt===1);
  add("acceptance",claim.commit+" historical full success",j.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&j.checks_passed===claim.original_checks&&j.checks_failed===0&&j.blockers.length===0&&j.full_cohort_native_acceptance===true);
  add("acceptance",claim.commit+" exact historical partition",j.accepted_module_count===claim.modules&&j.accepted_endpoint_count===claim.endpoints&&j.native_stage_count===claim.stages&&j.accepted.length===claim.modules&&j.failed_stages.length===0);
  add("acceptance",claim.commit+" original successful stage records",j.stages.length===claim.stages&&j.stages.every(x=>x.status==="PASS"&&x.returncode===0&&!x.timed_out&&!x.interrupted&&!x.warning_seen));
  allAccepted.push(...j.accepted.map(x=>({record:x,receipt:j,origin:r})));
 }
 for(const d of ai.donor_files){
  const r=i.donor_origins[d.key],p=H(r.content),mod=(r.content.match(/^namespace (.+)$/m)||[])[1],acc=allAccepted.find(x=>x.record.module===mod);
  add("reuse",d.key+" separately read complete origin",r.commit===d.commit&&r.path===d.path&&r.content===d.content&&r.sha===p.git_blob);
  add("reuse",d.key+" exact source pins",pinEq(p,d.pin)&&pinEq(p,r.pin)&&d.reported_git===p.git_blob);
  add("reuse",d.key+" accepted source/version",!!acc&&acc.record.source_bytes===p.bytes&&acc.record.source_sha256===p.sha256&&acc.record.status==="STANDALONE_ACCEPTED_MODULE");
  add("reuse",d.key+" original three stage success",!!acc&&acc.record.stage_receipts.length===3&&acc.record.stage_receipts.every(x=>x.status==="PASS")&&same(acc.record.stage_receipts.map(x=>x.name.split("-").slice(1).join("-")),["compile","replay","audit"]));
  add("reuse",d.key+" original allowed endpoint axioms",!!acc&&Object.values(acc.record.observed_axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
  add("reuse",d.key+" exact three original source hashes",!!acc&&acc.receipt.stages.filter(x=>x.module===mod).length===3&&acc.receipt.stages.filter(x=>x.module===mod).every(x=>x.source_hashes_before[mod]===p.sha256&&x.source_hashes_after[mod]===p.sha256));
 }
 for(const d of reuse.private_declarations){
  const r=Object.values(i.donor_origins).find(x=>x.commit===d.origin.commit&&x.path===d.origin.path),od=r&&P(r.content).find(x=>x.name===d.name),cd=byName[d.name];
  add("reuse",d.name+" complete private donor identity",!!od&&od.private&&od.text===d.whole.trimEnd()&&cd.private&&cd.text===d.whole.trimEnd());
  add("reuse",d.name+" full declaration pin",pinEq(H(d.whole),d.pin));
  add("reuse",d.name+" exact origin hash",!!r&&pinEq(H(r.content),d.origin.source_pin));
 }
 add("assembly","complete source reconstruction",assembly.header+assembly.segments.map(x=>x.content).join("")+assembly.footer===s);
 add("assembly","full source assembly pin",pinEq(H(s),assembly.source)&&assembly.source.commit===i.config.pair);
 add("assembly","12 exact donor segment identities",assembly.segments.filter(x=>x.kind==="exact_private_donor").length===12&&assembly.segments.filter(x=>x.kind==="exact_private_donor").every((x,n)=>x.content===reuse.private_declarations[n].whole&&x.name===reuse.private_declarations[n].name));
 for(let n=0;n<assembly.segments.length;n++){const seg=assembly.segments[n];add("assembly","segment "+n+" complete bytes",pinEq(H(seg.content),seg.pin));}
 add("assembly","all 12 new private declarations accounted",reuse.new_private_declarations.length===12&&reuse.new_public_declarations.length===3&&ds.length===reuse.private_declarations.length+reuse.new_private_declarations.length+reuse.new_public_declarations.length);
 for(const d of [...reuse.new_private_declarations,...reuse.new_public_declarations]){
  const name=d.name.split(".").pop(),cd=byName[name];
  add("assembly",name+" full new declaration",!!cd&&cd.text===d.whole.trimEnd()&&pinEq(H(d.whole),d.pin));
 }
 add("adaptation","two exact new scalar statements /six frames",adapt.adaptations.length===2&&adapt.total_forward_frames===6&&adapt.new_statements===true&&adapt.old_diagnostic_reexecution===false);
 for(const ad of adapt.adaptations){
  const donor=i.donor_origins[ad.donor_file_key],old=P(donor.content).find(x=>x.name===ad.donor_name),cur=byName[ad.name];
  add("adaptation",ad.name+" complete donor/source frames",old.text===ad.before.trimEnd()&&cur.text===ad.after.trimEnd()&&pinEq(H(ad.before),ad.before_pin)&&pinEq(H(ad.after),ad.after_pin));
  let f=ad.before,b=ad.after;let unique=true;
  for(const x of ad.patches){if(f.split(x.before).length!==2)unique=false;f=f.replace(x.before,x.after);}
  for(const x of [...ad.patches].reverse()){if(b.split(x.after).length!==2)unique=false;b=b.replace(x.after,x.before);}
  add("adaptation",ad.name+" full forward inverse",unique&&f===ad.after&&b===ad.before&&ad.patches.length===3);
  add("adaptation",ad.name+" proof body exact",ad.before.slice(ad.before.indexOf(":= by"))===ad.after.slice(ad.after.indexOf(":= by")));
 }
 const inspect=doc("PUBLIC_API_INSPECTION.json"),po=i.public_origin,pd=P(po.content).find(x=>x.name===inspect.public_name);
 add("boundary","complete public TwoEleven origin authenticated",po.content===ai.public_api_inspection.content&&po.commit===inspect.commit&&po.path===inspect.path&&pinEq(H(po.content),inspect.pin)&&po.sha===inspect.pin.git_blob);
 add("boundary","exact public TwoEleven type",!!pd&&!pd.private&&pd.raw_type===inspect.type&&pd.raw_type.includes("(hv : Admissible V v) (hq : Admissible Q q)")&&pd.raw_type.includes("(hvq : ∀ i, i < Q → nextColumns v V i = q i)"));
 add("boundary","no public supplier copying or weakened guard",!s.includes("two_incoming_two_eleven_clock")&&inspect.imported_in_current===false&&history.accepted_public_continuation.current_call===false&&history.accepted_public_continuation.stronger_clock_required===true&&reuse.accepted_public_proof_copy===false);
 const txt=n=>byName[n].text;
 add("proof","typed NG zero/tenth scalar conjunction",txt("ng_one_one_zero_ten").includes("(hn : NgCell x 1 1 (10*t) l h)")&&txt("ng_one_one_zero_ten").includes("x = 9+5*t ∧ l = 1 ∧ h = 1")&&txt("ng_one_one_zero_ten").includes("refine ⟨?_,?_,?_⟩ <;> omega"));
 add("proof","typed fourteen scalar conjunction",txt("ng_one_one_fourteen").includes("x = 16 ∧ l = 1 ∧ h = 1")&&txt("ng_one_one_fourteen").includes("refine ⟨?_,?_,?_⟩ <;> omega"));
 add("proof","NG affine exact-nine wrap inequality retained",txt("nongrowing_five_seven_nine_affine").includes("obtain ⟨hp2,hle,hh3⟩ := ng_five_nine_third")&&txt("nongrowing_five_seven_nine_affine").includes("have hl3 : carry p 3 = 1 := by omega")&&txt("nongrowing_five_seven_nine_affine").includes("rcases hcases with rfl | rfl"));
 add("proof","growth second delayed actual cut retained",txt("growing_five_seven_base").includes("(carry p (L-1)) (carry p (L-2))")&&txt("growing_five_seven_base").includes("hl2b hh1b hh2b hlow hhigh he1.symm"));
 add("proof","growth fourteen exclusion bounded remainders",txt("growing_five_seven_nine_affine").includes("delayed_two_eleven_at_most_three")&&txt("growing_five_seven_nine_affine").includes("Nat.mod_lt _ (by decide)")&&txt("growing_five_seven_nine_affine").includes("have hbzero : b = 0 := by omega"));
 const z=txt(pub[0].name),ten=txt(pub[1].name),aff=txt(pub[2].name);
 add("proof","W=L orientation before width substitution",z.includes("have hWL : W = L := by\n    simpa only [nextWidth,if_pos hng] using hwidth.symm\n  subst hWL"));
 add("proof","five-three-zero width5 actual center",z.includes("have heven := ha.2.2.2.2 2 (by omega) (by omega)")&&z.includes("rw [hp2] at heven"));
 add("proof","five-three-zero growth impossibility same predecessor",z.includes("growing_five_three_impossible\n        (columnSum r L) L ha hL hg ht0 ht1"));
 for(const [n,t] of [["ten",ten],["affine",aff]]){
  add("proof",n+" growth L4 reflection",t.includes("have hs := columnSum_symmetric r L 1 (by omega)")&&t.includes("have hi : L-1-1 = 2 := by omega\n        rw [hi,hp1,hp2] at hs"));
  add("proof",n+" L5 center parity and shared cut",t.includes("have heven := ha.2.2.2.2 2 (by omega) (by omega)")&&t.includes("have hi : L-3 = 2 := by omega\n        rw [hi]"));
  add("proof",n+" L6 actual shared cut",t.includes("have hi : L-3 = 3 := by omega\n      rw [hi]"));
  add("proof",n+" all three growing bit witnesses are actual",t.includes("carry (columnSum r L) 2,\n      carry (columnSum r L) 3,carry (columnSum r L) (L-3),\n      hab,hcb,hhb"));
 }
 add("proof","NG b0 L5 typed contradiction",aff.includes("have hz2 : carry (columnSum r L) 2 = 0 := by\n          simpa only [hi] using hh3zero\n        rw [hl2] at hz2\n        omega"));
 add("proof","NG b0 L6 typed contradiction",aff.includes("have hz3 : carry (columnSum r L) 3 = 0 := by\n          simpa only [hi] using hh3zero\n        rw [hl3] at hz3\n        omega"));
 add("proof","exact both NG/G modes retained",maps.full_public_types[endpoints[1]].includes(") ∨\n       (carry")&&maps.full_public_types[endpoints[2]].includes(") ∨\n       (b = 0"));
 add("proof","both affine NG bit arms retained",maps.full_public_types[endpoints[2]].includes("[2,13,14+2*b]")&&maps.full_public_types[endpoints[2]].includes("= [0,1,1,b]")&&maps.full_public_types[endpoints[2]].includes("(b = 0 → 7 ≤ W)"));
 add("proof","exact parity/collision conditions exported",maps.full_public_types[endpoints[1]].includes("(L = 5 → c = 0 ∧ h = a)")&&maps.full_public_types[endpoints[2]].includes("(L = 5 → c = 1 ∧ h = a)")&&pub.slice(1).every(x=>x.raw_type.includes("(L = 6 → h = c)")));
 add("boundary","no occurrence or full-family exclusion claimed",history.occurrence_claim===false&&history.exclusion_of_all_five_targets===false);
 add("boundary","only source-only status throughout",api.native_acceptance===false&&checkpoint.native_acceptance===false&&receipt.native_acceptance===false&&ai.limitations.native_acceptance===false);
 add("boundary","current-source independence and donor overlap explicit",i.reviewer_independence.author!==i.reviewer_independence.reviewer&&i.reviewer_independence.disclosure.includes("eight literal private")&&ai.participation.R126.source_approval===false);
 const scalar=doc("NEW_SCALAR_RESULT.json");
 add("boundary","five new author scalar diagnostic only attributed",scalar.executions===1&&scalar.assignments===992&&scalar.antecedents===27&&scalar.failures===0&&i.reviewer_independence.scalar_diagnostic_invocations===0);
 add("publication","20 documentation additions /no source changes",i.pair_to_docs.files.length===20&&i.pair_to_docs.files.every(x=>x.status==="added"&&x.filename.startsWith(i.config.prefix+"/")&&!x.filename.includes("/sources/")));
 add("publication","receipt-only author final",i.docs_to_final.files.length===1&&i.docs_to_final.files[0].status==="added"&&i.docs_to_final.files[0].filename===i.config.prefix+"/PUBLICATION_READBACK.json");
 add("publication","candidate author receipt pair/doc identities",receipt.paired_source_commit===i.config.pair&&receipt.documentary_commit===i.config.docs&&receipt.paired_source_bytes_unchanged_after_pair===true);
 add("boundary","no prohibited reviewer operations",["source_edits","scalar_diagnostic_invocations","accepted_proof_reexecutions","native_actions","original_endpoint_requests","binary_reads","intake_invocations","ref_mutations"].every(k=>i.reviewer_independence[k]===0));
 return {schema:"p196-independent-five-three-seven-checks-v1",checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out,...maps,explicit_argument_counts:Object.fromEntries(Object.entries(argsMap).map(([k,v])=>[k,v.length])),argument_order:argsMap,type_pins:typePins,trimmed_type_pins:trimPins};
}
