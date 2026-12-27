function checkSource(I,H) {
 const checks=[],add=(name,ok)=>checks.push({name,pass:!!ok});
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const count=(s,t)=>s.split(t).length-1;
 const raw=(s,h)=>{const p=s.indexOf(h);if(p<0)throw Error(h);return s.slice(p+h.length,s.indexOf(":= by",p+h.length));};
 const decl=(s,n)=>{const p=s.indexOf("private theorem "+n+"\n");let q=s.indexOf("\nprivate ",p+1);if(q<0)q=s.indexOf("\ntheorem ",p+1);if(p<0||q<0)throw Error(n);return s.slice(p,q).trimEnd()+"\n";};
 const f=I.files,c=I.candidate,s=f.source.content,a=f.audit.content;
 add("input schema",I.schema==="p196-sixteen-nine-small-oldest-growth-author-input-v2");
 for(const [k,v]of Object.entries(f)){
  const p=H(v.content);
  add(k+" complete body hashes",eq(p,v.pin));
  add(k+" exact recorded leaf",v.binding.entry.sha===p.git_blob&&v.binding.entry.size===p.bytes);
  add(k+" complete retained path chain",v.binding.parents.length>0&&v.binding.parents.at(-1).entry.sha===p.git_blob&&v.binding.path.endsWith(v.binding.entry.path));
 }
 add("source and audit actual origin",f.source.binding.commit===c.source_origin&&f.audit.binding.commit===c.audit_origin);
 add("actual source sole parent",eq(I.publication.source_metadata.parents.map(x=>x.sha),[c.parent]));
 add("actual source tree",I.publication.source_metadata.tree.sha===c.tree);
 add("exact two added source files",I.publication.source_delta.length===2&&I.publication.source_delta.every(x=>x.status==="added")&&eq(I.publication.source_delta.map(x=>x.after.sha).sort(),[c.original_source_pin.git_blob,c.audit_pin.git_blob].sort()));
 add("one public endpoint",eq([...s.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),[c.endpoint]));
 add("six exact project imports",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[
 "P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.SixteenNineSmallClockCompleteProfile","P196.Actual196NongrowthAdjacency.TenNineOneIncomingProfile","P196.Direct196Nongrowth.FiveSmallIncoming","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Prefix10171.Branch1279.PhysicalTransport"]));
 add("full public raw type",raw(s,"theorem "+c.endpoint)===c.raw_type);
 add("expanded audit full type",raw(a,"example")===c.raw_type);
 add("full type pins",eq(H(c.raw_type),c.raw_type_pin)&&eq(H(c.raw_type.trim()),c.trimmed_type_pin));
 add("ten explicit callers",eq(c.callers,["k","W","u","d","hcanon","hW","hu","h0","h1","h2"])&&c.caller_count===10);
 add("audit complete application",a.includes("."+c.endpoint+" "+c.callers.join(" ")));
 add("audit exact import",a.startsWith("import "+c.module+"\n"));
 add("source and audit axiom prints",count(s,"#print axioms "+c.module+"."+c.endpoint)===1&&count(a,"#print axioms "+c.module+"."+c.endpoint)===1);
 for(const [n,d]of Object.entries(I.donors)){
  add("literal reuse "+n,decl(s,n)===d.body&&decl(f[d.source].content,n)===d.body&&eq(H(d.body),d.pin));
 }
 add("accepted high-transition donor",I.donors.high_transition.status==="ACCEPTED_LITERAL");
 add("pending c202 scalar donor qualification",I.donors.nongrowing_third_scalar.status==="SOURCE_ONLY_PENDING_LITERAL_NO_ACCEPTANCE_CLAIM"&&I.donors.growing_third_scalar.status==="SOURCE_ONLY_PENDING_LITERAL_NO_ACCEPTANCE_CLAIM");
 add("pending clock helper qualification",I.donors.canonical_clock_width_upper.status==="SOURCE_REVIEWED_NATIVE_PENDING_LITERAL");
 const old=raw(f.clock_source.content,"theorem "+c.old_endpoint);
 add("entire old raw type",old===c.parent_raw_type&&eq(H(old),c.parent_type_pin));
 add("single exact suffix",c.raw_type===old.slice(0,-1)+c.append+" "&&count(c.raw_type,c.append)===1);
 add("full old type inverse",c.raw_type.replace(c.append,"")===old);
 add("old five canonical rows and maps retained",count(old,"Canonical (orbit 196 (k-")===5&&count(old,"(∀ i : Nat, i < W")===5);
 add("conditional u2 only",c.append.startsWith(" ∧\n        (u = 2 →"));
 add("sixth canonical row exact clock",c.append.includes("Canonical (orbit 196 (k-6)) a L"));
 add("sixth SAME full join",c.append.includes("nextColumns (columnSum a L) L i = columnSum z (W-1) i"));
 add("sixth growth and exact width",c.append.includes("carry (columnSum a L) L = 1")&&c.append.includes("L+1 = W-1"));
 add("sixth complete cuts and alias",c.append.includes("[0,0,0,1]")&&c.append.includes("[1,1,1,b]")&&c.append.includes("(L = 6 → b = 1)"));
 const oldA=JSON.parse(f.old_acceptance.content);
 for(const [mod,key]of [["P196.Actual196NongrowthAdjacency.SixteenNineSmallFivePredecessorProfile","five_row_source"],["P196.Actual196NongrowthAdjacency.TenNineOneIncomingProfile","ten_nine_source"]]){
  const x=oldA.accepted.find(x=>x.module===mod);
  add(mod+" saved accepted source",x?.status==="STANDALONE_ACCEPTED_MODULE"&&x.source_sha256===f[key].pin.sha256&&x.source_bytes===f[key].pin.bytes);
  add(mod+" original full endpoint",x?.explicit_imported_types===1&&x.endpoints.length===1);
  add(mod+" three original pass stages",x?.stage_receipts.length===3&&x.stage_receipts.every(y=>y.status==="PASS"));
  add(mod+" original object only",x?.object.bytes>0&&/^[0-9a-f]{64}$/.test(x.object.sha256)&&x.old_module_builds===0&&x.old_module_replays===0);
 }
 const fs=JSON.parse(f.five_small_acceptance.content);
 add("FiveSmall accepted source",fs.status==="passed"&&fs.source.blob===f.five_small_source.pin.git_blob&&fs.source.sha256===f.five_small_source.pin.sha256);
 add("FiveSmall exact full audit",fs.imported_audit_source.blob===f.five_small_audit.pin.git_blob&&fs.imported_audit_source.sha256===f.five_small_audit.pin.sha256);
 add("FiveSmall original literal-null canonical key",fs.canonical_accepted_module_key===null&&fs.canonical_active_integration==="BLOCKED_SEPARATE_GATE_REQUIRED");
 add("FiveSmall no accepted rebuild",fs.same_object_preserved===true&&fs.accepted_dependency_rebuilds===0&&fs.accepted_dependency_replays===0);
 const ud=JSON.parse(f.provider_union94.content).providers.find(x=>x.module==="P196.Direct196Nongrowth.FiveSmallIncoming");
 add("receipt body bound by actual union manifest",ud.acceptance.record.git_blob===f.five_small_acceptance.pin.git_blob&&ud.acceptance.record.sha256===f.five_small_acceptance.pin.sha256&&ud.acceptance.record.bytes===f.five_small_acceptance.pin.bytes);
 add("receipt fallback is explicitly inherited",f.five_small_acceptance.binding.qualification==="INHERITED_EXACT_ACTUAL_CHAIN_FROM_PUBLISHED_RECEIVER_UNION94"&&I.receipt_route_qualification.current_metadata_route.includes("404"));
 add("receipt actual published manifest lineage",f.provider_union94.binding.commit==="92b631b115190544f79873c93784caa0ca68be52"&&f.five_small_acceptance.binding.published_binding_source.commit===f.provider_union94.binding.commit);
 const pc=I.accepted_dependency_custody.prefix_accepted_report;
 add("Prefix accepted source pin",pc.projection.module_source_hash===f.prefix_source.pin.sha256);
 add("Prefix original canonical record",pc.projection.status==="passed"&&pc.projection.accepted_module_key==="f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9");
 add("Prefix inherited projection qualification",pc.current_full_report_read===false&&pc.pin.bytes===4009636&&pc.pin.git_blob==="fe957dc781a172e73ced728f21e2f10a62d5a337");
 const ps=I.accepted_dependency_custody.physical_summary;
 add("Physical complete saved summary hash",eq(H(ps.content),ps.pin)&&ps.pin.git_blob===ps.ordinary_metadata_blob);
 const pj=JSON.parse(ps.content),pt=pj.targets.find(x=>x.module==="P196.Prefix10171.Branch1279.PhysicalTransport");
 add("Physical original accepted source",pj.status==="PASSED_TARGET_ONLY"&&pt.status==="PASSED"&&pt.source_sha256===f.physical_source.pin.sha256&&pj.source_commit===f.physical_source.binding.commit);
 add("Physical original object metadata",pt.object_sha256==="07d62ccc1e705ac6550fe0c748cffefe83c33516a8fc43caac26fd448f20ec8d");
 add("Foundation identical accepted source",I.accepted_dependency_custody.foundation_provider.source.sha256===f.foundation_source.pin.sha256);
 const cr=JSON.parse(f.clock_review.content);
 add("clock genuine/source identity",cr.status==="SOURCE_API_PASS_NATIVE_PENDING"&&cr.source_origin_commit===f.clock_source.binding.commit&&cr.native_acceptance===false);
 const calls=[
 "SixteenNineSmallClockCompleteProfile.actual196_sixteen_nine_small_clock_complete_profile",
 "TenNineOneIncomingProfile.actual196_ten_nine_one_incoming_profile",
 "Direct196Nongrowth.FiveSmallIncoming.five_small_incoming_cover",
 "DecimalPrefixObstruction.numeric_after_two_no_prefix",
 "P196.Prefix10171.Branch1279Transport.physical_step_of_orbit",
 "P196.Prefix10171.Branch1279Transport.physical_fourth_growth"];
 for(const x of calls)add("one direct public call "+x,count(s,x)===1);
 add("private cap explicit clock three",s.includes("(k W : Nat) (d : Nat → Nat) (hk : 3 ≤ k)"));
 add("private cap actual canonical predecessor",s.includes("canonical_exists (orbit 196 k)")&&s.includes("196 k p d L W hp hcanon"));
 add("private cap excludes actual 2,12,4",s.includes("196 k (by decide) (by omega) p L hp")&&s.includes("forbidden ⟨by omega,q0,q1,q2⟩"));
 add("private cap preserves upper ten",s.includes(": columnSum d W 3 ≤ 10 := by"));
 add("lower bound retains t/v reflected cuts",s.includes("(htH3 : carry t (W-3) = 1)")&&s.includes("(hvH3 : carry v (W-3) = 0)"));
 add("lower bound growing delayed index",s.includes("(hzH2 : carry z ((W-1)-2) = 0)")&&s.includes("(W-1)-3+1 = (W-1)-2"));
 add("nongrowing elimination uses SAME join",s.includes("have hjoined := hmapA 3 (by omega)"));
 add("sixth clock equality explicit",s.includes("have hclock : (k-5)-1 = k-6 := by omega"));
 add("clock bound uses sixth row",s.includes("canonical_clock_width_upper (k-6) L a hcanA"));
 add("full growing witness and corner returned",s.includes("hmapA,b,hb,hprefixA,hlowA,hhighA,hcorner"));
 add("source/audit strict settings",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&a.includes("set_option autoImplicit false")&&a.includes("set_option Elab.async false"));
 add("no placeholder or native computation",!(/\bsorry\b|\badmit\b|\baxiom\b|by_contra|native_decide|#eval/.test(s)));
 add("cap stays private",!(/^theorem actual_five_four_ten/m.test(s)));
 add("uncompiled and unselected",c.status==="SOURCE_ONLY_UNCOMPILED_GENUINE_PENDING"&&c.selected_for_native===false);
 add("all execution counters zero",Object.values(I.actions).every(x=>x===0));
 add("existing owner question preserved",I.ownership.pending_cap_supplier_question===true&&I.ownership.root_forward_lane.includes("No forward source or proof is imported."));
 add("historical unpublished check separate",I.recovery.historical_unpublished_author.checks_passed===126&&I.recovery.historical_unpublished_author.packet_publication===false);
 add("current immutable source unchanged after reset",I.recovery.source_pair===c.pair&&I.correction.before_pin.sha256==="11510e06924191dcf295278aa21086c7f8096b39a48c99ac656906a59cc13b9a");
 add("directed equality exact complete inverse",s.replace(I.correction.frame.after,I.correction.frame.before)===I.files.initial_source.content&&count(s,I.correction.frame.after)===1);
 add("directed equality source pins",eq(H(I.correction.before_source),I.correction.before_pin)&&eq(H(I.correction.after_source),I.correction.after_pin)&&s===I.correction.after_source);
 add("current correction actual sole parent",I.correction.metadata.parents.length===1&&I.correction.metadata.parents[0].sha===c.inputs_commit&&I.correction.metadata.sha===c.source_origin);
 add("current correction exact three paths",I.correction.actual_delta.length===3&&I.correction.actual_delta.filter(x=>x.status==="modified").length===1&&I.correction.actual_delta.filter(x=>x.status==="added").length===2);
 add("explicit equality used instead of bare subst",s.includes("  rcases hu2 with rfl\n")&&!s.includes("  subst u\n"));
 add("correction preventive not measured",I.correction.status==="PREVENTIVE_SOURCE_ONLY_NOT_A_MEASURED_FAILURE"&&I.correction.historical_static_checks.checks_passed===134);
 return {schema:"p196-sixteen-nine-small-oldest-growth-author-checks-v2",status:checks.every(x=>x.pass)?"STATIC_AUTHOR_PASS_NATIVE_PENDING":"AUTHOR_CHECK_FAILED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,lean_execution:false,scalar_enumeration:false,native_acceptance:false};
}

