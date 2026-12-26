function reviewCore(i,H,P){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),s=i.source.content,a=i.audit.content,ds=P(s),donor=P(i.donor.content),pub=ds.filter(d=>!d.private),cfg=i.config;
 const stable=x=>JSON.stringify(x),norm=x=>x.replace(/\s+/g," ").trim(),body=d=>d.text.slice(d.text.indexOf(":=")+2),endpoint=cfg.module+"."+cfg.endpoint;
 for(const role of ["source","audit"]){
  const r=i[role],p=H(r.content);
  add(role+" complete UTF-8 read",r.complete_read===true&&r.encoding==="utf-8");
  add(role+" whole bytes",p.bytes===r.bytes);
  add(role+" whole SHA",p.sha256===r.sha256);
  add(role+" whole Git",p.git_blob===r.git_blob&&p.git_blob===r.sha);
  add(role+" actual paired origin",r.commit===cfg.pair);
  add(role+" exact paired path",r.path===cfg.prefix+"/sources/"+(role==="source"?cfg.source_name:"ImportedAudit.lean.txt"));
 }
 add("actual paired commit",i.pair_metadata.sha===cfg.pair);
 add("actual paired tree",i.pair_metadata.tree.sha===cfg.pair_tree);
 add("twelve complete source declarations",ds.length===12);
 add("eleven private declarations",ds.filter(d=>d.private).length===11);
 add("one full public theorem",pub.length===1&&pub[0].name===cfg.endpoint&&pub[0].kind==="theorem");
 add("Foundation-only import",stable(s.match(/^import .+$/gm))===stable(["import P196.Foundations.LychrelDigitSums"]));
 add("exact source namespace",stable(s.match(/^namespace .+$/gm))===stable(["namespace "+cfg.module]));
 add("source namespace closes",s.endsWith("end "+cfg.module+"\n"));
 for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])add("source option "+opt,s.includes("set_option "+opt)&&i.donor.content.includes("set_option "+opt));
 add("no source proof escape",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|sorryAx/.test(s));
 add("source exact axiom print",(s.match(/^#print axioms .+$/gm)||[]).join("\n")==="#print axioms "+endpoint);
 add("source print remains inside namespace",s.indexOf("#print axioms "+endpoint)<s.lastIndexOf("end "+cfg.module));
 add("audit imports only current module",(a.match(/^import .+$/gm)||[]).join("\n")==="import "+cfg.module);
 add("audit namespace exact",a.includes("namespace "+cfg.module+"Audit")&&a.endsWith("end "+cfg.module+"Audit\n"));
 add("one complete audit example",(a.match(/^example\b/gm)||[]).length===1);
 add("audit exact full axiom print",(a.match(/^#print axioms .+$/gm)||[]).join("\n")==="#print axioms "+endpoint);
 add("audit explicit full endpoint check",(a.match(/^#check .+$/gm)||[]).join("\n")==="#check @"+endpoint);
 const pos=s.indexOf("theorem "+cfg.endpoint)+("theorem "+cfg.endpoint).length,colonRaw=s.slice(pos,s.indexOf(":=",pos)),ap=a.indexOf("example")+7,colonAudit=a.slice(ap,a.indexOf(":=",ap));
 const raw=s.slice(pos,s.indexOf(" := by",pos)),araw=a.slice(ap,a.indexOf(" :=\n",ap));
 add("independent parser equals literal pre-colon slice",pub[0].raw_type===colonRaw);
 add("complete literal source/audit equality",colonRaw===colonAudit);
 add("literal pre-colon type bytes",H(colonRaw).bytes===1018);
 add("author delimiter convention exact",colonRaw===raw+" "&&colonAudit===araw+" ");
 add("author raw complete source/audit equality",raw===araw&&raw.startsWith("\n"));
 add("author raw type bytes",H(raw).bytes===1017);
 add("complete trimmed type bytes",H(raw.trim()).bytes===1012&&raw.trim()===colonRaw.trim());
 const balanced=t=>{const stack=[],pairs={")":"(","]":"[","}":"{"};for(const c of t){if("([{".includes(c))stack.push(c);else if(")]}".includes(c)){if(stack.pop()!==pairs[c])return false;}}return stack.length===0;};
 add("complete public delimiters balanced",balanced(raw));
 add("complete audit delimiters balanced",balanced(araw));
 const args=["k","W","d","hk","hcanon","hW","h0","h1","h2"];
 add("literal full nine-caller application",norm(a.slice(a.indexOf(":=",ap)+2,a.indexOf("#print axioms")) )===endpoint+" "+args.join(" "));

 add("positive current actual clock",raw.includes("(hk : 0 < k)")&&raw.includes("Canonical (orbit 196 k) d W"));
 add("initial width four retained as premise",raw.includes("(hW : 4 ≤ W)"));
 add("target exactly first three columns",raw.includes("columnSum d W 0 = 1")&&raw.includes("columnSum d W 1 = 4")&&raw.includes("columnSum d W 2 = 7"));
 add("no current carry port premise",!raw.slice(0,raw.indexOf("6 ≤ W")).includes("carry"));
 add("derived current width six",raw.includes("6 ≤ W ∧"));
 add("one SAME selected predecessor",raw.includes("∃ r : Nat → Nat, ∃ L b c h : Nat")&&raw.includes("Canonical (orbit 196 (k-1)) r L"));
 add("predecessor admissible and width five",raw.includes("Admissible L (columnSum r L) ∧ 5 ≤ L"));
 add("growing terminal and width identity",raw.includes("carry (columnSum r L) L = 1 ∧ L+1 = W"));
 add("full next width equality",raw.includes("nextWidth (columnSum r L) L = W"));
 add("full all-column SAME join",norm(raw).includes("(∀ i : Nat, i < W → nextColumns (columnSum r L) L i = columnSum d W i)"));
 add("all three selector bounds",raw.includes("b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1"));
 add("affine predecessor prefix",norm(raw).includes("[10, 3+9*b, 4+9*c]"));
 add("exact low carry cut",norm(raw).includes("[carry (columnSum r L) 0, carry (columnSum r L) 1, carry (columnSum r L) 2, carry (columnSum r L) 3] = [0, 1, b, c]"));
 add("exact reflected carry cut",norm(raw).includes("[carry (columnSum r L) L, carry (columnSum r L) (L-1), carry (columnSum r L) (L-2), carry (columnSum r L) (L-3)] = [1, b, c, h]"));
 add("both small predecessor overlaps retained",raw.includes("(L = 5 → c = 0 ∧ h = b) ∧ (L = 6 → h = c)"));
 const names=["nongrowing_outer_scalar","growing_outer_one_scalar","nongrowing_impossible","growing_emission","high_transition","same_canonical_columns","actual_predecessor","affine_low_carry"];
 add("eight exact first donor names",stable(ds.slice(0,8).map(d=>d.name))===stable(names)&&stable(donor.slice(0,8).map(d=>d.name))===stable(names));
 for(let n=0;n<8;n++){
  add("complete private donor "+names[n],ds[n].private&&donor[n].private&&ds[n].text===donor[n].text);
  add("complete donor header "+names[n],ds[n].raw_type===donor[n].raw_type);
 }
 const dp=H(i.donor.content);
 add("donor whole actual source pin",dp.bytes===12943&&dp.git_blob==="aeb901854d052ff87a6fbdca7382dfda6d279d44"&&dp.sha256==="1dbffee668721eb0c794d406ba7c4b1aaf01bd061aae8cc4de1f8aa3f15c46b1");
 add("donor exact accepted source packet locator",i.donor.commit===cfg.donor_commit&&i.donor.path===cfg.donor_path&&i.donor.sha===dp.git_blob);
 const receipt=JSON.parse(i.accepted_receipt.content),rp=H(i.accepted_receipt.content),accepted=receipt.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.OneSevenSixCarryPortIncomingProfile");
 add("complete saved original result pin",rp.bytes===140178&&rp.git_blob==="a6b1d91444b13db9820b6cf46116e57361423925"&&rp.sha256==="3598955ba6f7864ac835af3469dc5c0ab1d3eb5d1894dd475409fb2682a559db");
 add("saved original full-cohort result",receipt.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&receipt.checks_passed===531&&receipt.checks_failed===0&&receipt.blockers.length===0);
 add("accepted donor exact selected record",stable(accepted)===stable(i.accepted_donor_record));
 add("accepted donor actual packet equality",accepted.original_source_packet_commit===i.donor.commit);
 add("accepted donor complete source byte equality",accepted.source_bytes===dp.bytes&&accepted.source_sha256===dp.sha256);
 add("accepted donor three stages",accepted.status==="STANDALONE_ACCEPTED_MODULE"&&accepted.stage_receipts.length===3&&accepted.stage_receipts.every(x=>x.status==="PASS"));
 add("accepted donor full public audit",accepted.explicit_imported_types===1&&accepted.endpoints.length===1);
 add("accepted donor standard axiom set",stable([...accepted.observed_axioms[accepted.endpoints[0]]].sort())===stable(["Classical.choice","Quot.sound","propext"]));
 add("accepted donor no old proof reexecution credit",accepted.old_module_builds===0&&accepted.old_module_replays===0&&accepted.old_mathematical_credit===0);

 const ns=ds.slice(8),get=n=>ds.find(d=>d.name===n);
 add("exact four new declarations",stable(ns.map(d=>d.name))===stable(["one_four_second_scalar","one_four_seven_third_scalar","growing_one_four_seven",cfg.endpoint]));
 const second=get("one_four_second_scalar"),third=get("one_four_seven_third_scalar"),profile=get("growing_one_four_seven"),pb=body(pub[0]);
 add("second scalar complete exact interface",norm(second.raw_type)==="(x b c : Nat) (_hx : x ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1) (hback : b = (x+c)/10) (hout : (x+1)%10 + (10+b)%10 = 4) : x = 3+9*b");
 add("third scalar complete exact interface",norm(third.raw_type)==="(x b c h : Nat) (_hx : x ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1) (hh : h ≤ 1) (hback : c = (x+h)/10) (hout : (x+b)%10 + (3+9*b+c)%10 = 7) : x = 4+9*c");
 add("both unused bounds retained with underscore",second.raw_type.includes("(_hx : x ≤ 18)")&&third.raw_type.includes("(_hx : x ≤ 18)"));
 add("second scalar splits both bounded bits",body(second).includes("rcases hbCases with rfl | rfl")&&body(second).includes("rcases hcCases with rfl | rfl"));
 add("third scalar splits all three bounded bits",["hbCases","hcCases","hhCases"].every(x=>body(third).includes("rcases "+x+" with rfl | rfl")));
 add("new scalar tactics preserve carry and emission hypotheses",body(second).includes("at hback hout")&&body(third).includes("at hback hout"));
 add("private profile retains both low affine identities",profile.raw_type.includes("carry p 2 = carry p (L-1)")&&profile.raw_type.includes("carry p 3 = carry p (L-2)"));
 add("private profile returns six explicit facts",body(profile).includes("exact ⟨hp0, hl1, hp1, hp2, hl2, hl3⟩"));
 add("private profile uses both high transitions",body(profile).includes("high_transition p L 1 ha")&&body(profile).includes("high_transition p L 2 ha"));
 add("private profile uses correct affine low carry calls",body(profile).includes("affine_low_carry 3 (carry p (L-1)) 1")&&body(profile).includes("affine_low_carry 4 (carry p (L-2)) (carry p (L-1))"));
 add("current width four reflection uses actual digits",pb.includes("have h14 : d 1 + d 2 = 4")&&pb.includes("have h24 : d 2 + d 1 = 7"));
 add("current width five parity uses actual center",pb.includes("have h25 : d 2 + d 2 = 7"));
 add("only widths four and five excluded in initial bound",pb.includes("have hcases : W = 4 ∨ W = 5"));
 add("actual predecessor uses supplied SAME canonical row",pb.includes("actual_predecessor k W d hk hcanon (by omega)"));
 for(let j=0;j<3;j++)add("current column "+j+" uses actual full join",pb.includes("(hcols "+j+" (by omega)).trans h"+j));
 add("nongrowing alternative discharged through literal accepted helper",pb.includes("exact nongrowing_impossible (columnSum r L) L ha hng hout0"));
 add("terminal carry derived from actual bound",pb.includes("carry_bounded (columnSum r L) L ha.2.2.1 L (Nat.le_refl L)")&&pb.includes("have hg : carry (columnSum r L) L = 1 := by omega"));
 add("growing width orientation explicit",pb.includes("have hLW : L+1 = W")&&pb.includes("simpa only [nextWidth, if_neg hngFalse] using hwidth"));
 add("private profile applied to SAME predecessor",pb.includes("growing_one_four_seven (columnSum r L) L ha hL hg hout0 hout1 hout2"));
 for(const j of [1,2,3])add("actual reflected carry bound "+j,pb.includes("carry_bounded (columnSum r L) L ha.2.2.1 (L-"+j+") (Nat.sub_le L "+j+")"));
 add("predecessor width five center parity explicit",pb.includes("have hcentral : columnSum r L 2 = r 2 + r 2")&&pb.includes("hcentral.symm.trans hp2"));
 add("predecessor width five c equals zero derived",pb.includes("have hc0 : carry (columnSum r L) (L-2) = 0 := by omega"));
 add("predecessor width five shared index two explicit",pb.includes("have hindex : L-3 = 2 := by omega")&&pb.includes("exact ⟨hc0, by simpa only [hindex] using hl2⟩"));
 add("predecessor width six shared index three explicit",pb.includes("have hindex : L-3 = 3 := by omega")&&pb.includes("simpa only [hindex] using hl3"));
 add("witnesses are actual carry values on same r L",pb.includes("r, L, carry (columnSum r L) (L-1),")&&pb.includes("carry (columnSum r L) (L-2), carry (columnSum r L) (L-3),"));
 add("all canonical width and all-column fields returned",pb.includes("hr, ha, by omega, hg, hLW, hwidth, hcols, hb, hc, hh"));
 add("both overlap implications returned",pb.includes("hfive, hsix⟩"));
 add("new proof contains no equality subst",ns.every(d=>!/\bsubst\b/.test(d.text)));
 add("public conclusion is necessary existential profile",raw.includes("∃ r")&&!raw.includes(": False")&&!raw.includes("¬"));
 return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,
 full_public_types:{[endpoint]:raw.trim()},full_expanded_types:{[endpoint]:araw.trim()},
 raw_public_types:{[endpoint]:raw},raw_expanded_types:{[endpoint]:araw},
 literal_pre_colon_public_types:{[endpoint]:colonRaw},literal_pre_colon_audit_types:{[endpoint]:colonAudit},
 explicit_argument_counts:{[endpoint]:9},argument_order:{[endpoint]:args},
 exact_private_donors:names.map((name,n)=>({name,pin:H(ds[n].text),text:ds[n].text})),
 accepted_donor:accepted};
}

function reviewDocuments(i,H,P,core){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),stable=x=>JSON.stringify(x),cfg=i.config,files=i.docs;
 const ar=JSON.parse(files["AUTHOR_REVIEW.json"].content),ai=JSON.parse(files["INPUTS.json"].content),pr=JSON.parse(files["PROVENANCE.json"].content),diag=JSON.parse(files["SCALAR_DIAGNOSTIC.json"].content),rec=JSON.parse(files["RECOVERY.json"].content);
 const endpoint=cfg.module+"."+cfg.endpoint,raw=core.raw_public_types[endpoint],names=core.exact_private_donors.map(x=>x.name);
 const expectedNames=["AUTHOR_REVIEW.json","INPUTS.json","PROVENANCE.json","README.md","RECOVERY.json","SCALAR_DIAGNOSTIC.json","author_source_review.js","evidence_utilities.js","scalar_diagnostic.js"];
 add("nine complete author documents",stable(Object.keys(files).sort())===stable([...expectedNames].sort()));
 for(const name of expectedNames){
  const r=files[name],pin=H(r.content);
  add("document actual whole pin "+name,pin.bytes===r.metadata.size&&pin.git_blob===r.metadata.sha&&pin.sha256===r.sha256);
  add("document exact complete origin "+name,r.complete_read===true&&r.commit===cfg.docs&&r.path===cfg.prefix+"/"+name);
 }
 add("author source status native pending",ar.status==="AUTHOR_SOURCE_PASS_NATIVE_PENDING"&&ar.native_verified===false);
 add("author actual pair and public endpoint",ar.source_pair===cfg.pair&&ar.module===cfg.module&&ar.endpoint===cfg.endpoint);
 for(const role of ["source","audit"]){
  const actual=H(i[role].content),claim=ar[role];
  add("author exact "+role+" pin",actual.bytes===claim.bytes&&actual.sha256===claim.sha256&&actual.git_blob===claim.git_blob_sha);
  add("input full "+role+" unchanged",ai[role]===i[role].content&&ai[role+"Readback"]===i[role].content);
  add("provenance exact "+role+" pin",stable(pr.pins[role])===stable(claim)&&stable(ai.pins[role])===stable(claim));
 }
 add("author complete raw type matches actual interval",ar.public_type===raw);
 const tp=H(raw);
 add("author raw type complete pin",tp.bytes===ar.public_type_pin.bytes&&tp.sha256===ar.public_type_pin.sha256&&tp.git_blob===ar.public_type_pin.git_blob_sha);
 add("all raw type pin claims equal",stable(ar.public_type_pin)===stable(pr.pins.publicType)&&stable(ar.public_type_pin)===stable(ai.pins.publicType));
 add("author all nine actual caller names",stable(ar.explicit_callers)===stable(core.argument_order[endpoint]));
 add("author literal donor names exact",stable(ar.literal_private_reuse)===stable(names)&&stable(ai.reused)===stable(names));
 add("author complete donor source exact",ai.donor===i.donor.content);
 add("author selected accepted donor record exact",stable(ai.acceptedDonor)===stable(i.accepted_donor_record)&&stable(pr.accepted_donor)===stable(i.accepted_donor_record));
 add("author donor original evidence exact",pr.donor_evidence_commit===i.accepted_receipt.commit&&i.accepted_receipt.path===pr.donor_evidence_prefix+"/ORIGINAL_RESULT.json");
 add("author donor blob exact",pr.donor_blob===i.donor.git_blob);
 add("author current review assignment explicit",pr.genuine_reviewer==="incoming_repair_gate");
 add("author current native false",pr.native_verified===false);
 add("author historical checks preserved separately",ar.checks_passed===36&&ar.checks_failed===0&&ar.checks.length===36&&ar.checks.every(x=>x.pass===true));
 add("author checks do not establish native status",ar.verification_limits.includes("no Lean execution"));
 add("author input exact source pair",ai.pairCommit===cfg.pair&&ai.commit.sha===cfg.pair&&pr.pair.sha===cfg.pair);
 add("author input exact original parent",ai.parentCommit===i.pair_metadata.parents[0].sha);
 add("author declared two actual source paths",stable([...ai.sourcePaths].sort())===stable([i.source.path,i.audit.path].sort()));
 add("author source delta exactly two additions",ai.delta.changes.length===2&&ai.delta.changes.every(x=>x.old===null&&ai.sourcePaths.includes(x.path)));
 add("author diagnostic saved across all three bindings",stable(diag)===stable(ar.new_scalar_diagnostic)&&stable(diag)===stable(ai.diagnostic));
 add("saved diagnostic explicitly computational only",diag.status==="COMPUTATIONAL_DIAGNOSTIC_ONLY"&&diag.lean_established===false);
 add("saved diagnostic exactly one new run",diag.run_count===1&&pr.new_scalar_runs===1&&diag.assignments===228&&diag.antecedents===12&&diag.failures===0);
 add("saved diagnostic two current cell names",stable(diag.cells.map(x=>x.name))===stable(["one_four_second_scalar","one_four_seven_third_scalar"]));
 add("saved diagnostic no accepted proof execution",diag.old_proofs_reexecuted===0&&pr.old_native_replays===0&&pr.original_endpoint_requests===0);
 add("README exact delimiter conventions",files["README.md"].content.includes("excluding the leading space of the delimiter")&&files["README.md"].content.includes("1017")&&files["README.md"].content.includes("1018")&&files["README.md"].content.includes("1012"));
 add("README current fixed THREE separate",files["README.md"].content.includes("does not enlarge the current fixed THREE"));
 add("original196 unresolved",ar.original196_status==="UNDECIDED"&&rec.original196_status==="UNDECIDED");

 const q=i.publication,paths=["research","checkpoints",cfg.prefix.split("/").pop()],key=e=>e?stable({mode:e.mode,type:e.type,sha:e.sha}):null;
 function diff(a,b){const am=new Map(a.tree.map(x=>[x.path,x])),bm=new Map(b.tree.map(x=>[x.path,x]));return [...new Set([...am.keys(),...bm.keys()])].sort().filter(x=>key(am.get(x))!==key(bm.get(x))).map(path=>({path,status:!am.has(path)?"added":!bm.has(path)?"removed":"modified",before:am.get(path)||null,after:bm.get(path)||null}));}
 add("actual pair parent and tree connected",q.parent_metadata.sha===i.pair_metadata.parents[0].sha&&q.parent_metadata.tree.sha===q.parent_tree_chain[0].sha);
 add("actual pair has sole preserved source parent",i.pair_metadata.parents.length===1&&i.pair_metadata.parents[0].sha==="693ae0f215770d33699a980bddd0bb987ae8703e");
 for(const [label,chain]of [["parent",q.parent_tree_chain],["pair",q.pair_tree_chain],["docs",q.docs_tree_chain],["final",q.final_tree_chain]])add(label+" complete Git tree levels",chain.every(x=>x.truncated===false&&Array.isArray(x.tree)));
 const pd=q.parent_tree_chain.map((x,n)=>diff(x,q.pair_tree_chain[n])),dd=q.pair_tree_chain.slice(0,4).map((x,n)=>diff(x,q.docs_tree_chain[n])),fd=q.docs_tree_chain.map((x,n)=>diff(x,q.final_tree_chain[n]));
 add("actual source pair changes only new directory",pd.every((d,n)=>d.length===1&&d[0].path===paths[n]&&d[0].status===(n===2?"added":"modified")));
 add("actual paired directory only sources",q.pair_tree_chain[3].tree.length===1&&q.pair_tree_chain[3].tree[0].path==="sources"&&q.pair_tree_chain[3].tree[0].sha===q.pair_tree_chain[4].sha);
 add("actual source directory exactly two files",q.pair_tree_chain[4].tree.length===2);
 for(const role of ["source","audit"]){
  const r=i[role],name=r.path.split("/").pop(),e=q.pair_tree_chain[4].tree.find(x=>x.path===name);
  add(role+" actual immutable path pin",!!e&&e.type==="blob"&&e.mode==="100644"&&e.sha===r.git_blob&&e.size===r.bytes);
 }
 add("actual docs commit tree",i.docs_metadata.sha===cfg.docs&&i.docs_metadata.tree.sha===cfg.docs_tree&&q.docs_tree_chain[0].sha===cfg.docs_tree);
 add("actual docs two-parent amendment",stable(i.docs_metadata.parents.map(x=>x.sha))===stable([i.pair_metadata.parents[0].sha,cfg.pair]));
 add("actual docs only current prefix ancestors changed",dd.slice(0,3).every((d,n)=>d.length===1&&d[0].path===paths[n]&&d[0].status==="modified"));
 add("actual nine documentary additions",dd[3].length===9&&dd[3].every(d=>d.status==="added"&&expectedNames.includes(d.path)));
 add("actual source subtree unchanged in documentation",q.docs_tree_chain[3].tree.find(x=>x.path==="sources").sha===q.pair_tree_chain[4].sha);
 add("actual final commit and tree",q.final_metadata.sha===cfg.final&&q.final_metadata.tree.sha===cfg.final_tree&&q.final_tree_chain[0].sha===cfg.final_tree);
 add("actual final two parents not sole-parent assumption",stable(q.final_metadata.parents.map(x=>x.sha))===stable([cfg.pair,cfg.docs]));
 add("actual final only current prefix ancestors changed",fd.slice(0,3).every((d,n)=>d.length===1&&d[0].path===paths[n]&&d[0].status==="modified"));
 add("actual final sole receipt tree addition",fd[3].length===1&&fd[3][0].path==="PUBLICATION_READBACK.json"&&fd[3][0].status==="added");
 add("complete independently computed tree deltas match saved input",stable(pd)===stable(q.actual_deltas.pair)&&stable(dd)===stable(q.actual_deltas.docs)&&stable(fd)===stable(q.actual_deltas.final));

 const rr=q.author_receipt,rrp=H(rr.content),rrj=JSON.parse(rr.content),re=q.final_tree_chain[3].tree.find(x=>x.path==="PUBLICATION_READBACK.json");
 add("complete author receipt actual pin",rrp.bytes===334683&&rrp.git_blob==="11ff514d9dbea6bbe0dae85591910d1942cecf2a"&&rrp.sha256==="9e15aab77c58206a3608ea5ed68401b35de94cf2c8bebeed760072d7abccd2fb");
 add("complete author receipt actual path",rr.complete_read===true&&rr.commit===cfg.final&&rr.path===cfg.prefix+"/PUBLICATION_READBACK.json"&&re.sha===rrp.git_blob&&re.size===rrp.bytes);
 add("author receipt source/docs actual commits",rrj.source_pair.sha===cfg.pair&&rrj.docs_commit.sha===cfg.docs);
 add("author complete source/audit readbacks",rrj.source_complete_exact===true&&rrj.audit_complete_exact===true);
 add("author nine complete document readbacks",rrj.docs_complete_readbacks.length===9&&rrj.docs_complete_readbacks.every(x=>x.exact===true));
 for(const r of rrj.docs_complete_readbacks){const name=r.path.split("/").pop(),actual=files[name];add("author receipt document pin "+name,!!actual&&actual.bytes===r.bytes&&actual.sha256===r.sha256&&actual.git_blob===r.git_blob_sha);}
 add("author failed sole-parent publications retained",rrj.failed_requested_parent_publications.length===2&&rrj.amendment.includes("404/no-SHA")&&rrj.amendment.includes("actual parents"));
 add("author receipt source-only counters",rrj.author_checks===36&&rrj.author_failures===0&&rrj.scalar_diagnostic_runs===1&&rrj.native_runs===0&&rrj.original_endpoint_requests===0);
 return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
function reviewCurrent(i,H,P){
 const core=reviewCore(i,H,P),docs=reviewDocuments(i,H,P,core),checks=[...core.checks,...docs.checks];
 return {...core,checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,current_source_checks:core.checks_passed,current_document_checks:docs.checks_passed};
}

