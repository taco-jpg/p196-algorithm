function review(i,parse,pin){
const out=[],add=(name,pass)=>out.push({name,pass:!!pass}),s=i.source.content,a=i.audit.content,ds=parse(s),pub=ds.filter(x=>!x.private),api=i.api;
const stable=x=>JSON.stringify(x&&typeof x==="object"?(Array.isArray(x)?x.map(y=>JSON.parse(stable(y))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(stable(x[k]))]))):x);
for(const role of ["source","audit"]){
 const r=i[role],p=pin(r.content),claim=api[role];
 for(const field of ["bytes","sha256"])add(role+" whole "+field,p[field]===claim[field]&&p[field]===r[field]);
 add(role+" whole Git",p.git_blob_sha1===claim.git_blob&&p.git_blob_sha1===r.git_blob_sha1&&p.git_blob_sha1===r.api_git_blob);
 add(role+" paired origin",r.commit===i.pair&&claim.commit===i.pair);
 add(role+" exact path",r.path===claim.path);
}
add("nineteen declarations",ds.length===19);
add("seventeen private declarations",ds.filter(x=>x.private).length===17);
add("exact ordered full2 endpoints",pub.length===2&&pub.every((x,n)=>api.ordered_public_endpoints[n]===api.module+"."+x.name));
add("two exact direct imports",stable(s.match(/^import .+$/gm))===stable(["import P196.Foundations.LychrelDigitSums","import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]));
add("single source namespace",(s.match(/^namespace .+$/gm)||[]).join("\n")==="namespace "+api.module);
add("source closing namespace",s.endsWith("end "+api.module+"\n"));
add("fixed source options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>s.includes("set_option "+x)));
add("no source escape",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|sorryAx/.test(s));
add("two complete source axiom prints",(s.match(/^#print axioms .+$/gm)||[]).join("\n")===api.ordered_public_endpoints.map(x=>"#print axioms "+x).join("\n"));
add("source prints inside namespace",s.lastIndexOf("#print axioms")<s.lastIndexOf("end "+api.module));
add("audit imports only selected module",(a.match(/^import .+$/gm)||[]).join("\n")==="import "+api.module);
add("two complete audit axiom prints",(a.match(/^#print axioms .+$/gm)||[]).join("\n")===api.ordered_public_endpoints.map(x=>"#print axioms "+x).join("\n"));
const ex=[...a.matchAll(/^example\b/gm)].map(x=>x.index),maps={raw_public_types:{},raw_expanded_types:{},full_public_types:{},full_expanded_types:{}};
add("two full audit examples",ex.length===2);

for(let n=0;n<2;n++){
 const ep=api.ordered_public_endpoints[n],p=pub[n],b=api.bindings[n],raw=p.header.slice(("theorem "+p.name).length),araw=a.slice(ex[n]+7,a.indexOf(":=",ex[n]));
 maps.raw_public_types[ep]=raw;maps.raw_expanded_types[ep]=araw;maps.full_public_types[ep]=raw.trim();maps.full_expanded_types[ep]=araw.trim();
 add("raw complete type equality "+p.name,raw===araw);
 for(const name of Object.keys(maps))add("documentary "+name+" "+p.name,maps[name][ep]===api[name][ep]);
 add("binding full raw types "+p.name,b.fqn===ep&&b.source_type_raw===raw&&b.audit_type_raw===araw);
 add("complete type byte counts "+p.name,pin(raw).bytes===[177,1031][n]&&pin(raw.trim()).bytes===[171,1025][n]&&b.type_raw_bytes===pin(raw).bytes&&b.type_trimmed_bytes===pin(raw.trim()).bytes);
 const args=n===0?"k W d hk hcanon hW h0 h1":"k W b d hk hcanon hW hb h0 h1 h2";
 add("literal full caller application "+p.name,b.arguments.join(" ")===args&&b.argument_count===[8,11][n]&&api.public_argument_counts[ep]===[8,11][n]&&a.includes(ep+" "+args));
}
add("wildcard has no third premise",!maps.raw_public_types[api.ordered_public_endpoints[0]].includes("h2")&&maps.raw_public_types[api.ordered_public_endpoints[0]].endsWith(": False "));
add("exact incoming positive predecessor clock",maps.raw_public_types[api.ordered_public_endpoints[1]].includes("(hk : 2 ≤ k)")&&maps.raw_public_types[api.ordered_public_endpoints[1]].includes("Canonical (orbit 196 (k-1)) a L"));
const reuse=i.reuse.private_literal_reuse;
add("fifteen literal donors",reuse.count===15&&reuse.donors.length===15);
for(const d of reuse.donors){
 const origin=i.donor_sources[d.source_key],od=origin&&parse(origin.content).find(x=>x.name===d.name),cd=ds.find(x=>x.name===d.name),p=pin(d.text);
 add("donor origin "+d.name,!!origin&&origin.commit===d.origin.commit&&origin.path===d.origin.path&&origin.git_blob_sha1===d.origin.git_blob);
 add("donor complete source body "+d.name,!!od&&od.raw.trimEnd()===d.text);
 add("current complete copied body "+d.name,!!cd&&cd.private&&cd.raw.trimEnd()===d.text);
 add("donor declared full pin "+d.name,p.bytes===d.bytes&&p.sha256===d.sha256&&p.git_blob_sha1===d.git_blob);
}
for(const [key,r] of Object.entries(i.donor_sources)){
 const p=pin(r.content),claim=reuse.source_bodies[key];
 add("donor whole bytes "+key,p.bytes===claim.bytes);
 add("donor whole SHA "+key,p.sha256===claim.sha256);
 add("donor whole Git "+key,p.git_blob_sha1===claim.git_blob);
}
const assembled=i.assembly.header+i.assembly.ordered_donors.map(x=>x.text).join(i.assembly.donor_separator)+i.assembly.suffix;
add("whole source assembly exact",assembled===s);
add("fifteen assembly donors",i.assembly.ordered_donors.length===15&&i.assembly.ordered_donors.every((x,n)=>x.name===reuse.donors[n].name&&x.text===reuse.donors[n].text));
add("exact four new declaration names",i.assembly.new_declarations.length===4&&i.assembly.new_declarations.map(x=>x.name).join("|")==="growing_seven_six_eleven_third|actual196_three_thirteen_impossible|growing_seven_six_eleven_profile|actual196_seven_six_eleven_affine_incoming_profile");
for(const d of i.assembly.new_declarations){
 const x=ds.find(x=>x.name===d.name),p=pin(d.full_declaration);
 add("new complete declaration "+d.name,!!x&&x.raw.trimEnd()===d.full_declaration&&x.private===d.private);
 add("new declaration pin "+d.name,p.bytes===d.bytes&&p.sha256===d.sha256&&p.git_blob_sha1===d.git_blob);
}

for(const [key,claim] of Object.entries(reuse.accepted_original_sources)){
 const saved=i.saved_modules.find(x=>x.module.module===claim.selected_module),origin=i.donor_sources[key];
 add("accepted donor original metadata "+key,!!saved&&saved.receipt_pin.commit===claim.commit&&saved.receipt_pin.path===claim.path&&saved.receipt_pin.sha256===claim.sha256&&saved.receipt_pin.git_blob_sha1===claim.git_blob);
 add("accepted donor complete selected record "+key,!!saved&&stable(saved.module)===stable(claim.accepted_record));
 add("accepted donor source identity "+key,claim.accepted_record.source_sha256===origin.sha256&&claim.accepted_record.source_bytes===origin.bytes);
 add("accepted donor three stages "+key,claim.accepted_record.status==="STANDALONE_ACCEPTED_MODULE"&&claim.accepted_record.stage_receipts.length===3&&claim.accepted_record.stage_receipts.every(x=>x.status==="PASS"));
 add("accepted donor cohort partition "+key,!!saved&&saved.saved_receipt_status===claim.original_cohort_status&&saved.receipt_checks_failed===0);
}
add("ElevenOne historical partial result preserved",reuse.accepted_original_sources.eleven_one.original_cohort_status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT");
const peer=JSON.parse(i.donor_peer.content),dp=pin(i.donor_peer.content),pc=reuse.source_reviewed_pending_donor.genuine_source_review;
add("genuine FiveNine report complete pin",dp.bytes===pc.bytes&&dp.sha256===pc.sha256&&dp.git_blob_sha1===pc.git_blob);
add("genuine FiveNine current reviewed source",peer.reviewed_commit===i.donor_sources.five.commit&&peer.source.sha256===i.donor_sources.five.sha256&&peer.source.git_blob_sha1===i.donor_sources.five.git_blob_sha1);
add("genuine FiveNine source pass",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.checks_failed===0&&peer.blockers.length===0);
add("historical FiveNine snapshot pending retained",reuse.source_reviewed_pending_donor.native_acceptance===false&&reuse.source_reviewed_pending_donor.imported===false&&peer.native_acceptance===false);
const fp=pin(i.foundation.content);
add("actual Foundation complete pin",fp.bytes===218799&&fp.sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"&&fp.git_blob_sha1==="8a865176625283648a8a20dd2411ed77670eb0a2");
for(const name of ["folded_carry_transition","next_column_no_overflow","next_column_overflow_outer","folded_delay_update","folded_emission_overflow","carry_bounded","representation_next","columnSum_symmetric","decimalLength_of_canonical","value_injective","canonical_exists"])add("actual Foundation API "+name,new RegExp("(?:theorem|def) "+name+"\\b").test(i.foundation.content));
const gp=pin(i.global_source.content),gs=i.reuse.public_supplier.source,gi=JSON.parse(i.global_intake.content),g=gi.modules.find(x=>x.module==="P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"),ip=pin(i.global_intake.content),ic=i.reuse.public_supplier.original_binding.intake_review;
add("saved Global source complete pin",gp.bytes===gs.bytes&&gp.sha256===gs.sha256&&gp.git_blob_sha1===gs.git_blob);
add("saved Global intake complete pin",ip.bytes===ic.bytes&&ip.sha256===ic.sha256&&ip.git_blob_sha1===ic.git_blob);
add("existing Global accepted intake status",gi.schema==="p196-outer-one-original-byte-intake-review-v1"&&gi.status==="ORIGINAL_BYTES_AND_SIX_NATIVE_RECEIPTS_VERIFIED"&&gi.checks_failed===0&&gi.blockers.length===0);
add("Global exact accepted source member",g.source.bytes===gp.bytes&&g.source.sha256===gp.sha256&&g.source.git_blob===gp.git_blob_sha1);
const gh=parse(i.global_source.content).find(x=>x.name==="actual196_outer_one_tail").header.slice("theorem actual196_outer_one_tail".length).trim();
add("Global exact used public type",gh===g.full_public_types[i.reuse.public_supplier.fqn]);
add("Global actual source projection",gh.includes("columnSum d W 1 ≤ 10")&&ds.find(x=>x.name==="actual196_three_thirteen_impossible").body.includes("have hcap := hglobal.1"));
add("Global SAME row caller",ds.find(x=>x.name==="actual196_three_thirteen_impossible").body.includes("(k-1) a L hprev hp0"));

add("Global accepted used axioms permitted",stable([...g.observed_axioms[i.reuse.public_supplier.fqn]].sort())===stable(["Classical.choice","Quot.sound","propext"]));
add("actual source source-only",api.native_acceptance===false&&i.reuse.native_acceptance===false&&i.checkpoint.native_acceptance===false);
add("paired documentary origins",i.reuse.source_origin.commit===i.pair&&i.reuse.audit_origin.commit===i.pair&&i.checkpoint.source_origin.commit===i.pair&&i.checkpoint.audit_origin.commit===i.pair);
add("no preceding-chain import",i.history.future_composition.imported_or_assumed===false&&!s.includes("import P196.Actual196NongrowthAdjacency.SixteenNine"));
add("preserved bit and all width conditionals",maps.full_public_types[api.ordered_public_endpoints[1]].includes("(hb : b ≤ 1)")&&maps.full_public_types[api.ordered_public_endpoints[1]].includes("(b = 0 → 7 ≤ W)")&&maps.full_public_types[api.ordered_public_endpoints[1]].includes("(L = 5 → b = 1 ∧ h = 1)")&&maps.full_public_types[api.ordered_public_endpoints[1]].includes("(L = 6 → h = 0)"));
add("preserved complete SAME column join",maps.full_public_types[api.ordered_public_endpoints[1]].includes("nextColumns (columnSum a L) L i = columnSum d W i"));
add("actual carried terminal h",pub[1].body.includes("carry (columnSum a L) (L-3),hh3"));
add("new scalar explicit conjunction",ds.find(x=>x.name==="growing_seven_six_eleven_third").body.includes("refine ⟨?_,?_⟩ <;> omega"));
add("no new scalar ambiguous subst",!i.assembly.new_declarations.some(x=>/\bsubst\b/.test(x.full_declaration)));
add("candidate final only eighteen documentary additions",i.candidate_compare.length===18&&i.candidate_compare.every(x=>x.status==="added"&&!x.path.includes("/sources/")));
return {checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out,...maps};
}
