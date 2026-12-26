function review(i,parse,pin){
const out=[],add=(name,pass)=>out.push({name,pass:!!pass}),s=i.source.content,a=i.audit.content,ds=parse(s),pub=ds.filter(x=>!x.private),api=i.api;
for(const role of ["source","audit"]){
 const r=i[role],p=pin(r.content),claim=api[role];
 for(const field of ["bytes","sha256","git_blob_sha1"])add(role+" complete "+field,p[field]===claim[field]&&p[field]===r[field]);
 add(role+" exact paired origin",r.commit===i.pair&&claim.commit===i.pair);
 add(role+" exact path",r.path===claim.path);
 add(role+" Git alias",claim.git_blob===claim.git_blob_sha1);
}
add("exact twenty declarations",ds.length===20);
add("eighteen private declarations",ds.filter(x=>x.private).length===18);
add("two complete public endpoints",pub.length===2&&pub.every((x,n)=>api.endpoints[n]===api.module+"."+x.name));
add("Foundation only",s.match(/^import .+$/gm)?.join("\n")==="import P196.Foundations.LychrelDigitSums");
add("single source namespace",s.match(/^namespace .+$/gm)?.join("\n")==="namespace "+api.module);
add("source namespace closes",s.endsWith("end "+api.module+"\n"));
add("source options fixed",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>s.includes("set_option "+x)));
add("no proof escape",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|sorryAx/.test(s));
add("two source FQN prints",(s.match(/^#print axioms .+$/gm)||[]).join("\n")===api.endpoints.map(x=>"#print axioms "+x).join("\n"));
add("prints inside source namespace",s.lastIndexOf("#print axioms")<s.lastIndexOf("end "+api.module));
add("audit exact import",a.match(/^import .+$/gm)?.join("\n")==="import "+api.module);
add("audit full2 prints",(a.match(/^#print axioms .+$/gm)||[]).join("\n")===api.endpoints.map(x=>"#print axioms "+x).join("\n"));
const ex=[...a.matchAll(/^example\b/gm)].map(x=>x.index);
add("two full audit examples",ex.length===2);
const maps={raw_public_types:{},raw_expanded_types:{},full_public_types:{},full_expanded_types:{}};

for(let n=0;n<2;n++){
 const ep=api.endpoints[n],p=pub[n],raw=p.header.slice(("theorem "+p.name).length),araw=a.slice(ex[n]+7,a.indexOf(":=",ex[n]));
 maps.raw_public_types[ep]=raw;maps.raw_expanded_types[ep]=araw;maps.full_public_types[ep]=raw.trim();maps.full_expanded_types[ep]=araw.trim();
 add("literal raw source/audit "+p.name,raw===araw);
 for(const name of Object.keys(maps))add("documentary "+name+" "+p.name,maps[name][ep]===api[name][ep]);
 add("complete nine callers "+p.name,api.explicit_argument_counts[ep]===9&&api.argument_order[ep].join(" ")==="k W d hk hcanon hW h0 h1 h2"&&a.includes(ep+" k W d hk hcanon hW h0 h1 h2"));
 add("actual positive-time width frame "+p.name,raw.startsWith("\n    (k W : Nat) (d : Nat → Nat)\n    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)"));
 add("actual predecessor all-column join "+p.name,raw.includes("Canonical (orbit 196 (k-1)) r L")&&raw.includes("(∀ i : Nat, i < W → nextColumns (columnSum r L) L i = columnSum d W i)"));
 add("exact complete type size "+p.name,pin(raw).bytes===[889,1342][n]&&pin(raw.trim()).bytes===[883,1336][n]);
}
add("twelve immediate donor blocks",i.reuse.donors.length===12);
const old=parse(i.immediate_donor.content);
for(const d of i.reuse.donors){
 const here=ds.find(x=>x.name===d.name),there=old.find(x=>x.name===d.name),origin=[i.immediate_donor,...i.prior_donors].find(x=>x.commit===d.prior_origin.commit&&x.path===d.prior_origin.path);
 add("literal current donor "+d.name,!!here&&here.private&&here.raw.trimEnd()===d.full_text);
 add("literal immediate source "+d.name,!!there&&there.raw.trimEnd()===d.full_text);
 const prior=origin&&parse(origin.content).find(x=>x.name===d.name);
 add("literal attributed prior source "+d.name,!!prior&&prior.raw.trimEnd()===d.full_text&&origin.git_blob_sha1===d.prior_origin.git_blob_sha1);
 add("donor source edit false "+d.name,d.source_edit===false);
}
for(const d of [i.immediate_donor,...i.prior_donors,i.foundation]){
 const p=pin(d.content);
 add("whole text bytes "+d.path,p.bytes===d.bytes);
 add("whole text SHA "+d.path,p.sha256===d.sha256);
 add("whole text Git "+d.path,p.git_blob_sha1===d.git_blob_sha1);
}

const peer=JSON.parse(i.donor_peer.content),pp=pin(i.donor_peer.content);
add("genuine donor report bytes",pp.bytes===56386);
add("genuine donor report SHA",pp.sha256==="ae14a131348550026eeb4cbc6566918fb2a0bd19365e26eb0800b99d9536988a");
add("genuine donor report Git",pp.git_blob_sha1==="2c665c5e7e9ea04218feb5519052602148eaa868");
add("genuine donor status",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING");
add("genuine donor exact current origin",peer.reviewed_commit===i.immediate_donor.commit&&peer.source.commit===i.immediate_donor.commit&&peer.source.sha256===i.immediate_donor.sha256);
add("genuine donor has no blocker",peer.checks_failed===0&&peer.blockers.length===0&&peer.native_acceptance===false);
add("current growing helper remains pending",i.reuse.donors.find(x=>x.name==="growing_five_nine_second").origin_status.includes("native pending"));
for(const name of ["folded_carry_transition","next_column_no_overflow","next_column_overflow_outer","folded_delay_update","folded_emission_overflow","carry_bounded","representation_next","columnSum_symmetric","decimalLength_of_canonical","value_injective"])add("actual Foundation API "+name,new RegExp("(?:theorem|def) "+name+"\\b").test(i.foundation.content));
add("new three scalar inventory",i.reuse.new_scalar_proofs.join("|")==="ng_five_nine_two_third|ng_five_nine_three_third|growing_five_nine_small_third");
add("new three profile inventory",i.reuse.new_local_profiles.join("|")==="nongrowing_five_nine_two_profile|nongrowing_five_nine_three_profile|growing_five_nine_small_profile");
for(const name of [...i.reuse.new_scalar_proofs,...i.reuse.new_local_profiles])add("new private body "+name,ds.some(x=>x.name===name&&x.private));
add("no imported donor module",i.reuse.direct_imports.join("|")==="P196.Foundations.LychrelDigitSums");
add("no scalar census claimed",i.reuse.scalar_census_invocations===0);
add("unaccepted source-only state",api.native_acceptance===false&&i.reuse.native_acceptance===false&&i.checkpoint.native_acceptance===false);
add("exact documentary pair",api.paired_source_commit===i.pair&&i.reuse.source_pair===i.pair&&i.checkpoint.pair===i.pair&&i.publication.source_pair===i.pair);
add("candidate final changes only documentation",i.candidate_compare.files.length===12&&i.candidate_compare.files.every(x=>!x.filename.includes("/sources/")&&["added","modified"].includes(x.status)));
add("candidate final same source audit",!i.candidate_compare.files.some(x=>/\.lean\.txt$/.test(x.filename)));
return {checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out,...maps};
}
