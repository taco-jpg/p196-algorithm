function validateRefined(files,H,D,sources) {
const checks=[]; const add=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});};
const manifest=JSON.parse(files["manifest.json"]);
for(const x of manifest.files){const s=files[x.path];add("file binding: "+x.path,typeof s==="string"&&H.utf8(s).length===x.bytes&&H.sha256(s)===x.sha256&&H.gitBlobOfText(s,H.utf8)===x.git_blob_computed);}
add("complete24 file packet",Object.keys(files).length===24&&manifest.files.length===23);
const source=files["RootEightPhaseFortyThreeSevenSevenSixtyRefined.lean"],clean=H.stripLeanCommentsAndStrings(source),parsed=H.inspectLeanSource(source);
add("six complete theorem bodies",Object.keys(parsed.declarations).length===6);
add("five exact public audits",JSON.stringify(parsed.audits)===JSON.stringify(["same_j_five_following","seven_seven_five_zero_impossible","seven_seven_sixty_refined","returning_phase43_seven_seven_sixty_refined","returning_phase12_two_second9_seven_seven_sixty_refined"].map(x=>"UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenSixtyRefined."+x)));
add("exact two imports",JSON.stringify(parsed.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenSixtySources","P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeFiveFollowing"]));
add("no placeholders custom axioms or bypass",!(/\b(sorry|admit|axiom|opaque|unsafe|native_decide)\b/.test(clean)));
add("no new bridge macro or arithmetic enumeration",!(/\bomega\b|mkPrivateNameCore|^macro\s/m.test(clean)));
for(const [a,b] of [["autoImplicit","false"],["Elab.async","false"],["maxRecDepth","10000"],["maxHeartbeats","4000000"]])add("preserved Lean option "+a,source.includes("set_option "+a+" "+b));
const contracts=JSON.parse(files["project_contracts.json"]);
for(const c of contracts){add("contract digest: "+c.name,H.sha256(c.text)===c.sha256);if(sources[c.module])add("current supplier complete contract: "+c.name,D(sources[c.module],c.name,c.kind)===c.text);}
for(const c of JSON.parse(files["standard_contracts.json"]))add("retained standard contract digest: "+c.name,H.sha256(c.text)===c.sha256);
for(const x of JSON.parse(files["supplier_bindings.json"])){if(sources[x.module]){const s=sources[x.module];add("recovered complete supplier binding: "+x.module,H.sha256(s)===x.sha256&&H.utf8(s).length===x.bytes&&H.gitBlobOfText(s,H.utf8)===x.git_blob_identity);}}
const parent=sources["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenSixtySources"];
for(const r of JSON.parse(files["parent_retention.json"])){
const old=D(parent,r.old_name,"header"),now=D(source,r.new_name,"header"),idx=old.lastIndexOf(" :\n");
add("whole exact old target: "+r.new_name,old.slice(idx+3,-2).trim()===r.whole_old_target);
add("same old premise prefix: "+r.new_name,now.startsWith(old.slice(0,idx).replace(r.old_name,r.new_name)));
add("literal complete parent first: "+r.new_name,now.includes("("+r.whole_old_target+") ∧ SevenSevenSixtyRefined Q"));
add("unchanged physical call: "+r.new_name,D(source,r.new_name,"body").includes("have hkeep := "+r.old_name));
}
const generic=D(source,"same_j_five_following","body");
add("same Y and S with full terminal10",generic.includes("hYword9 : Y=9::D")&&generic.includes("hSword5 : S=5::T")&&generic.includes("phase52FifteenResidual (9::D)=(5::T)++[10]"));
add("exact existing raw supplier reused",generic.includes("phase52_nine_five_following D T hD hT hmap"));
add("exact actual Q53 following tail transported",generic.includes("simpa only [h53,hSword5,List.tail_cons] using hraw.2.2"));
add("no physical K3 assumption or wrapper",!(/\bhk3\b|returning_phase43_three_/.test(clean)));
add("extra row contradicted on actual carry",source.includes("Nat.zero_ne_one (h0.symm.trans (hFollowing h5))"));
add("existing complete generic sixty supplier reused",source.includes("three_same_j_sixty_sources Q hgeneric.1 hFollowing h54 hHeads"));
add("86d30 complete peer exact",H.sha256(files["adopted_peers/86d30_env_review.json"])==="3c6d4f563d5c77ffe10073dd1fdf8d1c89a6a582bd02a9195a94f5f94bf5a11c");
return {status:checks.every(x=>x.pass)?"PASS":"FAIL",count:checks.length,failed:checks.filter(x=>!x.pass),checks};
}
