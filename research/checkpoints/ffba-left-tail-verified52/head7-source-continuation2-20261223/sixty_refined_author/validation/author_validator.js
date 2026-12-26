function validate(input,H,D) {
 const checks=[];
 const add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const s=input.source,p=input.pin;
 add("current source SHA",H.sha256(s)===p.sha256);
 add("current source byte length",H.utf8(s).length===p.bytes);
 add("computed Git source identity",H.gitBlobOfText(s,H.utf8)===p.git_blob_computed);
 const clean=H.stripLeanCommentsAndStrings(s);
 add("no proof placeholders or new axioms",!(/\b(sorry|admit|axiom|opaque|unsafe)\b/.test(clean)));
 add("no omega classifier or scalar enumeration",!(/\bomega\b/.test(clean)));
 add("no new private-name bridge alias",!(/mkPrivateNameCore|^macro\s/m.test(clean)));
 add("two exact direct imports",JSON.stringify([...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]))===JSON.stringify(input.imports));
 add("six theorem bodies",[...clean.matchAll(/^(?:private\s+)?theorem\s/gm)].length===6);
 add("one retained-result definition",[...clean.matchAll(/^abbrev\s/gm)].length===1);
 const audits=[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 add("five exact public audits",JSON.stringify(audits)===JSON.stringify(input.audits));
 for(const [option,value] of [["autoImplicit","false"],["Elab.async","false"],["maxRecDepth","10000"],["maxHeartbeats","4000000"]])
  add("unchanged source option "+option,s.includes("set_option "+option+" "+value));
 for(const c of input.contracts){
  const full=input.sources[c.module];
  add("full contract text "+c.name,D(full,c.name,c.kind)===c.text);
  add("contract hash "+c.name,H.sha256(c.text)===c.sha256);
  add("contract source pin "+c.name,H.sha256(full)===c.source_sha256);
  add("contract full source bytes "+c.name,H.utf8(full).length===c.source_bytes);
 }
 for(const b of input.bindings){
  const full=input.sources[b.module];
  add("supplier source SHA "+b.module,H.sha256(full)===b.sha256);
  add("supplier source Git "+b.module,H.gitBlobOfText(full,H.utf8)===b.git_blob_identity);
  add("supplier source bytes "+b.module,H.utf8(full).length===b.bytes);
 }
 for(const c of input.standards){
  const full=input.standard_sources[c.module];
  add("standard complete declaration "+c.name,full.includes(c.text));
  add("standard declaration hash "+c.name,H.sha256(c.text)===c.sha256);
  add("standard defining source pin "+c.name,H.sha256(full)===c.source_sha256);
 }
 for(const r of input.retention){
  const h=D(s,r.new_name,"header");
  add("literal whole parent first "+r.new_name,h.includes("("+r.whole_old_target+") ∧ SevenSevenSixtyRefined Q"));
  add("unchanged parent call "+r.new_name,D(s,r.new_name,"body").includes("have hkeep := "+r.old_name));
  add("whole parent constructor "+r.new_name,D(s,r.new_name,"body").includes("exact ⟨hkeep,hnew.2.2.2⟩"));
 }
 for(const name of ["FifteenNineSourceRows","ThreeSameJTrace","phase52FifteenResidual"])
  add("8898 migration exact consumed definition "+name,D(input.original_samej,name,"body")===D(input.corrected_samej,name,"body"));
 for(const x of input.original_samej.matchAll(/^(?:private\s+)?theorem\s+([A-Za-z0-9_]+)/gm))
  add("8898 migration original theorem header "+x[1],D(input.original_samej,x[1],"header")===D(input.corrected_samej,x[1],"header"));
 add("reused86d exact whole source SHA",H.sha256(input.raw_source)==="86d30c3b789388530afab7092ace162095ffb04015120f38f955bec19d048c39");
 add("reused86d exact whole peer SHA",H.sha256(input.raw_peer)==="3c6d4f563d5c77ffe10073dd1fdf8d1c89a6a582bd02a9195a94f5f94bf5a11c");
 add("raw peer exact subject",JSON.parse(input.raw_peer).subject.sha256===H.sha256(input.raw_source));
 const body=D(s,"same_j_five_following","body");
 add("actual source and target words retained",body.includes("hYword9 : Y=9::D")&&body.includes("hSword5 : S=5::T"));
 add("whole terminal10 map retained",body.includes("phase52FifteenResidual (9::D)=(5::T)++[10]"));
 add("existing raw theorem called on identical tails",body.includes("phase52_nine_five_following D T hD hT hmap"));
 add("actual Q53 following suffix transported",body.includes("simpa only [h53,hSword5,List.tail_cons] using hraw.2.2"));
 add("no K3 physical theorem or caller guard",!(/returning_phase43_three_|\bhk3\b/.test(clean)));
 add("old complete four-row supplier called",s.includes("three_same_j_sixty_sources Q hgeneric.1 hFollowing h54 hHeads"));
 add("extra case contradictory actual carry",s.includes("Nat.zero_ne_one (h0.symm.trans (hFollowing h5))"));
 const same=body.match(/obtain ⟨([\s\S]*?)⟩ := hSame/);
 add("all31 same-J witnesses and fields destructured",same&&same[1].split(",").length===31);
 const extra=D(s,"seven_seven_five_zero_impossible","body").match(/obtain ⟨([\s\S]*?)⟩ := hExtra/);
 add("all22 extra witnesses and fields destructured",extra&&extra[1].split(",").length===22);
 return {status:checks.every(x=>x.pass)?"PASS":"FAIL",checks:checks.length,failed:checks.filter(x=>!x.pass),results:checks,scope:"SOURCE_TEXT_HASH_API_PRESERVATION_ONLY_NO_LEAN_OR_SCALAR_EXECUTION"};
}
