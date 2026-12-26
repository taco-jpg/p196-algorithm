function verifyRepair(i,parse,pin){
 const out=[],add=(name,pass)=>out.push({name,pass:!!pass}),old=i.old_source.content,next=i.new_source.content,oa=i.old_audit.content,na=i.new_audit.content,frame=i.frame;
 const before=parse(old),after=parse(next),name="one_seven_second_scalar",bd=before.find(x=>x.name===name),ad=after.find(x=>x.name===name);
 const trimBody=x=>x.text.slice(x.text.indexOf(":=")+2),peer=JSON.parse(i.prior_review.content),ep=peer.endpoints[0],oldPublic=before.filter(x=>!x.private),newPublic=after.filter(x=>!x.private);
 for(const role of ["old_source","old_audit","new_source","new_audit"]){
  const r=i[role],p=pin(r.content);
  for(const field of ["bytes","sha256","git_blob"])add(role+" exact "+field,p[field]===r[field]);
 }
 add("old source equals genuine reviewed source",i.old_source.sha256===peer.source.sha256&&i.old_source.git_blob===peer.source.git_blob_sha1);
 add("old audit equals genuine reviewed audit",i.old_audit.sha256===peer.audit.sha256&&i.old_audit.git_blob===peer.audit.git_blob_sha1);
 add("old paired source origin",i.old_source.commit==="459faa47062958bdecb4e0a981b0a9ba2c7cd331"&&peer.source.commit===i.old_source.commit);
 add("old paired audit origin",i.old_audit.commit===i.old_source.commit&&peer.audit.commit===i.old_audit.commit);
 add("exact unique original frame",old.split(frame.before).length===2);
 add("exact unique corrected frame",next.split(frame.after).length===2);
 add("whole-source forward exact",old.replace(frame.before,frame.after)===next);
 add("whole-source inverse exact",next.replace(frame.after,frame.before)===old);
 add("one added ASCII underscore only",frame.after===frame.before.replace("(hx : x ≤ 18)","(_hx : x ≤ 18)")&&pin(next).bytes===pin(old).bytes+1);
 add("line count preserved",old.split("\n").length===next.split("\n").length);
 add("diagnosed line changed exactly",old.split("\n")[114]==="    (x b c : Nat) (hx : x ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)"&&next.split("\n")[114]==="    (x b c : Nat) (_hx : x ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)");
 add("twelve declarations retained",before.length===12&&after.length===12);
 add("all declaration names/privacy/order retained",JSON.stringify(before.map(x=>[x.name,x.private,x.kind]))===JSON.stringify(after.map(x=>[x.name,x.private,x.kind])));
 add("changed declaration remains private",bd.private===true&&ad.private===true);
 add("private binder assumption retained exactly",ad.raw_type===bd.raw_type.replace("(hx : x ≤ 18)","(_hx : x ≤ 18)"));
 add("private proof body exact",trimBody(ad)===trimBody(bd));
 add("private binder unused in original proof",!/\bhx\b/.test(trimBody(bd)));
 add("renamed binder unused in identical proof",!/\b_hx\b/.test(trimBody(ad)));
 for(const d of before.filter(x=>x.name!==name)){
  const n=after.find(x=>x.name===d.name);
  add("complete unchanged declaration "+d.name,!!n&&n.text===d.text);
 }
 add("all twelve proof bodies exact",before.every(d=>trimBody(d)===trimBody(after.find(x=>x.name===d.name))));
 add("no named-argument caller for private hx",!/\(\s*hx\s*:=/.test(old));
 add("private call occurrence count preserved",(old.match(/\bone_seven_second_scalar\b/g)||[]).length===(next.match(/\bone_seven_second_scalar\b/g)||[]).length);
 add("whole source outside target declaration exact",old.replace(bd.text,"DECLARATION")===next.replace(ad.text,"DECLARATION"));
 add("all direct imports unchanged",JSON.stringify(old.match(/^import .+$/gm))===JSON.stringify(next.match(/^import .+$/gm)));
 add("all strict options unchanged",JSON.stringify(old.match(/^set_option .+$/gm))===JSON.stringify(next.match(/^set_option .+$/gm)));
 add("source axiom print unchanged",JSON.stringify(old.match(/^#print axioms .+$/gm))===JSON.stringify(next.match(/^#print axioms .+$/gm)));
 add("no escape introduced",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|sorryAx/.test(next));
 add("whole audit byte exact",oa===na&&pin(oa).git_blob===pin(na).git_blob);
 add("single complete public endpoint",oldPublic.length===1&&newPublic.length===1&&ep.endsWith("."+newPublic[0].name));
 add("public complete declaration exact",newPublic[0].text===oldPublic[0].text);
 add("public complete raw type exact",newPublic[0].raw_type===oldPublic[0].raw_type);
 const ex=na.indexOf("example"),araw=na.slice(ex+7,na.indexOf(":=",ex)),raw=newPublic[0].raw_type,trim=raw.trim(),args=["k","W","d","hk","hcanon","hW","h0","h1","h2","hlow","hhigh"];
 add("single expanded audit example",(na.match(/^example\b/gm)||[]).length===1);
 add("full raw source/audit equality",raw===araw);
 add("full trimmed source/audit equality",trim===araw.trim());
 add("genuine previous full public map preserved",peer.full_public_types[ep]===trim);
 add("genuine previous expanded map preserved",peer.full_expanded_types[ep]===araw.trim());
 add("exact eleven-argument audit application",na.includes(ep+" "+args.join(" ")));
 add("exact eleven caller inventory",peer.explicit_argument_counts[ep]===11&&JSON.stringify(peer.argument_order[ep])===JSON.stringify(args));
 add("audit imports only target",(na.match(/^import .+$/gm)||[]).join("\n")==="import P196.Actual196NongrowthAdjacency.OneSevenSixCarryPortIncomingProfile");
 return {checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out,endpoint:ep,argument_order:args,argument_count:11,raw_public_types:{[ep]:raw},raw_expanded_types:{[ep]:araw},full_public_types:{[ep]:trim},full_expanded_types:{[ep]:araw.trim()},raw_type_bytes:pin(raw).bytes,trimmed_type_bytes:pin(trim).bytes,native_acceptance:false};
}
