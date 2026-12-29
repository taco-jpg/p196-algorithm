function reviewSource(F,H) {
 const out=[]; const eq=(name,a,b)=>out.push({name,pass:JSON.stringify(a)===JSON.stringify(b)});
 const yes=(name,x)=>out.push({name,pass:!!x});
 const O=F.original,C=F.current,A=F.audit,D=JSON.parse(F.delta),J=JSON.parse(F.author),I=JSON.parse(F.intake);
 const oc=O.match(/^#(?:check|print axioms).*$/gm)||[],cc=C.match(/^#(?:check|print axioms).*$/gm)||[],ac=A.match(/^#(?:check|print axioms).*$/gm)||[];
 for(const [name,text,pin] of [["original source",O,D.original_source],["current source",C,D.current_source],["unchanged audit",A,D.audit_unchanged]])eq(name+" whole binding",H.fingerprint(text),pin);
 eq("original source authenticated identity",H.fingerprint(O).git_blob_sha1,"4ff695d9dcdc9a012815426849537d570baa3fd9");
 eq("full literal audit authenticated identity",H.fingerprint(A).git_blob_sha1,"65c19c0485990942bab6c94a4d57dda036647a63");
 eq("source sole import",C.match(/^import .*$/gm),["import OneEightLow111SmallSurvivorSuccessor"]);
 eq("source imports exact",C.match(/^import .*$/gm),O.match(/^import .*$/gm));
 eq("source query stream exact",cc,oc);eq("source outputs",cc.length,6);eq("full audit outputs",ac.length,6);
 eq("full audit literal declarations",(A.match(/^theorem literal_/gm)||[]).length,3);
 eq("new helper count", (D.inserted_private_helpers.match(/^private theorem /gm)||[]).length,15);
 eq("public replacement groups",D.public_proof_replacements.length,14);
 eq("affected declaration identity",D.affected_declaration,"same_small_four_low011_finite_support");
 eq("original affected declaration occurs once",O.split(D.complete_affected_original).length,2);
 eq("current affected declaration occurs once",C.split(D.complete_affected_current).length,2);
 eq("inserted helper block occurs once",C.split(D.inserted_private_helpers).length,2);
 eq("helper block adjacent before affected declaration",C.includes(D.inserted_private_helpers+D.complete_affected_current),true);
 let f=D.complete_affected_original;
 for(let k=0;k<D.public_proof_replacements.length;k++){
   const x=D.public_proof_replacements[k];eq("forward group "+k+" unique before",f.split(x.before).length,2);f=f.replace(x.before,x.after);
 }
 eq("fourteen forward groups recover entire new declaration",f,D.complete_affected_current);
 for(let k=D.public_proof_replacements.length-1;k>=0;k--){
   const x=D.public_proof_replacements[k];eq("inverse group "+k+" unique after",f.split(x.after).length,2);f=f.replace(x.after,x.before);
 }
 eq("fourteen inverse groups recover entire old declaration",f,D.complete_affected_original);
 eq("whole source forward",O.replace(D.complete_affected_original,D.inserted_private_helpers+D.complete_affected_current),C);
 eq("whole source inverse",C.replace(D.inserted_private_helpers,"").replace(D.complete_affected_current,D.complete_affected_original),O);
 const stripped=C.replace(D.inserted_private_helpers,"");
 const originalDecls=[...O.matchAll(/^(private\s+)?(theorem|def|lemma|structure|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
 const currentDecls=[...stripped.matchAll(/^(private\s+)?(theorem|def|lemma|structure|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
 eq("all original declaration names/order preserved",currentDecls.map(m=>m[3]),originalDecls.map(m=>m[3]));
 eq("original top-level declaration count",originalDecls.length,18);
 for(let k=0;k<originalDecls.length;k++){
   const om=originalDecls[k],cm=currentDecls[k],old=O.slice(om.index,originalDecls[k+1]?.index??O.length),cur=stripped.slice(cm.index,currentDecls[k+1]?.index??stripped.length);
   if(om[3]!==D.affected_declaration)eq("unchanged complete original declaration "+om[3],cur,old);
   const oh=old.slice(0,old.indexOf(":=")),ch=cur.slice(0,cur.indexOf(":="));
   eq("unchanged header "+om[3],ch,oh);
 }
 for(const p of D.public_headers){eq("recorded old public header "+p.name,p.original,p.current);yes("actual public header "+p.name,O.includes(p.original+":=")&&C.includes(p.current+":="));}
 eq("public theorem arity labels",J.expected_full_arities,[18,18,17]);
 const proof=D.complete_affected_current.slice(D.complete_affected_current.indexOf(":= by")+5);
 eq("remaining omega in changed public proof",(proof.match(/\bomega\b/g)||[]).length,0);
 eq("old finite result call byte exact",proof.slice(proof.indexOf("  have finite :=")),D.complete_affected_original.slice(D.complete_affected_original.indexOf("  have finite :=")));
 const frameOld=D.complete_affected_original.slice(D.complete_affected_original.indexOf("  have nextFrame"),D.complete_affected_original.indexOf("  have finite :="));
 const frameNew=D.complete_affected_current.slice(D.complete_affected_current.indexOf("  have nextFrame"),D.complete_affected_current.indexOf("  have finite :="));
 eq("SAME next frame exact",frameNew,frameOld);
 yes("SAME chosen base exact equality chain",proof.includes("(Nat.add_comm nextBase small).trans (emission.symm.trans uNine)"));
 yes("derived room still uses same original head",proof.includes("room_after_nonhead P W i hP inside hP0 notHead"));
 yes("derived base bound supplied to exact ancestor phase",proof.includes("hP room hGrowP hPU (small_four_repair_small_bound small smallChoices) matched).2"));
 yes("exact ancestor phase base bound input",F.ancestor.includes("(hBase : base ≤ 9) (hMatch : Matched A V i base)"));
 yes("ancestor lower and upper alternatives remain",F.ancestor.includes("(LowerMismatch A V (i + 1) ∧ P (i + 1) + 1 = base)")&&F.ancestor.includes("(UpperMismatch A V (i + 1) ∧ P (i + 1) = base + 10)"));
 eq("all source options exact",C.match(/^set_option .*$/gm),O.match(/^set_option .*$/gm));
 eq("no new axioms/unsafe/admit/sorry",/\b(?:sorry|admit|axiom|unsafe)\b/.test(D.inserted_private_helpers+proof),false);
 eq("no new imports inside helper/proof",/^\s*import\s/m.test(D.inserted_private_helpers+proof),false);
 eq("author status source-only",J.status,"SOURCE_ONLY_UNCOMPILED_GENUINE_SOURCE_REVIEW_AND_NATIVE_REQUIRED");
 eq("author has no current native",J.native,null);eq("author inferred tactic cause",J.tactic_level_cause_inferred,false);
 eq("diagnostic whole public receipt pin",H.fingerprint(F.receipt).git_blob_sha1,I.public_receipt.git_blob_sha1);
 eq("diagnostic marker pin",H.fingerprint(F.markers).git_blob_sha1,I.marker_identity.git_blob_sha1);
 const rows=F.markers.trimEnd().split("\n").map(JSON.parse);
 eq("actual diagnostic marker count",rows.length,34);
 eq("actual last marker",rows.at(-1),{sequence:33,phase:"BEFORE_DECLARATION",declaration:D.affected_declaration});
 eq("all marker sequence values",rows.map(r=>r.sequence),Array.from({length:34},(_,i)=>i));
 eq("previous public finite-exit theorem completed",rows[32],{sequence:32,phase:"AFTER_DECLARATION",declaration:"same_small_pair_low010_finite_high_exit"});
 eq("diagnostic no marked object admission",I.marked_object_admitted,false);
 eq("diagnostic no marked object reuse",I.marked_object_reusable,false);
 eq("diagnostic whole charge distinct",I.whole_wrapper_seconds,"634.730527989");
 eq("diagnostic leaf included",I.leaf_seconds_included,"600.035473486");
 yes("diagnostic no tactic-level cause",I.conclusion.includes("No tactic-level cause inferred."));
 return {schema:"p196-independent-231repair01-source-delta-checks-v1",checks:out,count:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass)};
}
