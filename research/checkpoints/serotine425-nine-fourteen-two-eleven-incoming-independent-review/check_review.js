
function checkReview(I,unionText,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true}),F=I.files;
 const stable=x=>JSON.stringify(sort(x));function sort(x){return Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;}
 const eq=(a,b)=>stable(a)===stable(b),pin=(f,p)=>["bytes","sha256","git_blob"].every(k=>f.hash[k]===p[k]);
 for(const[n,f]of Object.entries(F))C("whole immutable input: "+n,f.complete===true&&eq(H(f.content),f.hash));
 C("complete retained provider union pin",pin({hash:H(unionText)},I.provider_union_origin));
 const source=F.current_source.content,audit=F.original_audit.content,old=F.original_source.content,donor=F.donor.content,api=JSON.parse(F.current_api.content),oldApi=JSON.parse(F.original_api.content),repair=JSON.parse(F.repair.content),provenance=JSON.parse(F["author_final/PROVENANCE.json"].content),status=JSON.parse(F["author_final/SOURCE_STATUS.json"].content);
 const ns="P196.Actual196NongrowthAdjacency.NineFourteenTwoElevenIncoming",short="actual196_nine_fourteen_two_plus_nine_incoming",ep=ns+"."+short;
 const decls=s=>[...s.matchAll(/^(?:(private) )?(def|theorem)\s+(\w+)/gm)].map(m=>({name:m[3],private:!!m[1],kind:m[2],at:m.index,end:m.index+m[0].length}));
 function block(s,n){const d=decls(s),i=d.findIndex(x=>x.name===n);if(i<0)throw Error(n);return s.slice(d[i].at,d[i+1]?.at??s.length);}
 C("current actual source authority",F.current_source.ref===I.source_commit&&pin(F.current_source,api.source));
 C("original actual audit authority",F.original_audit.ref===I.audit_commit&&pin(F.original_audit,api.audit));
 C("actual author sole current-source parent",I.metadata.author_final.sha===I.author_final&&I.metadata.author_final.parents.length===1&&I.metadata.author_final.parents[0].sha===I.source_commit);
 C("author final source whole literal",F["author_final/sources/NineFourteenTwoElevenIncoming.lean.txt"].content===source);
 C("author final audit whole literal",F["author_final/sources/ImportedAudit.lean.txt"].content===audit);
 C("author final API whole literal",F["author_final/API_BINDINGS.json"].content===F.current_api.content);
 C("one exact reversible repair",repair.frames.length===1&&old.split(repair.frames[0].before).length===2&&source.split(repair.frames[0].after).length===2&&old.replace(repair.frames[0].before,repair.frames[0].after)===source&&source.replace(repair.frames[0].after,repair.frames[0].before)===old);
 C("exact13-byte deletion",H(old).bytes-H(source).bytes===13&&repair.frames[0].before.replace("      decide\n","")===repair.frames[0].after);
 C("repair before/after complete pins",eq(H(old),repair.before)&&eq(H(source),repair.after));
 const current=decls(source),previous=decls(old),changed=[];
 C("whole25 declaration inventory",current.length===25&&current.filter(d=>d.private).length===24&&eq(current.map(d=>[d.name,d.kind,d.private]),previous.map(d=>[d.name,d.kind,d.private])));
 for(const d of current){const a=block(old,d.name),b=block(source,d.name);C("whole unchanged signature: "+d.name,a.slice(0,a.indexOf(":="))===b.slice(0,b.indexOf(":=")));if(a!==b)changed.push(d.name);}
 C("one private proof body changed",eq(changed,["growing_nine_fourteen_two_eleven_profile"]));
 C("whole public proof unchanged",block(old,short)===block(source,short));
 C("all original maps/callers unchanged",["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"].every(k=>eq(api[k],oldApi[k])));
 C("sixteen donor declarations",provenance.literal_private_helpers.length===16&&pin(F.donor,provenance.donor_source));
 for(const h of provenance.literal_private_helpers){const a=block(donor,h.name),b=block(source,h.name);C("literal donor proof: "+h.name,a===b&&pin({hash:H(a)},h));}
 C("no placeholder/new axiom/unsupported tactic",!/\b(?:sorry|admit|axiom|opaque|unsafe|native_decide|by_contra|norm_num)\b/.test(source+"\n"+audit));
 C("redundant exceptional decide removed",source.includes("      rw [hp3,hl3,hv0]\n    have hL9 :=")&&!source.includes("      rw [hp3,hl3,hv0]\n      decide"));
 C("exact Foundation/Prefix imports",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 C("exact namespace boundaries",eq([...source.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),[ns])&&eq([...source.matchAll(/^end (.+)$/gm)].map(m=>m[1]),[ns]));
 C("strict settings retained",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(s=>source.includes(s)));
 const pub=current.filter(d=>!d.private),ex=[...audit.matchAll(/^example\b/gm)];
 C("one full public endpoint",pub.length===1&&pub[0].name===short);C("one full expanded example",ex.length===1);
 const raw=source.slice(pub[0].end,source.indexOf(":=",pub[0].end)),araw=audit.slice(ex[0].index+ex[0][0].length,audit.indexOf(":=",ex[0].index));
 C("complete literal source/audit type",raw===araw&&H(raw).bytes===2248&&H(raw.trim()).bytes===2242);
 const maps={raw_public_types:{[ep]:raw},raw_expanded_types:{[ep]:araw},full_public_types:{[ep]:raw.trim()},full_expanded_types:{[ep]:araw.trim()}};
 for(const k of Object.keys(maps))C("complete exact API map: "+k,eq(api[k],maps[k]));
 const args=["k","W","a","b","d","hcanon","hW","hab","hbb","h0","h1","h2","h3"];
 C("thirteen precise callers",eq(api.argument_order,{[ep]:args})&&eq(api.explicit_argument_counts,{[ep]:13}));
 C("entire audit exact application",audit.slice(audit.indexOf(":=",ex[0].index),audit.indexOf("#print")).trim()===":= by\n  exact "+ep+"\n    "+args.join(" "));
 C("numeric explicit type counts",api.full_type_count===1&&api.full_endpoint_count===1&&api.explicit_imported_types===1);
 C("print namespace resolution",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[short])&&source.indexOf("#print axioms "+short)>source.indexOf("namespace "+ns)&&source.indexOf("#print axioms "+short)<source.indexOf("end "+ns)&&eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[ep]));

 C("same actual predecessor selected once",(block(source,short).match(/actual_predecessor k W d hk hcanon hW/g)||[]).length===1&&raw.includes("Canonical (orbit 196 (k-1)) p L"));
 C("all actual representation obligations",["Admissible L (columnSum p L) ∧ 7 ≤ L","nextWidth (columnSum p L) L = W","∀ i : Nat, i < W →","nextColumns (columnSum p L) L i = columnSum d W i","0 < k ∧ (k-1) < k"].every(s=>raw.includes(s)));
 C("all four same-array joins",(block(source,short).match(/have ho[0-3] := \(hjoin [0-3] \(by omega\)\)\.trans h[0-3]/g)||[]).length===4);
 C("both full width branches",raw.includes("L = W ∧ carry (columnSum p L) L = 0")&&raw.includes("L+1 = W ∧ carry (columnSum p L) L = 1 ∧ a = 1"));
 for(const [name,patterns]of [
 ["NG",["[4,17,5*a,3+10*(1-a)+5*b]","[0,0,1,0,1-a]","[0,1,0,1-a,1-b]","(L = 7 → b = 1)"]],
 ["normal G",["b = 0 ∧ ∃ u v w t : Nat","u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1 ∧ t ≤ 1","[18,5+9*u,6+9*v,1+9*w]","[0,1,u,v,w]","[1,u,v,w,t]","(L = 7 → w = 1 ∧ t = v)"]],
 ["exceptional G",["b = 1 ∧ ∃ u : Nat, u ≤ 1 ∧ 9 ≤ L","[18,5+9*u,6,9]","[0,1,u,0,0]","[1,u,0,1,1]"]]
 ])C("complete retained profile: "+name,patterns.every(p=>raw.includes(p)));
 const third=block(source,"ng_nine_fourteen_two_eleven_third_scalar"),gthird=block(source,"growing_nine_fourteen_eleven_third_scalar"),fourth=block(source,"growing_nine_fourteen_two_eleven_fourth_scalar");
 C("NG third correct incoming ports",third.includes("NgCell x 1 0 (2+9*a) l h")&&third.includes("x = 5*a ∧ l = 0 ∧ h = 1-a")&&third.includes("rcases haCases with rfl | rfl <;> rcases hlCases"));
 C("G third complete quotient/emission",gthird.includes("v = (x+w)/10")&&gthird.includes("11 = (x+u)%10+(5+9*u+v)%10")&&gthird.includes("x = 6+9*v"));
 C("G fourth preserves exceptional bit/ports",fourth.includes("w = (x+t)/10")&&fourth.includes("7+9*b = (x+v)%10+(6+9*v+w)%10")&&fourth.includes("b = 0 → x = 1+9*w")&&fourth.includes("b = 1 → x = 9 ∧ v = 0 ∧ w = 1 ∧ t = 1"));
 const ng=block(source,"nongrowing_nine_fourteen_two_eleven_profile"),gr=block(source,"growing_nine_fourteen_two_eleven_profile"),exception=block(source,"exceptional_growing_source_width_nine");
 C("complementary bit in reused NG fourth",["(p 3) (1-a) b _ _ (by omega) hbb","ng_cell p L 3 0 (1-a) (7+9*b)","change carry p 4 = 1-a","change carry p (L-4) = 1-b"].every(s=>ng.includes(s)));
 C("growing third range forces a1",["have hbounds := growing_nine_fourteen_third_bounds p L ha _hL hg h0 h1","have ha1 : a = 1 := by omega","have ho2 : nextColumns p L 2 = 11"].every(s=>gr.includes(s)));
 C("normal t=v uses actual overlapping carry",["change carry p (L-4) = v","have hind : L-4 = 3 := by omega","exact hl3"].every(s=>gr.includes(s)));
 C("exceptional actual low/high ports distinct",gr.includes("have hl4 : carry p 4 = 0")&&gr.includes("p L u ha _hL hub hp1 hp2six hp3 hl4 ht1"));
 C("all exceptional widths4 through8 treated",["L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8","ha.2.2.2.2 3","have hind : L-4 = 4 := by omega\n      rw [hind,hl4] at hh4"].every(s=>exception.includes(s)));
 C("NG widths4 through6 treated",block(source,"nongrowing_source_width_seven").includes("L = 4 ∨ L = 5 ∨ L = 6"));
 C("normal G widths4 through6 treated",block(source,"growing_source_width_seven").includes("L = 4 ∨ L = 5 ∨ L = 6"));
 for(const b of I.supplier_bindings)C("complete supplier: "+b.qualified_name,F.foundation.content.slice(b.offset,b.offset+b.text.trimEnd().length)===b.text.trimEnd()&&eq(H(b.text),b.pin));
 const union=JSON.parse(unionText);
 for(const[name,module]of [["foundation","P196.Foundations.LychrelDigitSums"],["prefix","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]]){
  const row=union.providers.find(r=>r.module===module);C("accepted direct provider exact source: "+name,row.source.bytes===F[name].hash.bytes&&row.source.sha256===F[name].hash.sha256&&row.accepted_key!==null&&row.object.bytes>0);
 }
 C("Foundation imports only Std",eq([...F.foundation.content.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["Std"]));
 C("Prefix imports only Foundation",eq([...F.prefix.content.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
 C("author evidence separate",JSON.parse(F["author_final/AUTHOR_CHECKS.json"].content).checks_passed===45&&JSON.parse(F["author_final/NEW_SCALAR_EVIDENCE.json"].content).reexecuted_after_shared_storage_reset===false);
 C("native acceptance not promoted",api.native_acceptance===false&&status.native_acceptance===false&&status.original196_status==="UNDECIDED");
 return {schema:"p196-task45-independent-source-api-checks-v1",checks,checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,check_count:checks.length,native_acceptance:false,scalar_census_replayed:false,full_types:maps,argument_order:{[ep]:args},explicit_argument_counts:{[ep]:13}};
}

if(typeof module!=="undefined")module.exports={checkReview};
