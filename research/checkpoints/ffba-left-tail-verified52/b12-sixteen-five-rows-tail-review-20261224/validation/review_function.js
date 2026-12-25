const validateReview = function(d,H){
 const checks=[];function ck(id,value){checks.push({id,passed:!!value});if(!value)throw Error(id);}
 const docs=d.docs,s=docs["RootEightThirteenTwelveSixteenFiveRows.lean"],m=JSON.parse(docs["manifest.json"]),i=H.inspectLeanSource(s),intf=JSON.parse(docs["interface.json"]);
 ck("source pin",H.sha256(s)===m.source_sha256&&m.source_sha256==="4a78753e41e8bb2fda2af6186f5e5c1ee0141421dcbd284b7ed7db66c9413acc"&&H.utf8(s).length===11350);
 ck("three imports",JSON.stringify(i.imports)===JSON.stringify(m.imports)&&i.imports.length===3);
 ck("two audited endpoints",JSON.stringify(i.audits)===JSON.stringify(m.endpoints)&&i.audits.length===2);
 ck("six declaration headers",Object.keys(i.declarations).length===6);
 for(const [n,v] of Object.entries(i.declarations))ck("full header "+n,intf.all_headers[n.split(".").at(-1)]===v.header);
 ck("fourteen author members",Object.keys(docs).length===14&&m.files.length===13);
 for(const row of m.files)ck("exact manifest member "+row.path,H.sha256(docs[row.path])===row.sha256&&H.utf8(docs[row.path]).length===row.utf8_bytes);
 const dep=JSON.parse(docs["dependency_bindings.json"]);
 for(const r of dep.direct_imports){
  ck("source binding "+r.module,H.sha256(docs[r.path])===r.source_sha256&&H.gitBlobOfText(docs[r.path],H.utf8)===r.source_git_blob);
  ck("full review binding "+r.module,H.gitBlobOfText(docs[r.review_path],H.utf8)===r.review_git_blob);
 }
 const old=docs["support/RootEightThirteenTwelveSixteenFollowingCarry.lean"],oi=H.inspectLeanSource(old);
 const on="returning_phase10_twelve_one_sixteen_following_carry",nn="returning_phase10_twelve_one_sixteen_five_rows";
 const head=oi.declarations["UniformCapLeftTailDynamics."+on].header.replace(on,nn).replace(/\s*:=\s*$/,"");
 ck("complete73-field statement prefix",i.declarations["UniformCapLeftTailDynamics."+nn].header.startsWith(head+" ∧"));
 function body(text,name,next){return text.slice(text.indexOf("theorem "+name),text.indexOf("theorem "+next));}
 function tuple(text){return [...text.matchAll(/  exact ⟨([^⟩]*)⟩/g)].at(-1)[1].replace(/\s+/g,"").split(",");}
 const ot=tuple(body(old,on,"returning_phase10_twelve_one_sixteen_phase9_following_carry"));
 const nt=tuple(body(s,nn,"returning_phase10_twelve_one_sixteen_phase9_three_remaining"));
 ck("exact73-to74 constructor preservation",ot.length===73&&nt.length===74&&JSON.stringify(nt.slice(0,73))===JSON.stringify(ot)&&nt[73]==="hfive");
 for(const [term,file] of [["hhigh_refined","RootEightOpeningSixteenFiveExclusion"],["hnext_carry","RootEightOpeningSixteenSevenNextCarry"]]){
  const match=s.match(new RegExp("obtain ⟨([^⟩]+),"+term+"⟩")),t=tuple(docs["support/"+file+".lean"]);
  ck("161-field projection "+term,!!match&&match[1].split(",").length+1===161&&t.length===161&&t.at(-1)===term);
 }
 const high=s.match(/obtain ⟨([^⟩]+),hfset⟩/);
 ck("twenty-field conditional projection",!!high&&high[1].split(",").length+1===20);
 ck("same original Q7/F binding",s.includes("have hrow7' : Q 7=8::13::12::F")&&s.includes("simpa only [hUword,hu13,hv12] using h7word"));
 ck("same trace supplied to both early consumers",(s.match(/Q h F hrow7' R z hz hrow10 V B htrace h16/g)||[]).length===2);
 ck("genuine h7 carry first projection",s.includes("exact (hnext_carry h16 hseven).1"));
 ck("existing NineNextRows and three restrictions consumed",s.includes("obtain ⟨_,_,_,_,hrows,_⟩ := hsixteen h16")&&s.includes("_ _ _ _ _ hrows hnot2 (hnotnine h16) hseven"));
 const nine=[[2,0,5,0,9],[2,1,6,0,10],[3,0,7,0,11],[3,1,8,0,12],[6,1,14,1,9],[7,0,15,1,10],[7,1,16,1,11],[8,0,17,1,12],[8,1,18,1,13]];
 const literal=s.slice(s.indexOf("abbrev FiveRows"),s.indexOf("private theorem rows_of_nine"));
 const actual=[...literal.matchAll(/\(h=(\d+) ∧ c=(\d+) ∧ g=(\d+) ∧ k=(\d+) ∧ j=(\d+)\)/g)].map(x=>x.slice(1).map(Number));
 ck("five literal rows are exact existing-row restriction",actual.length===5&&JSON.stringify(actual)===JSON.stringify(nine.filter(([h,c,g,k,j])=>h!==2&&j!==9&&(h!==7||c===1))));
 ck("same Q9 offsets and genuine reverse inlet1",s.includes("simpa only [hDid] using hDset")&&s.includes("simpa only [hDid] using hfollowing hf16 hDcase"));
 ck("full terminal words retained",head.includes("phase8Residual E k x=D++[16]")&&head.includes("Q 10=R++[z,14]")&&head.includes("Q 11=(9::11::T)++[10]"));
 let inverse=d.current;const delta=JSON.parse(d.delta).affected_modules.find(x=>x.module==="RootEightThirteenTwelveSixteenFollowingCarry");
 ck("current FollowingCarry pin",H.sha256(d.current)==="341ca264e124342981d0d5c59c66a2d2b128d677a6df861c304939249d0a7790"&&H.utf8(d.current).length===29362);
 for(const r of [...delta.changes].reverse()){ck("unique carry-fold inverse "+r.site,inverse.split(r.after).length===2);inverse=inverse.replace(r.after,r.before);}
 ck("current FollowingCarry complete inverse",inverse===old);
 const ni=H.inspectLeanSource(d.current);
 ck("current FollowingCarry13 declarations",Object.keys(ni.declarations).length===13);
 for(const [n,v]of Object.entries(oi.declarations))ck("current FollowingCarry exact header "+n,ni.declarations[n]?.header===v.header);
 ck("current FollowingCarry imports and audits exact",JSON.stringify(ni.imports)===JSON.stringify(oi.imports)&&JSON.stringify(ni.audits)===JSON.stringify(oi.audits));
 ck("options unchanged",JSON.stringify(s.split("\n").filter(x=>x.startsWith("set_option ")))===JSON.stringify(old.split("\n").filter(x=>x.startsWith("set_option "))));
 ck("no proof escapes or unsupported tactic additions",!/\bsorry\b|\badmit\b|^\s*axiom\s|\bby_contra\b/m.test(s)&&!/\b(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add)/s.test(s));
 return {schema:"p196-five-rows-independent-source-validation/v1",status:"PASS",checks:checks.length,records:checks,execution_context:"CLOUD_V8_TEXT_DATA_ONLY",native_compiler_calls:0,numeric_proof_queries:0,accepted_replays:0};
};
