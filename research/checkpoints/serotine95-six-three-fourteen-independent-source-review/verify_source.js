function verifySixThreeFourteenSource(I,U,G,declarations,binderNames){
 "use strict";
 const checks=[],norm=v=>v&&typeof v==="object"?Array.isArray(v)?v.map(norm):Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),check=(id,ok,evidence)=>checks.push({id,status:ok?"PASS":"FAIL",...(evidence===undefined?{}:{evidence})});
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};},three=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob||x.git_blob_sha1}),F=I.files,J=k=>JSON.parse(F[k].content),H={},A=J("api"),R=J("reuse"),Y=J("history"),SA=J("assembly"),CP=J("checkpoint"),src=F.source.content,aud=F.audit.content;
 for(const[k,v]of Object.entries(F)){H[k]=pin(v.content);check("actual complete UTF-8 "+k,H[k].git_blob===v.sha,{commit:v.commit,path:v.path,...H[k],retrieval_mode:v.retrieval_mode||"current complete immutable read"});}
 const module="P196.Actual196NongrowthAdjacency.SixThreeFourteenFourPredecessorProfile",name="actual196_six_three_fourteen_four_predecessor_profile",endpoint=module+"."+name,ds=declarations(src),pub=ds.filter(x=>x.kind==="theorem"&&!x.private),ex=[...aud.matchAll(/(?:^|\n)example([\s\S]*?):=/g)],get=n=>ds.find(x=>x.name===n),compact=t=>t.replace(/\s+/g,"");
 check("exact actual paired origins",F.source.commit===I.config.pair&&F.audit.commit===I.config.pair&&A.reviewed_commit===I.config.pair&&A.source.commit===I.config.pair&&A.audit.commit===I.config.pair);
 for(const role of ["source","audit"])check("complete current role pin "+role,eq(three(A[role]),H[role])&&A[role].path===F[role].path&&A[role].git_blob_sha1===H[role].git_blob);
 check("pair commit and source tree",I.metadata.pair.sha===I.config.pair&&I.metadata.pair.tree.sha===CP.tree&&CP.pair===I.config.pair);
 check("documentation and receipt genealogy",I.metadata.docs.parents.length===1&&I.metadata.docs.parents[0].sha===I.config.pair&&I.metadata.final.parents.length===1&&I.metadata.final.parents[0].sha===I.config.docs);
 for(const role of ["source","audit"]){const name=F[role].path.split("/").at(-1),p=I.metadata.pair_sources.find(x=>x.name===name),q=I.metadata.final_sources.find(x=>x.name===name);check("final source unchanged "+role,p.sha===q.sha&&q.sha===H[role].git_blob&&p.size===H[role].bytes&&q.size===H[role].bytes);}
 check("one full public theorem and audit",pub.length===1&&pub[0].name===name&&ex.length===1&&eq(A.endpoints,[endpoint])&&A.module===module);
 const raw=pub[0].raw_type,expanded=ex[0][1],args=binderNames(raw);
 check("all nine caller names and order",eq(args,["k","W","d","hk","hcanon","hW","h0","h1","h2"])&&A.explicit_argument_counts[endpoint]===9&&eq(A.argument_order[endpoint],args));
 check("raw source and audit type identity",raw===expanded&&A.raw_public_types[endpoint]===raw&&A.raw_expanded_types[endpoint]===expanded&&A.raw_public_and_audit_byte_identical===true);
 check("full literal public/audit maps",raw.trim()===expanded.trim()&&A.full_public_types[endpoint]===raw.trim()&&A.full_expanded_types[endpoint]===expanded.trim()&&A.full_expanded_audit_matches_public_type_byte_for_byte===true);
 check("complete imported theorem application",aud.includes("exact "+endpoint+" "+args.join(" ")));
 check("exact sole direct import",eq([...src.matchAll(/^import ([^\r\n]+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"])&&eq(A.direct_imports,["P196.Foundations.LychrelDigitSums"])&&eq(R.direct_imports,["P196.Foundations.LychrelDigitSums"]));
 check("audit imports only reviewed module",eq([...aud.matchAll(/^import ([^\r\n]+)$/gm)].map(x=>x[1]),[module]));
 for(const opt of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])check("literal source/audit option "+opt,src.includes(opt)&&aud.includes(opt));
 check("one exact FQN axiom command",eq([...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[endpoint])&&eq([...aud.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[endpoint])&&eq(A.source_axiom_commands,["#print axioms "+endpoint])&&eq(A.audit_axiom_commands,["#print axioms "+endpoint]));
 check("source print inside module namespace",src.indexOf("namespace "+module)>=0&&src.lastIndexOf("#print axioms ")<src.lastIndexOf("end "+module));
 check("no omitted proof or unchecked declaration",!/\b(sorry|admit|native_decide|unsafe|run_tac)\b/.test(src)&&!/(?:^|\n)\s*(?:axiom|opaque)\s/.test(src));
 check("exact public hypotheses and result guard",compact(raw).startsWith("(kW:Nat)(d:Nat→Nat)(hk:4≤k)(hcanon:Canonical(orbit196k)dW)(hW:4≤W)(h0:columnSumdW0=6)(h1:columnSumdW1=3)(h2:columnSumdW2=14):7≤W∧∃rsuv:Nat→Nat,∃h:Nat,h≤1∧"));
 const donorKeys=["threefour_donor","tenfour_donor","eleven_donor","outer_donor"],donorBindings=[];
 check("exact nineteen literal donor selection",R.literal_helpers.length===19&&new Set(R.literal_helpers.map(x=>x.name)).size===19&&ds.filter(x=>x.private).length===28&&ds.length===29);
 for(const x of R.literal_helpers){
  const k=donorKeys.find(k=>F[k].commit===x.origin.commit&&F[k].path===x.origin.path),a=get(x.name),b=declarations(F[k].content).find(d=>d.name===x.name);
  check("authenticated donor source "+x.name,eq(three(x.origin),H[k]));
  check("complete exact donor declaration "+x.name,a.private===true&&b.private===true&&a.text===b.text&&src.includes(x.full_declaration)&&F[k].content.includes(x.full_declaration)&&eq(pin(x.full_declaration),three(x)));
  donorBindings.push({name:x.name,origin:{commit:F[k].commit,path:F[k].path,...H[k]},declaration:pin(a.text),credited_frame:pin(x.full_declaration),complete_declaration_exact:true});
 }
 const newNames=["ng_zero_one_fourteen","ng_zero_one_one","ng_one_one_seventeen","growing_ten_second","growing_eighteen_third","incoming_six_three_fourteen","incoming_three_one_seventeen","incoming_one_ten_eighteen","incoming_ten_eighteen_eighteen",name];
 check("exact new declaration partition",eq(ds.filter(x=>!R.literal_helpers.some(h=>h.name===x.name)).map(x=>x.name),newNames)&&eq(R.new_private_scalar_names,newNames.slice(0,5)));
 check("no scalar census or failed OneNine helper reuse",R.new_scalar_census_executions===0&&R.repeated_old_scalar_census_executions===0&&R.failed_one_nine_helper_used===false&&!src.includes("seven_third_after_seventeen"));
 check("complete assembly text",SA.segments.map(x=>x.text).join("")===src&&SA.assembled_text_matches_source===true&&SA.baseline_source_modified===false);
 let off=0;for(let i=0;i<SA.segments.length;i++){const x=SA.segments[i];check("complete assembly segment "+i,x.start_utf16===off&&src.slice(off,off+x.text.length)===x.text&&eq(pin(x.text),three(x)));off+=x.text.length;}
 check("assembly spans full source",off===src.length&&SA.segments.filter(x=>x.role==="literal_donor").length===19);
 const fd=declarations(F.foundation.content),fn=n=>fd.find(x=>x.name===n);
 check("actual Foundation source pin",eq(H.foundation,three(R.accepted_foundation))&&F.foundation.commit===R.accepted_foundation.commit&&F.foundation.path===R.accepted_foundation.path);
 for(const n of ["Admissible","columnSum_symmetric","carry_bounded","folded_carry_transition","next_column_no_overflow","next_column_overflow_outer","folded_delay_update","folded_emission_overflow","folded_emission_no_overflow","nextWidth","representation_next","canonical_exists","canonical_admissible","value_injective","decimalLength_of_canonical"])check("actual Foundation API exists "+n,!!fn(n));
 check("Foundation center parity and reflection retained",compact(fn("Admissible").text).includes("(∀i,i<L→qi=q(L-1-i))∧(∀i,i<L→i=L-1-i→qi%2=0)"));
 check("Foundation two exact carry quotient equations",compact(fn("folded_carry_transition").raw_type).includes("carryq(i+1)=(qi+carryqi)/10∧carryq(L-i)=(qi+carryq(L-1-i))/10"));
 check("Foundation width clock definition",compact(fn("nextWidth").text).endsWith("ifcarryqL=0thenLelseL+1"));
 const ngResults=[
 ["ng_zero_one_fourteen","NgCellx0114ah","x=17∧a=1∧h=0"],
 ["ng_zero_one_one","NgCellx011ah","x=10∧a=1∧h=1"],
 ["ng_one_one_seventeen","NgCellx1117ah","x=18∧a=1∧h=0"]
 ];
 for(const[n,h,result]of ngResults){const d=get(n),s=compact(d.text);check("exact new nongrowing scalar "+n,compact(d.raw_type).includes(h)&&compact(d.raw_type).endsWith(":"+result)&&s.includes("rcaseshnwith⟨_hx,_ha,_hh,_hl,_hu,_he⟩")&&s.includes("refine⟨?_,?_,?_⟩<;>omega"));}
 for(const[n,delay,out]of [["growing_ten_second",10,10],["growing_eighteen_third",18,18]]){
  const d=get(n),t=compact(d.text),h=compact(d.raw_type);
  check("correlated growing scalar full assumptions "+n,h.includes("(_hx:x≤18)(_ha:a≤1)(hh:h≤1)(_hj:j≤1)(_hl:a=(x+1)/10)(_hb:h=(x+j)/10)")&&h.includes("(_he:(x+1)%10+("+delay+"+h)%10="+out+")")&&h.endsWith(":x=18∧a=1∧h=1"));
  check("explicit reflected-bit proof branches "+n,t.includes("havehhcase:h=0∨h=1:=byomega")&&t.includes("rcaseshhcasewithrfl|rfl")&&t.includes("refine⟨?_,?_,rfl⟩<;>omega")&&!t.includes("simp_all")&&!t.includes("decide"));
 }
 const rows=[
 {n:1,d:"r",w:"W",target:"d",tw:"W",clock:0,prefix:[3,1,17],low:[0,0,0,1],high:[0,0,1,0]},
 {n:2,d:"s",w:"W",target:"r",tw:"W",clock:0,prefix:[1,10,18],low:[0,0,1,1],high:[0,1,1,0]},
 {n:3,d:"u",w:"(W-1)",target:"s",tw:"W",clock:1,prefix:[10,18,18],low:[0,1,1,1],high:[1,1,1,"h"]},
 {n:4,d:"v",w:"(W-1)",target:"u",tw:"(W-1)",clock:0,prefix:[5,9,9],low:[0,0,0,0],high:[0,0,0,0]}
 ];
 check("author history agrees with independent row inventory",eq(Y.rows,rows)&&Y.field_count===32);
 const fields=[];for(const r of rows){
  const p="(columnSum "+r.d+" "+r.w+")",high=j=>j===0?r.w:r.w==="W"?"(W-"+j+")":"((W-1)-"+j+")";
  const rr=[
   ["canonical","Canonical (orbit 196 (k-"+r.n+")) "+r.d+" "+r.w],
   ["admissible","Admissible "+r.w+" "+p],
   ["clock","carry "+p+" "+r.w+" = "+r.clock],
   ["width","nextWidth "+p+" "+r.w+" = "+r.tw],
   ["full_join","(∀ i : Nat, i < "+r.tw+" → nextColumns "+p+" "+r.w+" i = columnSum "+r.target+" "+r.tw+" i)"],
   ["prefix","["+[0,1,2].map(i=>p+" "+i).join(",")+"] = ["+r.prefix.join(",")+"]"],
   ["low","["+[0,1,2,3].map(i=>"carry "+p+" "+i).join(",")+"] = ["+r.low.join(",")+"]"],
   ["high","["+[0,1,2,3].map(i=>"carry "+p+" "+high(i)).join(",")+"] = ["+r.high.join(",")+"]"]
  ];for(const[k,value]of rr){fields.push({row:r.d,field:k,expression:value});check("SAME row field "+r.d+"/"+k,compact(raw).includes(compact(value)));}
 }
 const proof=pub[0].text.slice(pub[0].text.indexOf(":= by")),pc=compact(proof);
 check("all four literal canonical predecessor applications",pc.includes("actual_predecessorkWd(byomega)hcanonhW5")&&pc.includes("actual_predecessor(k-1)Wr(byomega)hrhW5")&&pc.includes("actual_predecessor(k-2)Ws(byomega)hshW5")&&pc.includes("actual_predecessor(k-3)(W-1)u(byomega)hu(byomega)"));
 check("width4 original reflection discharge",pc.includes("columnSum_symmetricdW1(byomega)")&&pc.includes("havehi:W-1-1=2:=byomega")&&pc.includes("rw[hi,h1,h2]aths"));
 check("width5 actual first-row center parity",pc.includes("by_caseshfive:W=5")&&pc.includes("haveheven:=har.2.2.2.22(byomega)(byomega)")&&pc.includes("rw[hr2]atheven"));
 check("width6 exact same carry collision",pc.includes("by_caseshsix:W=6")&&pc.includes("havehi:W-3=3:=byomega")&&pc.includes("rw[hi]athrh3")&&pc.includes("hrl3"));
 check("width7 derived before fourth predecessor",proof.indexOf("have hW7 : 7 ≤ W")<proof.indexOf("actual_predecessor (k-3)")&&proof.includes("have hPplus : P+1 = W")&&proof.includes("have hPW : P = W-1"));
 check("all three exact time normalizations",["(k-1)-1 = k-2","(k-2)-1 = k-3","(k-3)-1 = k-4"].every(x=>proof.includes(x))&&["rw [htime2] at hs","rw [htime3] at hu","rw [htime4] at hv"].every(x=>proof.includes(x)));
 check("h is the actual bounded reflected cut",pc.includes("havehh:carry(columnSumu(W-1))((W-1)-3)≤1:=")&&pc.includes("carry_bounded(columnSumu(W-1))(W-1)hau.2.2.1((W-1)-3)(Nat.sub_le(W-1)3)")&&pc.includes("exact⟨hW7,r,s,u,v,carry(columnSumu(W-1))((W-1)-3),hh,"));
 const witnessLists=["hr,har,hrng,hrwidth,hrcols,hrp,hrl,hrh","hs,has,hsng,hswidth,hscols,hsp,hsl,hsh","hu,hau,hug,huwidth,hucols,hup,hul,huh","hv,hav,hvng,hvwidth,hvcols,hvp,hvl,hvh"];witnessLists.forEach((x,i)=>check("eight actual row witnesses "+i,pc.includes(x)));
 for(const[n,prev,lemma]of [["incoming_six_three_fourteen",15,"growing_head_six"],["incoming_three_one_seventeen",12,"growing_head_three"]]){const t=get(n).text;check("growing second floor exclusion "+n,t.includes(lemma)&&t.includes("growing_second_floor")&&t.includes(")) "+prev+" hh1")&&t.includes("have hng : carry p L = 0")); }
 check("outer one nongrowth exclusion exact",get("incoming_one_ten_eighteen").text.includes("exact nongrowing_impossible p L ha hz h0")&&get("incoming_one_ten_eighteen").text.includes("growing_ten_second")&&get("incoming_one_ten_eighteen").text.includes("growing_eighteen_third"));
 check("fourth growth contradiction and NG cells",get("incoming_ten_eighteen_eighteen").text.includes("growing_head_ten")&&get("incoming_ten_eighteen_eighteen").text.includes("rw [h1,hp0,hl1,hh1] at he1")&&(get("incoming_ten_eighteen_eighteen").text.match(/ng_eighteen_second/g)||[]).length===2);
 const six=J("six_acceptance"),old=six.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.ThreeFourFourIncomingObstruction"),eleven=J("eleven_acceptance"),eo=eleven.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.ElevenFourteenOneIncomingObstruction");
 check("actual accepted ThreeFour donor source match",six.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&six.checks_failed===0&&old.source_sha256===H.threefour_donor.sha256&&old.source_bytes===H.threefour_donor.bytes&&old.stage_receipts.length===3&&old.stage_receipts.every(x=>x.status==="PASS"));
 check("actual accepted ElevenOne donor source match",eleven.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&eleven.checks_failed===0&&eo.source_sha256===H.eleven_donor.sha256&&eo.source_bytes===H.eleven_donor.bytes&&eo.stage_receipts.length===3&&eo.stage_receipts.every(x=>x.status==="PASS"));
 check("author source-only and no new census boundaries",A.native_acceptance===false&&CP.native_acceptance===false&&CP.independent_source_review===null&&CP.complete_history_fields===32&&CP.actual_same_rows===4&&R.native_acceptance===false&&Y.native_acceptance===false&&Y.census_executions===0);
 check("author checker count not relabeled as native",J("author_checks").checks_failed===0&&J("author_checks").checks_passed===79);
 return{schema:"p196-six-three-fourteen-independent-static-source-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,hashes:H,module,endpoints:[endpoint],full_public_types:{[endpoint]:raw.trim()},full_expanded_types:{[endpoint]:expanded.trim()},raw_public_types:{[endpoint]:raw},raw_expanded_types:{[endpoint]:expanded},public_argument_counts:{[endpoint]:args.length},argument_order:{[endpoint]:args},donor_bindings:donorBindings,history_rows:rows,history_fields:fields,new_scalar_names:newNames.slice(0,5),new_profile_names:newNames.slice(5,9),source_or_audit_edits_by_reviewer:false,native_acceptance:false,native_invocations:0,original_endpoint_requests:0,binary_reads:0,validator_invocations:0,census_executions:0,accepted_proof_reexecutions:0};
}
