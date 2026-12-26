function stable(value) {
 if (Array.isArray(value)) return "["+value.map(stable).join(",")+"]";
 if (value && typeof value==="object") return "{"+Object.keys(value).sort().map(k=>JSON.stringify(k)+":"+stable(value[k])).join(",")+"}";
 return JSON.stringify(value);
}
function same(a,b){return stable(a)===stable(b);}
function assignment(source,name){
 const matches=[...source.matchAll(new RegExp("^"+name+"\\s*=\\s*","gm"))];
 if(matches.length!==1)throw Error("assignment occurrence "+name);
 const pos=matches[0].index+matches[0][0].length;
 let end=pos,depth=0,quote=false,escape=false;
 for(;end<source.length;end++){
  const c=source[end];
  if(quote){if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quote=false;continue;}
  if(c==='"'){quote=true;continue;}
  if(c==="["||c==="{")depth++;
  if(c==="]"||c==="}"){depth--;if(depth===0){end++;break;}}
  if(depth===0&&c==="\n")break;
 }
 return JSON.parse(source.slice(pos,end).trim());
}
function forward(source,patches,reverse=false){
 const steps=reverse?[...patches].reverse():patches;
 for(const p of steps){
  const a=reverse?p.after:p.before,b=reverse?p.before:p.after;
  if(typeof a!=="string"||!a||source.split(a).length!==2)throw Error("non-unique full substitution: "+p.reason);
  source=source.replace(a,b);
 }
 return source;
}
function explicitArguments(rawType){
 let pos=0;const names=[];
 while(pos<rawType.length){
  while(/\s/.test(rawType[pos]||"")&&pos<rawType.length)pos++;
  if(rawType[pos]===":")return names;
  if(rawType[pos]!=="(")throw Error("unsupported explicit binder at "+pos);
  const start=++pos;let depth=1,colon=-1;
  for(;pos<rawType.length&&depth;pos++){
   if(rawType[pos]==="(")depth++;
   else if(rawType[pos]===")")depth--;
   else if(rawType[pos]===":"&&depth===1&&colon<0)colon=pos;
  }
  if(depth||colon<0)throw Error("unbalanced or untyped binder");
  const ns=rawType.slice(start,colon).trim().split(/\s+/);
  if(ns.some(x=>!/^[A-Za-z_][A-Za-z0-9_']*$/.test(x)))throw Error("nonliteral binder");
  names.push(...ns);
 }
 throw Error("missing result separator");
}
function fullAudit(source,audit,module,parse){
 const pub=parse(source).filter(x=>!x.private);
 const examples=[...audit.matchAll(/^example\b/gm)];
 if(pub.length!==examples.length)throw Error("public/audit cardinality");
 return pub.map((p,n)=>{
  const start=examples[n].index+7,sep=audit.indexOf(":=",start);
  if(sep<0)throw Error("missing example body");
  let end=examples[n+1]?.index??audit.length;
  const nextCommand=audit.slice(sep+2,end).search(/^(?:#print|end\b)/m);
  if(nextCommand>=0)end=sep+2+nextCommand;
  const rawAudit=audit.slice(start,sep);
  const body=audit.slice(sep+2,end).trim().replace(/^by\s+exact\s+/,"");
  return {endpoint:module+"."+p.name,raw_public_type:p.raw_type,raw_audit_type:rawAudit,arguments:explicitArguments(p.raw_type),application:body,source_declaration:p.text};
 });
}
function semanticChanges(before,after,path=[]){
 if(same(before,after))return [];
 if(before&&after&&typeof before==="object"&&typeof after==="object"&&!Array.isArray(before)&&!Array.isArray(after)){
  return [...new Set([...Object.keys(before),...Object.keys(after)])].flatMap(k=>semanticChanges(before[k],after[k],path.concat(k)));
 }
 return [{path,before,after}];
}
function trimmedMap(x){return Object.fromEntries(Object.entries(x).map(([k,v])=>[k,v.trim()]));}

function reviewSource(i,H,parse){
 const checks=[],add=(name,v)=>checks.push({name,pass:!!v}),J=r=>JSON.parse(r.content),eq=(a,b)=>stable(a)===stable(b),pin=(a,b)=>!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
 const c=i.config,s=i.source.content,a=i.audit.content,ds=parse(s),pub=ds.filter(x=>!x.private),api=J(i.docs["API_BINDINGS.json"]),ai=J(i.docs["AUTHOR_INPUTS.json"]),ck=J(i.docs["CHECKPOINT.json"]),old=parse(i.accepted_donor.content),pending=parse(i.pending_scalar.content),donorPeer=J(i.accepted_donor_source_review),pendingPeer=J(i.pending_scalar_review),accepted=J(i.accepted_donor_result);
 for(const [name,r]of [["source",i.source],["audit",i.audit],["accepted_donor",i.accepted_donor],["accepted_donor_copy",i.accepted_donor_copy],["accepted_donor_peer",i.accepted_donor_source_review],["accepted_result",i.accepted_donor_result],["pending_scalar",i.pending_scalar],["pending_peer",i.pending_scalar_review],...Object.entries(i.docs)]){
  add("complete actual text authentication "+name,pin(H(r.content),r.pin||r)&&H(r.content).git_blob===(r.sha||r.reported_git||r.git_blob));
 }
 for(const name of ["source","audit"]){const r=i[name];add("paired complete "+name,pin(H(r.content),c[name+"_expected"])&&pin(H(r.content),api[name])&&r.commit===c.pair&&r.path===api[name+"_path"]);}
 add("exact source and audit author input bytes",s===ai.source&&a===ai.audit);
 add("complete source API and checkpoint binding",api.source_commit===c.pair&&ck.source_pair===c.pair&&eq(ck.api,api)&&api.module===c.module&&api.endpoint===c.module+".actual196_sixteen_nine_nine_five_predecessor_profile");
 add("one public and25 private declarations",ds.length===26&&pub.length===1&&ds.filter(x=>x.private).length===25&&pub[0].name==="actual196_sixteen_nine_nine_five_predecessor_profile");
 add("Foundation-only direct import",eq([...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 add("audit imports only actual target",eq([...a.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),[c.module]));
 add("strict fixed source and audit options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>s.includes("set_option "+x)&&a.includes("set_option "+x)));
 add("no source verification escape",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/^--.*$/gm,"")));
 add("exact source namespace",eq([...s.matchAll(/^namespace\s+(\S+)\s*$/gm)].map(x=>x[1]),[c.module])&&s.endsWith("end "+c.module+"\n"));
 add("source axiom print inside namespace",eq([...s.matchAll(/^#print axioms (\S+)\s*$/gm)].map(x=>x[1]),[api.endpoint])&&s.lastIndexOf("#print axioms")<s.lastIndexOf("end "+c.module));
 add("one exact audit axiom command",eq([...a.matchAll(/^#print axioms (\S+)\s*$/gm)].map(x=>x[1]),[api.endpoint]));
 const full=fullAudit(s,a,c.module,parse);
 add("one full literal raw audit type",full.length===1&&full[0].raw_public_type===full[0].raw_audit_type&&full[0].raw_public_type===api.raw_public_type);
 add("raw3390 trim3384 type bytes",H(full[0].raw_public_type).bytes===3390&&H(full[0].raw_public_type.trim()).bytes===3384&&api.raw_type_bytes===3390&&api.full_type_bytes===3384);
 add("full documentary type literal",full[0].raw_public_type.trim()===api.full_public_type&&i.docs["FULL_PUBLIC_TYPE.lean.txt"].content===api.full_public_type+"\n"&&ai.pins.full_public_type===api.full_public_type&&ai.pins.raw_public_type===api.raw_public_type);
 const args=["k","W","d","hk","hcanon","hW","h0","h1","h2"];
 add("all nine exact callers",eq(full[0].arguments,args)&&eq(api.call_arguments,args)&&api.callers===9&&ai.pins.callers===9&&full[0].application.split(/\s+/).join(" ")===[api.endpoint,...args].join(" "));
 add("positive five-step clock and explicit width5",full[0].raw_public_type.includes("(hk : 5 ≤ k)")&&full[0].raw_public_type.includes("(hW : 5 ≤ W)")&&full[0].raw_public_type.includes("columnSum d W 2 = 9"));
 add("actual current prefix is16/9/9",full[0].raw_public_type.includes("(h0 : columnSum d W 0 = 16)")&&full[0].raw_public_type.includes("(h1 : columnSum d W 1 = 9)"));
 add("no reused small-u public claim or premise",!s.includes("actual196_sixteen_nine_small_five_predecessor_profile")&&!/\bu ≤ 7\b|\bhu\b|\bu\/4\b/.test(s));
 const names=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","high_transition","growing_head_small","growing_outer_at_most_ten","nongrowing_outer_scalar","nongrowing_impossible","ng_zero_zero","ng_two_three_third","growing_second_floor_thirteen_seventeen","growing_second_zero_remainder","growing_one_zero_eleven_third","incoming_two_one","incoming_one_zero_eleven"];
 add("exact nineteen accepted donor selection",eq(ai.accepted_private_donor.reused,names)&&ai.accepted_private_donor.commit===i.accepted_donor.commit);
 const donorBindings=[];
 for(const name of names){const before=old.find(x=>x.name===name),now=ds.find(x=>x.name===name),decl=ai.accepted_private_donor.definitions[name];
  add("accepted complete declaration "+name,!!before&&before.private&&before.text===decl);
  add("current literal private declaration "+name,!!now&&now.private&&now.text===decl);
  donorBindings.push({name,source:{commit:i.accepted_donor.commit,path:i.accepted_donor.path,...H(i.accepted_donor.content)},declaration:H(decl),literal_reuse:true});
 }
 add("whole accepted source origin and compiled copy exact",i.accepted_donor.content===i.accepted_donor_copy.content&&ai.accepted_private_donor.source===i.accepted_donor.content&&pin(H(i.accepted_donor.content),donorPeer.source));
 add("accepted donor genuine origin and source-only report snapshot",donorPeer.reviewed_commit===i.accepted_donor.commit&&donorPeer.source.commit===i.accepted_donor.commit&&donorPeer.source.path===i.accepted_donor.path&&donorPeer.schema==="p196-independent-source-api-review-v1"&&donorPeer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&donorPeer.checks_failed===0&&donorPeer.blockers.length===0&&donorPeer.native_acceptance===false);
 add("saved633 full acceptance is actual immutable text",eq(ai.accepted_private_donor.original_acceptance,accepted)&&ai.accepted_private_donor.acceptance_commit===i.accepted_donor_result.commit&&accepted.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&accepted.checks_passed===633&&accepted.checks_failed===0&&accepted.full_cohort_native_acceptance===true);
 const m=accepted.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.SixteenNineSmallFivePredecessorProfile");
 add("exact donor accepted source hash and size",!!m&&m.source_sha256===H(i.accepted_donor.content).sha256&&m.source_bytes===H(i.accepted_donor.content).bytes&&m.status==="STANDALONE_ACCEPTED_MODULE");
 add("actual compiled copy origin distinguished from source origin",m.source_commit===accepted.identity.head&&m.original_source_packet_commit===i.accepted_donor_copy.commit&&i.accepted_donor_copy.commit==="7e2391dca963a2da877daf0e29f9574d28cb979c");
 add("accepted donor three immutable PASS stages",m.stage_receipts.length===3&&eq(m.stage_receipts.map(x=>x.name),["01-compile","01-replay","01-audit"])&&m.stage_receipts.every(x=>x.status==="PASS"&&/^[a-f0-9]{64}$/.test(x.sha256)));
 add("accepted donor actual standard axioms",Object.values(m.observed_axioms).length===1&&Object.values(m.observed_axioms).every(x=>eq([...x].sort(),["Classical.choice","Quot.sound","propext"])));

 const ps=ai.reused_scalar,pd=pending.find(x=>x.name===ps.name),cd=ds.find(x=>x.name===ps.name);
 add("pending scalar exact original and current bodies",ps.name==="ng_zero_one_nine"&&pd?.text===ps.body&&cd?.text===ps.body&&pd.private&&cd.private);
 add("pending scalar actual source and peer binding",ps.source_commit===i.pending_scalar.commit&&ps.genuine_review===i.pending_scalar_review.commit&&pin(H(i.pending_scalar.content),pendingPeer.source)&&pendingPeer.source.commit===i.pending_scalar.commit&&pendingPeer.source.path===i.pending_scalar.path);
 add("pending scalar source status kept separate",ps.status==="SOURCE_API_REVIEWED_NATIVE_PENDING"&&pendingPeer.reviewed_commit===i.pending_scalar.commit&&pendingPeer.schema==="p196-independent-source-api-review-v1"&&pendingPeer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&pendingPeer.checks_failed===0&&pendingPeer.blockers.length===0&&pendingPeer.native_acceptance===false);
 const frames=J(i.docs["ADAPTATION_FRAMES.json"]);
 add("three exact adaptation records",eq(frames,ai.adaptations)&&frames.length===3&&eq(frames.map(x=>x.name),["incoming_eight_four_nine_affine","incoming_four_two_four_affine","full_actual_public_proof"]));
 for(const fr of frames){
  add("actual complete donor frame "+fr.name,old.some(x=>x.text===fr.before)&&i.accepted_donor.content.split(fr.before).length===2);
  add("actual complete current frame "+fr.name,ds.some(x=>x.text===fr.after)&&s.split(fr.after).length===2);
  add("whole-frame forward and inverse "+fr.name,i.accepted_donor.content.replace(fr.before,fr.after).replace(fr.after,fr.before)===i.accepted_donor.content&&s.replace(fr.after,fr.before).replace(fr.before,fr.after)===s);
 }
 add("two new scalar declarations only",eq(parse(ai.new_scalars).map(x=>x.name),["ng_nine_fourteen_third","ng_four_seven_third"])&&parse(ai.new_scalars).every(x=>ds.find(y=>y.name===x.name)?.text===x.text));
 add("first new profile full actual body",ds.find(x=>x.name==="incoming_sixteen_nine_nine").text===ai.incoming_first&&pub[0].text===ai.public_declaration);
 add("new source declaration partition complete",eq(ds.map(x=>x.name),names.concat("ng_zero_one_nine","ng_nine_fourteen_third","ng_four_seven_third","incoming_sixteen_nine_nine","incoming_eight_four_nine_affine","incoming_four_two_four_affine",pub[0].name)));
 const rebuilt=s.slice(0,s.indexOf("private def NgCell"))+names.map(n=>ai.accepted_private_donor.definitions[n]).concat(ps.body,ai.new_scalars.trim(),ai.incoming_first,frames[0].after,frames[1].after,ai.public_declaration).join("\n\n")+"\n\n#print axioms "+api.endpoint+"\n\nend "+c.module+"\n";
 add("complete source assembly from bound old and new blocks",rebuilt===s);
 for(const name of ["ng_nine_fourteen_third","ng_four_seven_third"]){const d=ds.find(x=>x.name===name);add("explicit bit split and conjunction "+name,d.text.includes("have hbcase : b = 0 ∨ b = 1 := by omega")&&d.text.includes("rcases hbcase with rfl | rfl")&&d.text.includes("refine ⟨?_,?_,?_⟩ <;> omega")&&!d.text.includes("simp_all")&&!/\bsubst\b/.test(d.text));}
 const rows=[
 {row:"r",time:"k-1",width:"W",mode:"NG",prefix:"[8,4,9+5*b]",low:"[0,0,0,b]",high:"[0,0,1,1]",next:"d",proof:"hr,har,hrng,hrwidth,hrcols,hrp,hrl,hrh"},
 {row:"s",time:"k-2",width:"W",mode:"NG",prefix:"[4,2,4+3*b]",low:"[0,0,0,0]",high:"[0,0,0,1-b]",next:"r",proof:"hs,has,hsng,hswidth,hscols,hsp,hsl,hsh"},
 {row:"t",time:"k-3",width:"W",mode:"NG",prefix:"[2,1,2+b]",low:"[0,0,0,0]",high:"[0,0,0,b]",next:"s",proof:"ht,hat,htng,htwidth,htcols,htp,htl,hth"},
 {row:"v",time:"k-4",width:"W",mode:"NG",prefix:"[1,0,11]",low:"[0,0,0,1]",high:"[0,0,1,b]",next:"t",proof:"hv,hav,hvng,hvwidth,hvcols,hvp,hvl,hvh"},
 {row:"z",time:"k-5",width:"W-1",mode:"G",prefix:"[10,9,1]",low:"[0,1,1,0]",high:"[1,0,0,h]",next:"v",proof:"hz,haz,hzg,hzwidth,hzcols,hzp,hzl,hzh"}
 ];
 add("all five documentary row descriptions exact",eq(api.predecessors,rows.map(({next,proof,...x})=>x))&&api.history_fields===40);
 const compact=x=>x.replace(/\s+/g,""),raw=full[0].raw_public_type;
 for(const row of rows){const w=row.width==="W"?"W":"(W-1)",p="columnSum "+row.row+" "+w,idx=n=>w==="W"?"(W-"+n+")":"((W-1)-"+n+")";
  const fields={canonical:"Canonical (orbit 196 ("+row.time+")) "+row.row+" "+w,admissible:"Admissible "+w+" ("+p+")",mode:"carry ("+p+") "+w+" = "+(row.mode==="NG"?0:1),width:"nextWidth ("+p+") "+w+" = W",join:"(∀ i : Nat, i < W → nextColumns ("+p+") "+w+" i = columnSum "+row.next+" W i)",prefix:"[("+p+") 0,("+p+") 1,("+p+") 2] = "+row.prefix,low:"["+[0,1,2,3].map(n=>"carry ("+p+") "+n).join(",")+"] = "+row.low,high:"["+[w,idx(1),idx(2),idx(3)].map(q=>"carry ("+p+") "+q).join(",")+"] = "+row.high};
  for(const [key,value]of Object.entries(fields))add("SAME "+row.row+" complete "+key+" field",compact(raw).includes(compact(value)));
  add("SAME "+row.row+" complete constructor evidence",compact(pub[0].text).includes(row.proof));
 }
 add("existential bits both retained",raw.includes("∃ b h : Nat, b ≤ 1 ∧ h ≤ 1")&&!raw.includes("b = ")&&raw.includes("7 ≤ W ∧ ∃ r s t v z"));
 for(const [width,row]of [["L","r"],["N","s"],["P","t"],["Q","v"]])add("accepted orientation preserves W "+width,pub[0].text.includes("have h"+width+"W : W = "+width+" := by\n    simpa only [nextWidth,if_pos h"+row+"ng] using h"+row+"width.symm\n  subst h"+width+"W"));
 add("five positive actual predecessor applications",(pub[0].text.match(/\n    actual_predecessor /g)||[]).length===5&&["actual_predecessor k W d","actual_predecessor (k-1) W r","actual_predecessor (k-2) W s","actual_predecessor (k-3) W t","actual_predecessor (k-4) W v"].every(x=>pub[0].text.includes(x)));
 add("all later exact natural clocks rewritten",[2,3,4,5].every(n=>pub[0].text.includes("have htime"+n+" : (k-"+(n-1)+")-1 = k-"+n+" := by omega")));
 const oldpub=old.find(x=>!x.private),widthBlock=t=>t.slice(t.indexOf("  have hRplus :"),t.indexOf("  have htime5 :"));
 add("final growth and width4/5 exclusion block reused exactly",widthBlock(pub[0].text)===widthBlock(oldpub.text)&&widthBlock(pub[0].text).includes("by_cases hfour : R = 4")&&widthBlock(pub[0].text).includes("by_cases hfive : R = 5"));
 add("width4 reflection is on last row z and9 versus1",pub[0].text.includes("have hsym := haz.2.2.2.1 1 (by omega)")&&pub[0].text.includes("rw [hi,hz1,hz2] at hsym")&&!pub[0].text.includes("W = 4"));
 add("width5 odd center is on last row z",pub[0].text.includes("have heven := haz.2.2.2.2 2 (by omega) (by omega)")&&pub[0].text.includes("rw [hz2] at heven"));
 add("actual final reflected h and complete witness tuple",pub[0].text.includes("exact ⟨hW7,r,s,t,v,z,b,carry (columnSum z (W-1)) ((W-1)-3),hb,hh,")&&pub[0].text.includes("have hh : carry (columnSum z (W-1)) ((W-1)-3) ≤ 1 :="));
 const dg=J(i.docs["NEW_SCALAR_DIAGNOSTICS.json"]);
 add("only recorded new diagnostics not rerun",dg.status==="DIAGNOSTIC_ONLY_NOT_A_LEAN_RESULT"&&eq(dg.runs,ai.new_scalar_diagnostics)&&dg.assignments_total===304&&dg.satisfying_antecedents_total===4&&dg.failures===0&&dg.prior_accepted_diagnostics_replayed===false);
 add("candidate remains source-only and outside current three",ck.status==="SOURCE_ONLY_NATIVE_PENDING"&&ck.original_or_native_operations===0&&ck.fixed_next_native_scope==="THREE/full4: TwoNineUpper,FourteenThirteenNine,OneSevenSixCarryPort"&&ck.genuine_reviewer==="incoming_repair_gate");
 const author=J(i.docs["AUTHOR_CHECKS.json"]);
 add("author53 checks retained only as prior attribution",author.pass===53&&author.fail.length===0&&ck.author_static_passed===53&&ck.author_static_failed===0&&ck.serialized_reproduction_exact===true);
 add("actual exact eleven-doc child without source edit",i.pair_to_docs.base===c.pair&&i.pair_to_docs.head===c.docs&&i.pair_to_docs.ahead_by===1&&i.pair_to_docs.behind_by===0&&i.pair_to_docs.files.length===11&&i.pair_to_docs.files.every(x=>x.status==="added"&&!x.filename.includes("/sources/"))&&i.doc_metadata.parents.length===1&&i.doc_metadata.parents[0].sha===c.pair);
 return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,full_public_types:{[api.endpoint]:raw.trim()},full_expanded_types:{[api.endpoint]:full[0].raw_audit_type.trim()},raw_public_types:{[api.endpoint]:raw},raw_expanded_types:{[api.endpoint]:full[0].raw_audit_type},explicit_argument_counts:{[api.endpoint]:9},argument_order:{[api.endpoint]:args},donor_bindings:donorBindings,history_rows:rows,history_fields:40,source_native_acceptance:false,scalar_census_invocations:0};
}
